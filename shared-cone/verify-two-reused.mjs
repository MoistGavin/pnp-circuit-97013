import assert from "node:assert/strict";
import { atomSignatures, outerMinimum, signatureMaps } from "./verify-small-cone.mjs";

function gateSignatures(available) {
    const result = new Set();
    for (const x of available) for (const y of available) {
        result.add(x & y);
        result.add(x | y);
    }
    return result;
}

const rawGates = gateSignatures(atomSignatures);
const pairKey = (a, b) => Math.min(a, b) * 2 ** 18 + Math.max(a, b);
const relabel = (word, map) => map.reduce((image, bit, i) => word & (1 << i) ? image | bit : image, 0);
const pairs = new Set();
const representatives = new Map();

function addPair(x, y) {
    const id = pairKey(x, y);
    if (pairs.has(id)) return;
    pairs.add(id);
    let orbitKey = id;
    for (const map of signatureMaps) {
        orbitKey = Math.min(orbitKey, pairKey(relabel(x, map), relabel(y, map)));
    }
    representatives.set(orbitKey, [x, y]);
}

function verify(gates, expectedPairs, expectedOrbits, expectedMinimum) {
    let minimum = Infinity;
    for (const [x, y] of representatives.values()) minimum = Math.min(minimum, outerMinimum(x, y));
    assert.deepEqual([pairs.size, representatives.size, minimum], [expectedPairs, expectedOrbits, expectedMinimum]);
    assert(minimum > 15 - gates);
    console.log(JSON.stringify({ gates, pairs: pairs.size, orbits: representatives.size, minimumOuter: minimum }));
}

for (const x of rawGates) {
    for (const y of gateSignatures([...atomSignatures, x])) addPair(x, y);
}
verify(2, 1603, 126, 14);

// In the first order the third gate feeds the first reused gate.
for (const z of rawGates) {
    for (const x of gateSignatures([...atomSignatures, z])) {
        for (const y of gateSignatures([...atomSignatures, x])) addPair(x, y);
    }
}
// Otherwise place the third gate between the two reused gates.
for (const x of rawGates) {
    for (const z of gateSignatures([...atomSignatures, x])) {
        for (const y of gateSignatures([...atomSignatures, x, z])) addPair(x, y);
    }
}
verify(3, 17536, 1026, 13);
