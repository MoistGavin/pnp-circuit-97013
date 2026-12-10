import assert from "node:assert/strict";
import { pathToFileURL } from "node:url";

const table = 27018376255036494321698597066071n;
const inputs = Array.from({ length: 128 }, (_, row) => row);
const coordinates = Array.from({ length: 7 }, (_, i) => i);
const bits = coordinates.map(i => 1 << i);
const g = row => 1 ^ Number((table >> BigInt(row)) & 1n);
for (const row of inputs) for (const bit of bits) assert(g(row) <= g(row | bit));

const positive = inputs.filter(row => g(row) && bits.every(bit => !(row & bit) || !g(row ^ bit)));
const negative = inputs.filter(row => !g(row) && bits.every(bit => (row & bit) || g(row | bit)));
assert.deepEqual(positive, [3, 5, 9, 17, 22, 33, 42, 65, 76, 112]);
assert.deepEqual(negative, [1, 14, 50, 60, 84, 90, 102, 104]);
const care = [...positive, ...negative];

function permutations(values) {
    if (values.length === 0) return [[]];
    return values.flatMap(value =>
        permutations(values.filter(other => other !== value)).map(rest => [value, ...rest]));
}

const edges = [[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3]];
const signatureMaps = permutations([0, 1, 2, 3]).map(vertices => {
    const permutation = [0, ...edges.map(([i, j]) => {
        const left = Math.min(vertices[i], vertices[j]);
        const right = Math.max(vertices[i], vertices[j]);
        return 1 + edges.findIndex(([a, b]) => a === left && b === right);
    })];
    assert.equal(new Set(permutation).size, 7);
    const relabel = row => permutation.reduce((mask, target, source) =>
        mask | (((row >> source) & 1) << target), 0);
    assert(inputs.every(row => g(row) === g(relabel(row))));
    const image = care.map(row => care.indexOf(relabel(row)));
    assert(image.every(i => i >= 0));
    return image.map(i => 1 << i);
});
assert.equal(new Set(signatureMaps.map(map => map.join(","))).size, 24);

const atomSignatures = bits.map(bit => care.reduce((signature, row, i) =>
    signature | (row & bit ? 1 << i : 0), 0));
const layers = [atomSignatures];
const known = new Uint8Array(1 << care.length);
for (const atom of atomSignatures) known[atom] = 1;

function addLayer(cost) {
    const layer = [];
    function record(signature) {
        if (known[signature]) return;
        known[signature] = cost + 1;
        layer.push(signature);
    }
    for (let leftCost = 0; leftCost <= (cost - 1) / 2; leftCost++) {
        const rightCost = cost - 1 - leftCost;
        for (const left of layers[leftCost]) for (const right of layers[rightCost]) {
            record(left & right);
            record(left | right);
        }
    }
    layers.push(layer);
    return layer;
}

function commonLiterals(samples, wantTrue) {
    const common = new Uint8Array(1 << samples.length);
    common[0] = 127;
    for (let subset = 1; subset < common.length; subset++) {
        const bit = subset & -subset;
        const row = samples[31 - Math.clz32(bit)];
        common[subset] = common[subset ^ bit] & (wantTrue ? row : row ^ 127);
    }
    return common;
}

function splits(count, scale) {
    return Array.from({ length: count }, (_, subset) => {
        const free = subset & (subset - 1);
        const children = [];
        for (let part = free; part; part = (part - 1) & free) {
            children.push(part * scale, (subset ^ part) * scale);
        }
        return Uint32Array.from(children);
    });
}

const on = commonLiterals(positive, true);
const off = commonLiterals(negative, false);
const cols = off.length;
const rowSplits = splits(on.length, cols);
const colSplits = splits(cols, 1);
const costs = new Uint8Array(on.length * cols);

function outerMinimum(helper, second = helper) {
    const helperOn = helper & (on.length - 1);
    const helperOff = helper >> positive.length;
    const secondOn = second & (on.length - 1);
    const secondOff = second >> positive.length;
    for (let r = 1; r < on.length; r++) {
        const helperAccepts = !(r & ~helperOn);
        const secondAccepts = helper !== second && !(r & ~secondOn);
        const offset = r * cols;
        const rowChildren = rowSplits[r];
        for (let c = 1; c < cols; c++) {
            const index = offset + c;
            if ((on[r] & off[c]) || (helperAccepts && !(c & helperOff)) || (secondAccepts && !(c & secondOff))) {
                costs[index] = 0;
                continue;
            }

            let best = 255;
            for (let i = 0; i < rowChildren.length; i += 2) {
                const candidate = 1 + costs[rowChildren[i] + c] + costs[rowChildren[i + 1] + c];
                if (candidate < best) best = candidate;
                if (best === 1) break;
            }
            if (best > 1) {
                const colChildren = colSplits[c];
                for (let i = 0; i < colChildren.length; i += 2) {
                    const candidate = 1 + costs[offset + colChildren[i]] + costs[offset + colChildren[i + 1]];
                    if (candidate < best) best = candidate;
                    if (best === 1) break;
                }
            }
            costs[index] = best;
        }
    }
    return costs.at(-1);
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
    for (const atom of atomSignatures) assert.equal(outerMinimum(atom), 16);

    const expected = [
        [42, 6, 16], [251, 25, 16], [944, 73, 16], [2567, 163, 16],
        [6856, 376, 16], [13412, 707, 16], [20406, 1023, 17], [26200, 1300, 17],
    ];
    const seen = new Uint8Array(known.length);
    for (const [index, target] of expected.entries()) {
        const helperGates = index + 1;
        const layer = addLayer(helperGates);
        let minimum = Infinity;
        let orbits = 0;
        for (const signature of layer) {
            if (seen[signature]) continue;
            for (const map of signatureMaps) {
                let image = 0;
                for (let i = 0; i < map.length; i++) if (signature & (1 << i)) image |= map[i];
                assert.equal(known[image], helperGates + 1);
                seen[image] = 1;
            }
            orbits++;
            minimum = Math.min(minimum, helperGates + outerMinimum(signature));
        }
        assert.deepEqual([layer.length, orbits, minimum], target);
        console.log(JSON.stringify({ helperGates, signatures: layer.length, orbits, minimum }));
    }
}

export { atomSignatures, outerMinimum, signatureMaps };
