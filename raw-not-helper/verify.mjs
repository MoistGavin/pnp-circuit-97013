import assert from "node:assert/strict";

const table = 27018376255036494321698597066071n;
const rows = Array.from({ length: 128 }, (_, r) => r);
const coordinates = Array.from({ length: 7 }, (_, i) => i);
const bits = coordinates.map(i => 1 << i);
const g = r => 1 ^ Number((table >> BigInt(r)) & 1n);
assert.equal(g(0), 0);
assert.equal(g(127), 1);
for (const bit of bits) {
    assert.equal(g(bit), 0);
    assert.equal(g(127 ^ bit), 1);
    assert(rows.every(r => g(r) <= g(r | bit)));
}

const positive = rows.filter(r => g(r) && bits.every(b => !(r & b) || !g(r ^ b)));
const negative = rows.filter(r => !g(r) && bits.every(b => (r & b) || g(r | b)));
assert.deepEqual(positive, [3, 5, 9, 17, 22, 33, 42, 65, 76, 112]);
assert.deepEqual(negative, [1, 14, 50, 60, 84, 90, 102, 104]);
const care = [...positive, ...negative];
const allSamples = (1 << care.length) - 1;
const rawSignatures = bits.map(b => care.reduce((mask, r, j) => mask | (r & b ? 1 << j : 0), 0));

function permutations(values) {
    if (values.length === 0) return [[]];
    return values.flatMap(v => permutations(values.filter(w => v !== w)).map(rest => [v, ...rest]));
}

const edges = [[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3]];
const symmetries = permutations([0, 1, 2, 3]).map(vertices => {
    const permutation = [0, ...edges.map(([i, j]) => {
        const a = Math.min(vertices[i], vertices[j]);
        const b = Math.max(vertices[i], vertices[j]);
        return 1 + edges.findIndex(([u, v]) => u === a && v === b);
    })];
    assert.equal(new Set(permutation).size, 7);
    const relabel = r => permutation.reduce((mask, target, source) =>
        mask | ((r >> source & 1) << target), 0);
    assert(rows.every(r => g(r) === g(relabel(r))));
    const image = care.map(r => care.indexOf(relabel(r)));
    assert(image.every(i => i >= 0));
    return { permutation, map: image.map(i => 1 << i) };
});
assert.equal(new Set(symmetries.map(s => s.permutation.join(","))).size, 24);
assert(symmetries.every(s => s.permutation[0] === 0));
assert.deepEqual([...new Set(symmetries.map(s => s.permutation[1]))].sort(), [1, 2, 3, 4, 5, 6]);

function rowLiteralMasks(atoms, count, start, accept) {
    const masks = new Uint8Array(1 << count);
    masks[0] = (1 << atoms.length) - 1;
    for (let subset = 1; subset < masks.length; subset++) {
        const bit = subset & -subset;
        const sample = (31 - Math.clz32(bit)) + start;
        let available = 0;
        for (const [i, atom] of atoms.entries()) if ((atom >> sample & 1) === accept) available |= 1 << i;
        masks[subset] = masks[subset ^ bit] & available;
    }
    return masks;
}

function splits(count, scale) {
    return Array.from({ length: count }, (_, set) => {
        const free = set & (set - 1);
        const parts = [];
        for (let p = free; p; p = (p - 1) & free) parts.push(p * scale, (set ^ p) * scale);
        return Uint32Array.from(parts);
    });
}

const height = 1 << positive.length;
const width = 1 << negative.length;
const rowSplits = splits(height, width);
const colSplits = splits(width, 1);
const costs = new Uint8Array(height * width);

function outerMinimum(on, off, helper) {
    const helperOn = helper & (height - 1);
    const helperOff = helper >> positive.length;
    for (let r = 1; r < height; r++) {
        const accepts = !(r & ~helperOn);
        const rowParts = rowSplits[r];
        const offset = r * width;
        for (let c = 1; c < width; c++) {
            const index = offset + c;
            if ((on[r] & off[c]) || (accepts && !(c & helperOff))) {
                costs[index] = 0;
                continue;
            }
            let best = 255;
            for (let j = 0; j < rowParts.length && best > 1; j += 2) {
                best = Math.min(best, 1 + costs[rowParts[j] + c] + costs[rowParts[j + 1] + c]);
            }
            const colParts = colSplits[c];
            for (let j = 0; j < colParts.length && best > 1; j += 2) {
                best = Math.min(best, 1 + costs[offset + colParts[j]] + costs[offset + colParts[j + 1]]);
            }
            costs[index] = best;
        }
    }
    return costs.at(-1);
}

const expected = [
    [[56, 10, 16], [310, 30, 16], [1016, 79, 16], [2868, 174, 16]],
    [[56, 26, 15], [338, 116, 15], [1224, 383, 16], [3621, 1044, 16]],
];

for (const negated of [0, 1]) {
    const atoms = [...rawSignatures, allSamples ^ rawSignatures[negated]];
    assert.equal(new Set(atoms).size, 8);
    const on = rowLiteralMasks(atoms, positive.length, 0, 1);
    const off = rowLiteralMasks(atoms, negative.length, positive.length, 0);
    const unshared = outerMinimum(on, off, atoms[0]);
    assert.equal(unshared, 16);
    console.log(JSON.stringify({ negated, minimumWithNoBinaryReuse: unshared }));

    const maps = symmetries.filter(s => s.permutation[negated] === negated).map(s => s.map);
    assert.equal(maps.length, negated ? 4 : 24);
    const layers = [atoms];
    const known = new Uint8Array(1 << care.length);
    for (const atom of atoms) known[atom] = 1;
    for (let k = 1; k <= expected[negated].length; k++) {
        const layer = [];
        for (let left = 0; left <= (k - 1) / 2; left++) {
            for (const a of layers[left]) for (const b of layers[k - 1 - left]) {
                for (const signature of [a & b, a | b]) {
                    if (known[signature]) continue;
                    known[signature] = k + 1;
                    layer.push(signature);
                }
            }
        }
        layers.push(layer);
        const pending = new Set(layer);
        let min = Infinity;
        let orbits = 0;
        for (const signature of pending) {
            pending.delete(signature);
            for (const map of maps) {
                let image = 0;
                for (let i = 0; i < map.length; i++) if (signature & (1 << i)) image |= map[i];
                assert.equal(known[image], k + 1);
                pending.delete(image);
            }
            min = Math.min(min, k + outerMinimum(on, off, signature));
            orbits++;
        }
        assert.deepEqual([layer.length, orbits, min], expected[negated][k - 1]);
        console.log(JSON.stringify({ negated, helperGates: k, signatures: layer.length, orbits, minimum: min }));
    }
}
