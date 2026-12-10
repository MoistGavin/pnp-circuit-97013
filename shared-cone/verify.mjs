import assert from "node:assert/strict";

const table = 27018376255036494321698597066071n;
const inputs = Array.from({ length: 128 }, (_, row) => row);
const bits = Array.from({ length: 7 }, (_, i) => 1 << i);
const fullInput = 127;
const g = (row) => 1 ^ Number((table >> BigInt(row)) & 1n);

assert.equal(g(0), 0);
assert.equal(g(fullInput), 1);
for (const row of inputs) for (const bit of bits) {
    assert(g(row) <= g(row | bit));
}

const positives = inputs.filter(row => g(row) && bits.every(bit => !(row & bit) || !g(row ^ bit)));
const negatives = inputs.filter(row => !g(row) && bits.every(bit => (row & bit) || g(row | bit)));

function commonLiterals(samples, wantTrue) {
    const mask = new Uint8Array(1 << samples.length);
    mask[0] = fullInput;
    for (let subset = 1; subset < mask.length; subset++) {
        const bit = subset & -subset;
        const row = samples[31 - Math.clz32(bit)];
        mask[subset] = mask[subset ^ bit] & (wantTrue ? row : fullInput ^ row);
    }
    return mask;
}

function positiveFormulaMinimum() {
    const on = commonLiterals(positives, true);
    const off = commonLiterals(negatives, false);
    const width = off.length;
    const cost = new Uint8Array(on.length * width);
    for (let rows = 1; rows < on.length; rows++) for (let cols = 1; cols < width; cols++) {
        if (on[rows] & off[cols]) continue;
        let best = 255;
        const rowMask = rows & (rows - 1);
        for (let part = rowMask; part; part = (part - 1) & rowMask) {
            best = Math.min(best, 1 + cost[part * width + cols] + cost[(rows ^ part) * width + cols]);
        }
        const colMask = cols & (cols - 1);
        for (let part = colMask; part; part = (part - 1) & colMask) {
            best = Math.min(best, 1 + cost[rows * width + part] + cost[rows * width + (cols ^ part)]);
        }
        cost[rows * width + cols] = best;
    }
    return cost.at(-1);
}

const monotoneFormulaMinimum = positiveFormulaMinimum();
assert.equal(monotoneFormulaMinimum, 16);

const oppositePairsWithZero = [25, 37, 67];
const ordinaryStars = [22, 42, 76, 112];
let supports = 0;
for (const raw of inputs) {
    if (bits.filter(bit => raw & bit).length > 3) continue;
    supports++;
    const outside = fullInput ^ raw;
    for (const row of inputs) {
        if (row & outside) continue;
        const star = ordinaryStars.some(mask => (row & mask) === mask);
        const pairWithZero = Boolean((row & 1) && (row & 126));
        assert.equal(g(row), Number(star || pairWithZero));
        assert.equal(g(row | outside), Number(!oppositePairsWithZero.includes(raw) || row !== 0));
    }
}
assert.equal(supports, 64);

// The four free inputs to the outer formula are h, z, a and b, in that order.
const atoms = [0xaaaa, 0xcccc, 0xf0f0, 0xff00];
const layers = [atoms.map((mask, i) => [mask, Number(i === 0)])];
for (let cost = 1; cost <= 4; cost++) {
    const layer = new Map();
    for (let leftCost = 0; leftCost <= (cost - 1) / 2; leftCost++) {
        const rightCost = cost - 1 - leftCost;
        for (const [left, l] of layers[leftCost]) for (const [right, r] of layers[rightCost]) {
            const copies = l + r;
            if (copies > 2) continue;
            for (const mask of [left & right, left | right]) layer.set(3 * mask + copies, [mask, copies]);
        }
    }
    layers.push([...layer.values()]);
}

const [h, z, a, b] = atoms;
const A = z & (a | b);
const B = z | a | b;
const admissible = new Set();
for (const [mask, copies] of layers[4]) {
    if (copies === 2 && !(mask & ~h & ~A) && !((~mask) & h & B)) admissible.add(mask);
}

const replacements = new Set([
    h, h | (z & a), h | (z & b), h | (z & a & b), h | (z & (a | b)), h & (z | a | b),
]);
assert.deepEqual(admissible, replacements);
const oneUse = new Set(layers.slice(0, 4).flatMap(layer =>
    layer.filter(([, copies]) => copies === 1).map(([mask]) => mask)));
assert([...admissible].every(mask => oneUse.has(mask)));

console.log(JSON.stringify({
    verifiedTruthTableRows: inputs.length,
    monotoneFormulaMinimum,
    outsideSupports: supports,
    exceptionalSupports: oppositePairsWithZero,
    exceptionalOuterFunctions: admissible.size,
}));
