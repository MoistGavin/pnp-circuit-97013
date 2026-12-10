import assert from "node:assert/strict";

const table = 27018376255036494321698597066071n;
const rows = Array.from({ length: 128 }, (_, r) => r);
const bits = Array.from({ length: 7 }, (_, i) => 1 << i);
const g = r => 1 ^ Number((table >> BigInt(r)) & 1n);

assert.equal(g(0), 0);
assert.equal(g(127), 1);
for (const bit of bits) {
    assert.equal(g(bit), 0);
    assert.equal(g(127 ^ bit), 1);
    assert(rows.every(r => g(r) <= g(r | bit)));
}

const exceptionalSupports = [25, 37, 67];
const ordinaryStars = [22, 42, 76, 112];
let supports = 0;
for (const support of rows) {
    if (bits.filter(bit => support & bit).length > 3) continue;
    supports++;
    const outside = 127 ^ support;
    for (const r of rows) {
        if (r & outside) continue;
        const star = ordinaryStars.some(s => (r & s) === s);
        const pair = Boolean((r & 1) && (r & 126));
        assert.equal(g(r), Number(star || pair));
        assert.equal(g(r | outside), Number(!exceptionalSupports.includes(support) || r !== 0));
    }
}
assert.equal(supports, 64);

// The bits of a four-input truth table are indexed by h + 2z + 4a + 8b.
const h = 0xaaaa;
const z = 0xcccc;
const a = 0xf0f0;
const b = 0xff00;
const A = z & (a | b);
const B = z | a | b;
const monotoneReplacements = [h, h | (z & a), h | (z & b), h | (z & a & b), h | A, h & B];
const options = [
    { negative: null, additional: [] },
    { negative: z, additional: [] },
    { negative: a, additional: [h | (z & ~a & b)] },
    { negative: b, additional: [h | (z & a & ~b)] },
];

const checked = [];
for (const { negative, additional } of options) {
    const atoms = [[h, 1], [z, 0], [a, 0], [b, 0]];
    if (negative !== null) atoms.push([negative ^ 0xffff, 0]);

    const layers = [atoms];
    for (let k = 1; k <= 4; k++) {
        const layer = new Map();
        for (let left = 0; left <= (k - 1) / 2; left++) {
            for (const [x, i] of layers[left]) for (const [y, j] of layers[k - 1 - left]) {
                if (i + j > 2) continue;
                for (const signature of [x & y, x | y]) layer.set(3 * signature + i + j, [signature, i + j]);
            }
        }
        layers.push([...layer.values()]);
    }

    const admissible = new Set(layers[4].filter(([signature, uses]) =>
        uses === 2 && !(signature & ~h & ~A) && !(~signature & h & B)).map(([signature]) => signature));
    assert.deepEqual(admissible, new Set([...monotoneReplacements, ...additional]));
    let largestOneUseMinimum = 0;
    for (const signature of admissible) {
        const size = layers.findIndex(layer => layer.some(([s, uses]) => s === signature && uses === 1));
        assert(size >= 0 && size <= 3);
        largestOneUseMinimum = Math.max(largestOneUseMinimum, size);
    }
    checked.push([admissible.size, largestOneUseMinimum]);
}

assert.deepEqual(checked, [[6, 3], [6, 3], [7, 3], [7, 3]]);
console.log(JSON.stringify({
    truthTableRows: rows.length,
    fixedBitCofactors: 2 * bits.length,
    outsideSupports: supports,
    exceptionalSupports,
    admissibleSignaturesAndLargestOneUseMinimum: checked,
}));
