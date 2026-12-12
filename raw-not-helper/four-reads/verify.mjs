import assert from 'node:assert/strict';

const target = 27018376255036494321698597066071n;
const g = row => 1 ^ Number(target >> BigInt(row) & 1n);
const coordinates = Array.from({length: 7}, (_, i) => i);
const rows = Array.from({length: 128}, (_, i) => i);
const all = (1n << 32n) - 1n;
const localRows = Array.from({length: 16}, (_, i) => i);
const localAtoms = [0, 1, 2, 3].map(i => localRows.reduce((mask, row) => mask | (row >> i & 1 ? 1 << row : 0), 0));
const atoms = localAtoms.map(v => BigInt(v) | BigInt(v) << 16n);
const helper = 0xffff0000n;

assert.equal(g(0), 0);
assert.equal(g(127), 1);
for (const i of coordinates) {
    assert.equal(g(1 << i), 0);
    assert.equal(g(127 ^ (1 << i)), 1);
    assert(rows.every(r => g(r) <= g(r | 1 << i)));
}

function signedFormulaMinimum(negated) {
    const size = [rows.filter(r => g(r) && coordinates.every(i => !(r & 1 << i) || !g(r ^ 1 << i))),
        rows.filter(r => !g(r) && coordinates.every(i => r & 1 << i || g(r | 1 << i)))];
    assert.deepEqual(size.map(a => a.length), [10, 8]);
    const samples = size.map((list, want) => list.map(r => {
        const values = r | ((1 ^ (r >> negated & 1)) << 7);
        return want === 0 ? values : 255 ^ values;
    }));
    const common = samples.map(list => {
        const masks = new Uint8Array(1 << list.length);
        masks[0] = 255;
        for (let s = 1; s < masks.length; s++) {
            const bit = s & -s;
            masks[s] = masks[s ^ bit] & list[31 - Math.clz32(bit)];
        }
        return masks;
    });
    const [pCount, nCount] = common.map(v => v.length);
    const cost = new Uint8Array(pCount * nCount);
    for (let p = 1; p < pCount; p++) for (let n = 1; n < nCount; n++) {
        if (common[0][p] & common[1][n]) continue;
        let best = 254;
        const freeP = p & (p - 1);
        for (let a = freeP; a; a = (a - 1) & freeP) {
            best = Math.min(best, 1 + cost[a*nCount+n] + cost[(p^a)*nCount+n]);
        }
        const freeN = n & (n - 1);
        for (let b = freeN; b; b = (b - 1) & freeN) {
            best = Math.min(best, 1 + cost[p*nCount+b] + cost[p*nCount+(n^b)]);
        }
        cost[p*nCount+n] = best;
    }
    return cost.at(-1);
}

const formulaMinima = coordinates.map(signedFormulaMinimum);
assert.deepEqual(formulaMinima, [16, 16, 16, 16, 16, 16, 16]);

function affordableEndpoints() {
    const best = new Map(localAtoms.map(a => [a, 0]));
    const layers = [new Set(localAtoms)];
    for (let k = 1; k <= 9; k++) {
        const layer = new Set();
        for (let i = 0; i <= (k - 1) / 2; i++) for (const a of layers[i]) for (const b of layers[k - 1 - i]) {
            if (!best.has(a & b)) layer.add(a & b);
            if (!best.has(a | b)) layer.add(a | b);
        }
        for (const value of layer) best.set(value, k);
        layers.push(layer);
    }
    assert.equal(best.size, 166);
    return best;
}

function endpoints(selected) {
    const support = selected.reduce((mask, i) => mask | 1 << i, 0);
    let lower = 0, upper = 0;
    for (const local of localRows) {
        const r = selected.reduce((mask, i, j) => mask | (local >> j & 1) << i, 0);
        lower |= g(r) << local;
        upper |= g(r | (127 ^ support)) << local;
    }
    return [lower, upper];
}

const best = affordableEndpoints();
const costs = new Map();
const troublesome = [];
const inexpensive = [];
for (let i = 0; i < 7; i++) for (let j = i + 1; j < 7; j++) for (let k = j + 1; k < 7; k++) for (let l = k + 1; l < 7; l++) {
    const support = [i, j, k, l];
    const [a, b] = endpoints(support);
    assert.equal(a & ~b, 0);
    const cost = a === 0 && b === 65535 ? 0 : a === 0 ? 1 + best.get(b) : b === 65535 ? 1 + best.get(a)
        : 2 + best.get(a) + best.get(b);
    costs.set(cost, (costs.get(cost) ?? 0) + 1);
    if (cost > 7) troublesome.push({support, a, b, cost});
    else inexpensive.push(support.reduce((mask, i) => mask | 1 << i, 0));
}
assert.deepEqual([...costs.entries()].sort((a,b) => a[0] - b[0]), [[0,3],[3,12],[4,4],[7,12],[11,4]]);
for (const mask of rows) if (popcount(mask) <= 3) assert(inexpensive.some(s => (mask & s) === mask));
function popcount(n) {
    let count = 0;
    for (; n; n &= n - 1) count++;
    return count;
}

function exactlyFourReads(signedAtoms) {
    const grid = Array.from({length: 5}, () => Array.from({length: 16}, () => new Set()));
    grid[1][0].add(helper);
    signedAtoms.forEach((a, i) => grid[0][1 << i].add(a));
    for (let leaves = 2; leaves <= 8; leaves++) for (let mask = 0; mask < 16; mask++) {
        const h = leaves - popcount(mask);
        if (h < 0 || h > 4) continue;
        const result = grid[h][mask];
        for (let left = mask; ; left = (left - 1) & mask) {
            const right = mask ^ left;
            for (let j = 0; j <= h; j++) {
                const p = h - j;
                if (left + j === 0 || right + p === 0 || 16 * j + left > 16 * p + right) continue;
                for (const a of grid[j][left]) for (const b of grid[p][right]) {
                    result.add(a | b);
                    result.add(a & b);
                }
            }
            if (!left) break;
        }
    }
    return grid[4][15];
}

function oneHelper(negative) {
    const raw = new Set(atoms);
    if (negative >= 0) raw.add(atoms[negative] ^ all);
    const families = [[raw], [new Set([helper])]];
    const known = [new Set(raw), new Set([helper])];
    for (let k = 1; k <= 7; k++) {
        for (let h = 0; h <= 1; h++) {
            const out = new Set();
            for (let i = 0; i <= k - 1; i++) {
                const A = families[h][i], B = families[0][k - 1 - i];
                for (const a of A) for (const b of B) {
                    if (!known[h].has(a | b)) out.add(a | b);
                    if (!known[h].has(a & b)) out.add(a & b);
                }
            }
            for (const candidate of out) known[h].add(candidate);
            families[h].push(out);
        }
    }
    return families[1];
}

assert.deepEqual(troublesome.map(record => record.support),
    [[0,1,2,4], [0,1,3,5], [0,2,3,6], [0,4,5,6]]);
assert(troublesome.every(({a,b}) => a === 60072 && b === 65534));
const [A, B] = [60072n, 65534n << 16n];
const experiments = [];
for (let negative = -1; negative < 4; negative++) {
    const chosen = atoms.map((a, i) => i === negative ? a ^ all : a);
    const signatures = exactlyFourReads(chosen);
    const admissible = [...signatures].filter(s => !(s & ~helper & ~A) && !((s ^ all) & B));
    const choices = oneHelper(negative);
    const solved = [];
    let maxReplacement = 0;
    for (const s of admissible) {
        const constantZero = (B >> 16n) ^ 65535n;
        const constantOne = A;
        const mixed = (B >> 16n) & ~A;
        const trueRows = (mixed << 16n) | (constantOne << 16n) | (constantOne & s);
        const falseRows = mixed | constantZero | ((constantZero << 16n) & (s ^ all));
        assert.equal(trueRows & falseRows, 0n);
        assert.equal(s & trueRows, trueRows);
        assert.equal(s & falseRows, 0n);
        const minimum = choices.findIndex(layer => [...layer].some(f => (f & trueRows) === trueRows && !(f & falseRows)));
        maxReplacement = Math.max(maxReplacement, minimum);
        if (minimum < 0) solved.push(s.toString(16));
    }
    experiments.push({negative, signatures: signatures.size, admissible: admissible.length,
        maximumOneUseCost: maxReplacement, noReplacement: solved});
}
assert.deepEqual(experiments.map(r => [r.signatures, r.admissible, r.maximumOneUseCost, r.noReplacement.length]),
    [[953,26,4,0], [953,3,3,0], [953,13,3,0], [953,13,3,0], [953,13,3,0]]);
console.log(JSON.stringify({formulaMinima, costs: [...costs.entries()].sort((a,b) => a[0] - b[0]), troublesome, experiments}));
