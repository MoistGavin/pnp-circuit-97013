import assert from "node:assert/strict";

const table = 27018376255036494321698597066071n;
const inputs = Array.from({ length: 128 }, (_, i) => i);
const inverse = (x) => 1 ^ Number((table >> BigInt(x)) & 1n);
const flip = (x, i) => x ^ (1 << i);
const indexOfBit = (bits) => 31 - Math.clz32(bits & -bits);
const variables = [0, 1, 2, 3, 4, 5, 6];

export const minTrue = inputs.filter((x) => inverse(x) &&
    variables.every((i) => !(x & (1 << i)) || !inverse(flip(x, i))));
export const maxFalse = inputs.filter((x) => !inverse(x) &&
    variables.every((i) => (x & (1 << i)) || inverse(flip(x, i))));

function literalOptions(on, off, rows, cols) {
    const options = [new Uint8Array(rows * cols), new Uint8Array(rows * cols)];
    for (let c = 1; c < cols; c++) {
        const lowest = c & -c;
        const rest = c ^ lowest;
        const y = off[indexOfBit(lowest)];
        for (let i = 0; i < on.length; i++) {
            const x = on[i];
            const offset = (1 << i) * cols;
            options[0][offset + c] = (x & ~y) & (rest ? options[0][offset + rest] : 127);
            options[1][offset + c] = (y & ~x) & (rest ? options[1][offset + rest] : 127);
        }
    }
    return options;
}

// Each state asks for a separator on the specified subsets. Phase zero accepts
// row samples and rejects column samples. Phase one reverses those roles.
export function cheapestSeparators(on, off, signed = true, includeSubsetCosts = false) {
    const rows = 1 << on.length;
    const cols = 1 << off.length;
    const states = rows * cols;
    const options = literalOptions(on, off, rows, cols);
    const cost = [new Uint16Array(states), new Uint16Array(states)];
    const split = [new Int16Array(states), new Int16Array(states)];
    const inversion = new Uint8Array(states);

    for (let r = 1; r < rows; r++) {
        const lowestRow = r & -r;
        const otherRows = r ^ lowestRow;
        const offset = r * cols;
        for (let c = 1; c < cols; c++) {
            const k = offset + c;
            for (let p = 0; p < 2; p++) {
                options[p][k] = options[p][lowestRow * cols + c] &
                    (otherRows ? options[p][otherRows * cols + c] : 127);
            }
            let best0 = options[0][k] ? 0 : 1024;
            let best1 = options[1][k] ? 0 : 1024;
            let split0 = 0;
            let split1 = 0;
            if (best0 || (signed && best1)) {
                // Inspect one of each pair of complementary partitions.
                for (let s = otherRows; s; s = (s - 1) & otherRows) {
                    const a = s * cols + c;
                    const b = (r ^ s) * cols + c;
                    const candidate0 = 1 + cost[0][a] + cost[0][b];
                    const candidate1 = 1 + cost[1][a] + cost[1][b];
                    if (candidate0 < best0) { best0 = candidate0; split0 = s; }
                    if (candidate1 < best1) { best1 = candidate1; split1 = s; }
                }
                const otherCols = c ^ (c & -c);
                for (let s = otherCols; s; s = (s - 1) & otherCols) {
                    const a = offset + s;
                    const b = offset + (c ^ s);
                    const candidate0 = 1 + cost[0][a] + cost[0][b];
                    const candidate1 = 1 + cost[1][a] + cost[1][b];
                    if (candidate0 < best0) { best0 = candidate0; split0 = -s; }
                    if (candidate1 < best1) { best1 = candidate1; split1 = -s; }
                }
            }
            split[0][k] = split0;
            split[1][k] = split1;
            cost[0][k] = best0;
            cost[1][k] = best1;
            if (signed && best0 > best1 + 1) {
                cost[0][k] = best1 + 1;
                inversion[k] = 1;
            }
            if (signed && best1 > best0 + 1) {
                cost[1][k] = best0 + 1;
                inversion[k] = 2;
            }
        }
    }

    function build(r, c, phase) {
        const k = r * cols + c;
        if (inversion[k] === phase + 1) return ["not", build(r, c, 1 - phase)];
        if (options[phase][k]) return indexOfBit(options[phase][k]);
        const s = split[phase][k];
        assert(s !== 0);
        if (s > 0) return [phase ? "and" : "or", build(s, c, phase), build(r ^ s, c, phase)];
        return [phase ? "or" : "and", build(r, -s, phase), build(r, c ^ -s, phase)];
    }
    const r = rows - 1;
    const c = cols - 1;
    const phase = signed ? 1 : 0;

    function binaryRoot(gate) {
        const splitRows = (gate === "or") !== (phase === 1);
        const full = splitRows ? r : c;
        const free = full ^ (full & -full);
        let best = 1024;
        let chosen = 0;
        for (let s = free; s; s = (s - 1) & free) {
            const a = splitRows ? s * cols + c : r * cols + s;
            const b = splitRows ? (full ^ s) * cols + c : r * cols + (full ^ s);
            const candidate = 1 + cost[phase][a] + cost[phase][b];
            if (candidate < best) {
                best = candidate;
                chosen = s;
            }
        }
        if (!chosen) return null;
        const left = splitRows ? build(chosen, c, phase) : build(r, chosen, phase);
        const right = splitRows ? build(full ^ chosen, c, phase) : build(r, full ^ chosen, phase);
        return { gates: best, formula: [gate, left, right] };
    }

    const finalState = states - 1;
    const result = {
        positive: cost[0][finalState],
        negative: signed ? cost[1][finalState] : null,
        formula: build(r, c, phase),
        nonemptyBinaryRoots: { and: binaryRoot("and"), or: binaryRoot("or") },
    };
    if (includeSubsetCosts) result.positiveSubsetCost = (rowMask, columnMask) => cost[0][rowMask * cols + columnMask];
    return result;
}

export function evaluate(formula, x) {
    if (typeof formula === "number") return (x >> formula) & 1;
    const [gate, left, right] = formula;
    if (gate === "not") return 1 ^ evaluate(left, x);
    const a = evaluate(left, x);
    const b = evaluate(right, x);
    return gate === "and" ? a & b : a | b;
}

export function errors(formula, wantMonotone = false) {
    return inputs.filter((x) => evaluate(formula, x) !== (wantMonotone ? inverse(x) : 1 ^ inverse(x)));
}

if (process.argv[1]?.endsWith("formula-97013.mjs")) {
    const on = [...minTrue, 127];
    const off = [...maxFalse, 2, 4, 8, 16, 32, 64];
    assert.deepEqual(minTrue, [3, 5, 9, 17, 22, 33, 42, 65, 76, 112]);
    assert.deepEqual(maxFalse, [1, 14, 50, 60, 84, 90, 102, 104]);
    assert(on.length === new Set(on).size && off.length === new Set(off).size);
    assert(on.every(inverse) && off.every((x) => !inverse(x)));
    const result = cheapestSeparators(on, off);
    const count = (f) => typeof f === "number" ? 0
        : f[0] === "not" ? 1 + count(f[1])
        : 1 + count(f[1]) + count(f[2]);
    assert(on.every((x) => evaluate(result.formula, x) === 0));
    assert(off.every((x) => evaluate(result.formula, x) === 1));
    assert(result.positive === 16 && result.negative === 17);
    assert.equal(count(result.formula), 17);
    assert.equal(result.formula[0], "not");
    assert.equal(count(result.formula[1]), 16);
    assert.deepEqual(errors(result.formula), []);
    assert.deepEqual(errors(result.formula[1], true), []);

    // Monotone complement witnesses on the boundary determine all 128 rows.
    const complement = cheapestSeparators(minTrue, maxFalse, false);
    const binaryRootWitnesses = {};
    for (const [gate, dual] of [["and", "or"], ["or", "and"]]) {
        const candidate = result.nonemptyBinaryRoots[gate];
        assert.equal(candidate.gates, 18);
        assert.equal(count(candidate.formula), 18);
        assert(on.every((x) => evaluate(candidate.formula, x) === 0));
        assert(off.every((x) => evaluate(candidate.formula, x) === 1));

        const upper = complement.nonemptyBinaryRoots[dual];
        assert.equal(upper.gates, 16);
        assert.equal(count(upper.formula), 16);
        assert.deepEqual(errors(upper.formula, true), []);
        const [, left, right] = upper.formula;
        const witness = [gate, ["not", left], ["not", right]];
        assert.equal(count(witness), 18);
        assert.deepEqual(errors(witness), []);
        binaryRootWitnesses[gate] = witness;
    }
    const { nonemptyBinaryRoots, ...minimum } = result;
    console.log(JSON.stringify({ on, off, ...minimum, binaryRootWitnesses, verifiedRows: inputs.length }));
}
