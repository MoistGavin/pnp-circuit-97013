import assert from "node:assert/strict";
import { cheapestSeparators, maxFalse, minTrue } from "../formula/formula-97013.mjs";

const f = 27018376255036494321698597066071n;
const rows = Array.from({ length: 128 }, (_, i) => i);
const g = (x) => !(f >> BigInt(x) & 1n);
const { positiveSubsetCost } = cheapestSeparators(minTrue, maxFalse, false, true);

// The three tables allow any number of helper leaves, at most one, or none.
function enumerate(rawCount, budget) {
    const half = 1 << rawCount;
    const mask = (1n << BigInt(half)) - 1n;
    const variables = Array.from({ length: rawCount }, (_, i) => {
        let table = 0n;
        for (let assignment = 0; assignment < 2 * half; assignment++) {
            if (assignment >> i & 1) table |= 1n << BigInt(assignment);
        }
        return table;
    });
    const leaves = [...variables, mask << BigInt(half)];
    const levels = [[leaves], [leaves], [variables]];
    const lowWord = (1n << 64n) - 1n;
    // Keep the upper bits and XOR a function of them into the bottom word.
    // This bijection avoids long runs of equal bottom words in the hash sets.
    const key = half < 64 ? (word => word) : (word => {
        const high = word >> 64n;
        return word ^ ((high * 0x9e3779b97f4a7c15n) & lowWord);
    });
    const seen = levels.map(([words]) => new Set(words.map(key)));
    for (let cost = 1; cost <= budget; cost++) {
        const next = [[], [], []];
        for (let kind = 0; kind < 3; kind++) {
            const known = seen[kind];
            for (let i = 0; i < cost; i++) {
                const j = cost - i - 1;
                if (kind !== 1 && i > j) break;
                const left = levels[kind === 1 ? 2 : kind][i];
                const right = levels[kind][j];
                for (const a of left) for (const b of right) {
                    const and = a & b;
                    const andKey = key(and);
                    if (!known.has(andKey)) {
                        known.add(andKey);
                        next[kind].push(and);
                    }
                    const or = a | b;
                    const orKey = key(or);
                    if (!known.has(orKey)) {
                        known.add(orKey);
                        next[kind].push(or);
                    }
                }
            }
        }
        for (let kind = 0; kind < 3; kind++) levels[kind].push(next[kind]);
    }
    return levels[0].flat().filter(word => !seen[1].has(key(word)));
}

function* choices(start, remaining, current = []) {
    if (!remaining) {
        yield current;
        return;
    }
    for (let i = start; i <= 7 - remaining; i++) yield* choices(i + 1, remaining - 1, [...current, i]);
}

function restrictedMasks(raw) {
    const half = 1 << raw.length;
    const mask = (1n << BigInt(half)) - 1n;
    const positions = rows.map(row => 1n << BigInt(raw.reduce(
        (value, input, i) => value | (row >> input & 1) << i, 0)));
    let hasTrue = 0n;
    let hasFalse = 0n;
    for (const row of rows) {
        if (g(row)) hasTrue |= positions[row];
        else hasFalse |= positions[row];
    }
    return { half: BigInt(half), mask, positions, hasTrue, hasFalse };
}

function subsetMask(samples, positions, free) {
    return samples.reduce((mask, row, i) => positions[row] & free ? mask | (1 << i) : mask, 0);
}

function check(budget) {
    const limit = 15 - budget;
    let count = 0;
    let shortest = Infinity;
    for (let width = 0; width < budget; width++) {
        const candidates = enumerate(width, budget);
        for (const raw of choices(0, width)) {
            const { half, mask, positions, hasTrue, hasFalse } = restrictedMasks(raw);
            for (const word of candidates) {
                const off = word & mask;
                const on = word >> half;
                if ((off & hasFalse) || ((mask ^ on) & hasTrue)) continue;
                count++;
                const free = on ^ off;
                const pos = subsetMask(minTrue, positions, free);
                const neg = subsetMask(maxFalse, positions, free);
                const cost = positiveSubsetCost(pos, neg);
                assert(cost > limit, `Helper budget survives at outer size ${budget}`);
                shortest = Math.min(cost, shortest);
            }
        }
    }
    return { outerBudget: budget, helperBudget: limit, candidates: count, minimumHelperOnSamples: shortest };
}

const results = [check(5), check(6), check(7)];
assert.deepEqual(results, [
    { outerBudget: 5, helperBudget: 10, candidates: 15, minimumHelperOnSamples: 14 },
    { outerBudget: 6, helperBudget: 9, candidates: 364, minimumHelperOnSamples: 13 },
    { outerBudget: 7, helperBudget: 8, candidates: 4156, minimumHelperOnSamples: 11 },
]);
console.log(JSON.stringify(results));
