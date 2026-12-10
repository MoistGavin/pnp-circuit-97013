import assert from "node:assert/strict";

const table = 27018376255036494321698597066071n;
const inputCount = 7;
const fullInput = (1 << inputCount) - 1;
const allLiterals = (1 << (2 * inputCount)) - 1;
const positives = [3, 5, 9, 17, 22, 33, 42, 65, 76, 112];
const negatives = [1, 14, 50, 60, 84, 90, 102, 104, 2, 4, 8, 16];
const target = (row) => Number((table >> BigInt(row)) & 1n);

assert.equal(new Set([...positives, ...negatives]).size, 22);
assert(positives.every((row) => target(row) === 0));
assert(negatives.every((row) => target(row) === 1));
assert.equal(target(0), 1);
assert.equal(target(fullInput), 0);

for (let input = 0; input < inputCount; input++) {
    const bit = 1 << input;
    // These are the two additional endpoints of the cofactors at this input.
    assert.equal(target(bit), 1);
    assert.equal(target(fullInput ^ bit), 0);

    let decreasingEdge = false;
    for (let row = 0; row <= fullInput; row++) {
        if (row & bit) continue;
        const lo = target(row);
        const hi = target(row | bit);
        assert(lo >= hi);
        decreasingEdge ||= lo > hi;
    }
    assert(decreasingEdge);
}

function subsetLiterals(samples, allowedLiterals, wanted) {
    const common = new Uint16Array(1 << samples.length);
    common[0] = allowedLiterals;
    for (let subset = 1; subset < common.length; subset++) {
        const firstBit = subset & -subset;
        const row = samples[31 - Math.clz32(firstBit)];
        const trueLiterals = row | ((fullInput ^ row) << inputCount);
        const matching = wanted ? trueLiterals : allLiterals ^ trueLiterals;
        common[subset] = common[subset ^ firstBit] & matching;
    }
    return common;
}

function binaryMinimum(allowedLiterals) {
    const onLiterals = subsetLiterals(positives, allowedLiterals, 1);
    const offLiterals = subsetLiterals(negatives, allowedLiterals, 0);
    const columns = offLiterals.length;
    const costs = new Uint8Array(onLiterals.length * columns);

    for (let on = 1; on < onLiterals.length; on++) {
        const onWithoutFirst = on & (on - 1);
        const offset = on * columns;
        for (let off = 1; off < columns; off++) {
            if (onLiterals[on] & offLiterals[off]) continue;

            // Only costs below 255 are needed. Larger costs and impossibility both use 255.
            let best = 255;
            for (let part = onWithoutFirst; part; part = (part - 1) & onWithoutFirst) {
                const left = costs[part * columns + off];
                const right = costs[(on ^ part) * columns + off];
                const candidate = 1 + left + right;
                if (candidate < best) best = candidate;
            }

            const offWithoutFirst = off & (off - 1);
            for (let part = offWithoutFirst; part; part = (part - 1) & offWithoutFirst) {
                const left = costs[offset + part];
                const right = costs[offset + (off ^ part)];
                const candidate = 1 + left + right;
                if (candidate < best) best = candidate;
            }
            costs[offset + off] = best;
        }
    }
    return costs.at(-1);
}

const freeSigns = binaryMinimum(allLiterals);
const singleNegatedInput = Array.from({ length: inputCount }, (_, input) =>
    binaryMinimum(fullInput | (1 << (inputCount + input))));
assert.equal(freeSigns, 14);
assert.deepEqual(singleNegatedInput, [16, 16, 16, 16, 16, 16, 16]);
console.log(JSON.stringify({freeSigns, singleNegatedInput, verifiedTruthTableRows: 128}));
