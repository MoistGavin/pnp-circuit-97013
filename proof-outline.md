# The six-input cofactor lower bound

Let `f` be the six-input function with decimal truth table `5934155881076055`, obtained from L-meta-97013 by fixing `x1` to false and deleting that coordinate. Let `g = ¬f`. Strict Lean checks in `VerifyCircuit97013CofactorFacts.lean` establish these facts.

- Every restriction of `f` to one coordinate value preserves essential dependence on each other coordinate. Complementing the output preserves this property.
- `f` takes values true and false at the all-zero and all-one inputs, respectively.
- `g` is true on exactly five inputs of Hamming weight two.

The structural argument below is a hand proof. `VerifyCircuit97013Conditional13.lower13` checks in Lean that a ten-gate floor for `f` implies a thirteen-gate floor for the original seven-input table.

## Read counts in a least circuit

`HasCircuitSize` allows zero- or one-input AND and OR gates, lists a possible unused second NOT input, and evaluates missing or forward wire reads as false. The accepted `clean_of` theorem gives a circuit of no greater size for a nonconstant function in which every NOT is unary, every AND or OR is binary, and every gate reads earlier wires. Among clean circuits choose one of least size. A constant gate can be substituted and simplified away. A gate equal to an earlier wire can be replaced by that wire, and a gate outside the output cone can be deleted. These operations preserve the computed function and reduce the gate count. They also preserve the AND/OR basis in the positive case, for which we choose a least positive circuit after applying the same constant and alias simplifications.

Take a least clean circuit with six essential inputs. Write `B` for its number of binary gates and `U` for its number of unary NOT gates. Every input and every gate other than the output has a reader. The output has no reader because a reader would lie outside its own output cone. The total number of read occurrences beyond the first read of each nonoutput wire is therefore

\[
2B+U-(6+B+U-1)=B-5.
\]

The first binary gate reads literals of two distinct coordinates `p` and `q`. If both literals came from the same coordinate, the gate would compute a constant or equal an earlier wire. Both coordinate paths must have a read that escapes this first binary gate. For example, fix `q` to the value that makes its literal absorb the first gate. Any dependence on `p` that passed exclusively through that gate would disappear, contradicting the lossless restriction property. Before the first binary gate, all available noninput wires are NOTs of individual inputs. A second read of the raw input wire or its negated literal is therefore necessary for each of `p` and `q`. These are different wires, so they account for at least two excess reads.

## At least eight binary gates

If `B ≤ 7`, the two required excess reads give `B = 7` and exhaust the budget. Every binary gate has a single reader unless it is the output. Contracting unary chains and pushing signs to leaves gives a binary formula with eight literal occurrences. Exactly `p` and `q` occur twice, and the four other coordinates occur once.

For an input occurring once, consider its sibling subtree at its first binary parent. The sibling cannot contain another input occurring once, since setting the first input to the absorbing value would erase the second. A sibling consisting of a single literal is also impossible, since pinning that literal to the absorbing value would erase the first input. Thus each of the four single-occurrence leaves needs a sibling containing at least two occurrences of `p` or `q`.

These sibling subtrees are disjoint. Equal siblings would force two distinct leaves to occupy the same child position at their first binary parent. A proper containment would put the smaller sibling's anchor leaf inside the larger sibling, which cannot contain a single-occurrence leaf. The four siblings would require eight repeated occurrences, while the formula has four. Therefore `B ≥ 8`.

## Reduction to an eight-gate increasing circuit

A circuit of at most nine gates for `f` would have eight binary gates and exactly one NOT. At least one NOT is necessary because the output falls between the two endpoint inputs. Let `t(x)` be the input to that NOT. The prefix computing `t` uses only AND and OR, so `t` is increasing. Replace the NOT output by an independent bit `u` and call the resulting increasing function `H(x,u)`. If `t` had equal endpoint values, `u = ¬t(x)` would be the same bit at both endpoints. Monotonicity of `H` at that fixed bit would contradict the fall of `f`. Thus `t(0) = false` and `t(1) = true`.

The endpoint identities now read `H(0,1) = true` and `H(1,0) = false`. Monotonicity gives `H(x,1) = true` and `H(x,0) = false` for every `x`. It follows that `H(x,u) = u` and `t(x) = g(x)`. The positive prefix therefore computes `g` with at most eight binary gates.

## Eight positive binary gates with no shared gate

Take a least positive circuit for `g` of at most eight gates. The preceding binary bound applies to `g`, so there are eight gates and three excess reads. The first-gate coordinates `p` and `q` use two of them. Suppose the third read goes to an input. The circuit then unrolls into a formula with nine leaves. If the third excess read goes to `p` or `q`, its four single-occurrence leaves need eight repeated leaves and have only five. The remaining case has three coordinates occurring twice and three occurring once.

Each single-occurrence leaf needs a disjoint sibling with two repeated leaves, and all six repeated leaves are used by those siblings. Each of the three components thus consists of one single-occurrence anchor joined to a pair gate on two repeated inputs. The pair gates use different inputs at each gate, since otherwise the gate would equal an earlier wire. Each of the three repeated coordinates occurs twice, yielding the three pair edges of a triangle.

Each component has form `a ∨ (p ∧ q)` or `a ∧ (p ∨ q)`. An AND pair can be forced to zero by pinning one of its inputs, so its anchor gate must use OR to preserve the anchor. An OR pair can be forced to one, so its anchor gate must use AND. Fixing an anchor can make the component constant. Its first outer merge must regard this constant as neutral, since it would otherwise erase a unique anchor in the other branch. The first outer gate therefore joins two components of the corresponding type, and the final gate must likewise regard the third component's constant as neutral.

| First outer gate | Final outer gate | True weight-two inputs |
| --- | --- | --- |
| AND | AND | 0 |
| AND | OR | 3 |
| OR | AND | 0 |
| OR | OR | 6 |

An OR-anchored component takes value one on its pair and on settings that turn on its anchor. Conjoining two OR-anchored components makes only the pair of their two anchors true at weight two. An AND-anchored component takes value one on exactly the two pairs containing its anchor and either of its pair variables. These pair tests give the table. None of the four counts is five.

## Eight positive binary gates with one shared gate

Suppose the third excess read goes to a gate output `h`. It is the only shared gate. The cone of `h` is a formula, and replacing both external uses of `h` by a leaf `Z` makes the outer circuit a formula. The two repeated raw inputs `p` and `q` have four occurrences in total across the inner and outer formulas before `Z` is expanded. The four other raw inputs occur once. Let `v` of these single-occurrence inputs lie inside `h`, and let the inner formula contain `k` occurrences of `p` and `q`.

Each inner singleton needs a disjoint sibling with at least two repeated leaves by the same argument as before. Both uses of `h` would lose any dependence erased inside it, and an inner singleton occurs nowhere else. Consequently `k ≥ 2v` and `v ≤ 2`. As `h` is a binary gate, `k ≥ 2` also holds when `v = 0`. In the outer formula there are `4 − v` singleton leaves, `4 − k` repeated raw leaves, and two copies of `Z`. The outer singleton siblings are disjoint and cannot contain an outer singleton. A sibling consisting of just one repeated raw leaf is impossible by absorption.

### No singleton inside `h`

There are four outer singleton leaves and at most four possible sibling leaves. To give each singleton a sibling requires four resources, with `k = 2`. Two of those resources are lone repeated raw leaves, which cannot be siblings.

### One singleton inside `h`

There are three outer singletons. If `k = 3`, only three sibling leaves remain, one of which is a lone repeated raw leaf. If `k = 4`, only two remain. Therefore `k = 2`. The outer resources are two repeated raw leaves and two copies of `Z`. The unique admissible allocation gives one singleton a sibling containing both raw leaves and gives the other two singletons a lone `Z` sibling.

Inside `h`, the inner singleton is joined to the two-leaf pair at the root. Pinning that singleton can force `h` to a constant. Both outer gates that attach to `Z` must use the operator for which this constant is neutral. Up to exchanging AND and OR, the two attached components are `A ∨ h` and `B ∨ h`. Let `D` denote the component that uses the two raw leaves.

If the two `h` components are siblings, they can be joined with two gates instead of three by distributivity or idempotence. If both outer joins use the same operator, reassociate to make the `h` components siblings. In the mixed cases the following identities reduce four gates to three.

\[
((A\lor h)\land D)\lor(B\lor h) = h\lor B\lor(A\land D)
\]

\[
((A\lor h)\lor D)\land(B\lor h) = h\lor((A\lor D)\land B)
\]

The dual identities handle two AND attachments. Any of these changes produces at most seven binary gates, contradicting the binary lower bound.

### Two singletons inside `h`

All four occurrences of `p` and `q` lie inside `h`. Each inner singleton is anchored to a two-leaf sibling. These two components consume all six inner leaves and are joined at the root of `h`. A pair of two copies of the same raw input would let pinning that input erase the component's anchor, so both pair gates use `p,q`. If both pairs used the same operator, its absorbing value at `p` would erase `q` from both components and hence from the output. Their operators therefore differ.

When the AND pair is forced to zero, its anchor must remain essential, so the component uses OR with its anchor. When the OR pair is forced to one, its anchor must remain essential, so the other component uses AND. The components thus have forms `u ∨ (p ∧ q)` and `w ∧ (p ∨ q)`. An AND root for `h` lets the restriction `w = 0` erase `u`. An OR root for `h` lets `u = 1` erase `w`. Both singletons reach the output solely through `h`, so both choices contradict the lossless restriction property.

The cases exclude an eight-gate positive circuit for `g`, so the endpoint argument shows that `f` needs at least ten signed gates. Lean checks both internal-sharing cases in `VerifyCircuit97013InternalOne.lean` and `VerifyCircuit97013InternalTwo.lean` and checks the raw-repeat case in `VerifyCircuit97013RawExclusion.lean`. The assembled theorem `VerifyCircuit97013ExactLower13.lower13` gives the thirteen-gate lower bound for the original table. It reports only `propext`, `Classical.choice` and `Quot.sound`.

The assembled `bounds` theorem pairs the lower bound with the verified 17-gate circuit for the same table, 27018376255036494321698597066071. The five-input LRAT certificate and its Lean verification are included in `src/`. Follow the [replay instructions](README.md#replay) to rebuild the proof from source.
