# A circuit of at most 16 gates for L-meta-97013 must reuse a binary gate

Let \(f\) have decimal truth table \(27018376255036494321698597066071\), with bit \(\sum_{i=0}^6 2^i x_i\) denoting its value at \(x\). Count every binary AND, binary OR, and unary NOT gate once. In the cone of the output, trace each binary operand and the circuit output backward through all preceding NOTs, recording their parity. Every circuit for \(f\) of size at most 16 has a binary gate reached by the traces of at least two binary operand slots.

## Two binary formula bounds

The verifier uses 22 sample inputs labeled by \(\neg f\). It minimizes the binary AND/OR gate count for separating the samples with any allowed literals as free leaves. For any nonempty subsets of the two labels, a single permitted literal that separates them has cost zero. At an OR, partition the positive subset into the inputs accepted by the two children, assigning a sample accepted by both to either child. Each child rejects the whole negative subset. At an AND, partition the negative subset, and each child accepts the whole positive subset. An empty part means one child already solves the entire separation, so a minimum separator needs only nonempty splits. Every split combines child separators into a correct parent and costs one gate plus the two child costs. This proves the recurrence by induction on the total number of samples in the state.

With all fourteen literals allowed, the minimum on the samples is 14 binary gates. With all seven positive literals and only \(\neg x_i\) allowed, the minimum on the samples is 16 binary gates for each \(i=0,\ldots,6\). The 22 samples and the free-signs check come from the earlier `verify-circuit97013-signed-tree.py` and `circuit97013-binary-floor11.md`. The JavaScript replay reimplements their binary separator recurrence and runs the seven tests with one negative literal available. The proof also uses the published lower bound of 17 total gates for a formula computing \(f\). [Published formula proof and replay](https://github.com/MoistGavin/pnp-circuit-97013/blob/main/formula/README.md)

## From formula bounds to binary reuse

Suppose a circuit of size at most 16 has no binary gate used in two operand slots after tracing through NOTs. Discard gates outside the output cone. Contracting the traced NOTs gives a binary formula with signed edges. Moving each sign to the leaves by De Morgan's laws preserves the binary gate count. Applying this to the complement gives a formula with arbitrary literal signs for \(\neg f\). The first sample bound implies that the circuit has at least 14 binary gates and at most two NOTs. At least one NOT is needed since \(f(0,\ldots,0)=1\) and \(f(1,\ldots,1)=0\).

Trace each NOT's operand backward through preceding NOTs to a raw input or binary gate. If all NOTs trace to binary gates, expanding the unary chains makes the original circuit a formula with the same gate count. Such a NOT can occur on only one expanded chain, since the binary gate has only one use in the contracted output cone. The 17-gate formula bound excludes this case. If all NOTs trace to raw inputs, the circuit is increasing in every coordinate except the at most two inputs reached by those traces. The truth table has a decreasing edge in every coordinate, so this case is also impossible. These arguments cover two consecutive NOTs, since their traces reach the same input or gate. They also cover a single NOT.

It remains to consider one NOT directly on a raw input, namely \(\neg x_i\), and another tracing to a binary gate. Replace the latter NOT's output by a new input \(y\). On fixing \(x_i=b\), the rest of the circuit computes an increasing function \(H_b(u,y)\), where \(u\) is the other six inputs. The gate for \(\neg x_i\) now supplies a constant. The truth table has \(f(b,0^6)=1\) and \(f(b,1^6)=0\) for each \(b\), with the fixed coordinate placed at position \(i\). Monotonicity in \(y\) therefore gives \(H_b(0^6,1)=1\) and \(H_b(1^6,0)=0\). Monotonicity in \(u\) gives \(H_b(u,y)=y\) for every \(u,y\). The NOT replaced by \(y\) already computes \(f\), so its operand computes \(\neg f\). This reasoning applies in either gate order.

The operand cone has no reused binary gate. Reading it as an AND/OR formula, its permitted leaves are the seven raw inputs and any number of copies of \(\neg x_i\). The second sample bound requires at least 16 binary gates in this cone. Together with the two NOTs this exceeds the budget, completing the proof.

## Replay

Run from this directory with Node.js and its standard library.

```sh
node verify.mjs
```

```json
{"freeSigns":14,"singleNegatedInput":[16,16,16,16,16,16,16],"verifiedTruthTableRows":128}
```
