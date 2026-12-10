# A two-sided shared-cone bound with a raw negation

Consider an at-most-16-gate circuit for the L-meta-97013 truth table \(27018376255036494321698597066071\). Suppose it has exactly two NOTs, exactly one of those NOTs reads a raw input directly, and exactly one binary gate is reused after tracing operands through NOTs. The reused gate's cone has between **five and nine binary gates**, including that gate. In the circuit retained below the output NOT, the reused gate is read at most **six** times. This note supplies the upper and multiplicity bounds. [Lower bound and replay](README.md)

The [extension through signature cost six](layers-5-6/README.md) strengthens the combined bounds to seven through nine binary gates and at most four reads.

## Reduction to an outer formula

Write \(f\) for the table and \(g=\neg f\), with input index \(\sum_{i=0}^6 2^i x_i\). Let \(\neg x_i\) be the raw NOT. Replace the other NOT by a new input \(y\) and fix \(x_i\). The remaining function is monotone in the unfixed raw inputs and in \(y\). The two endpoints of each fixed-bit cofactor of \(f\) are 1 and 0. Therefore the remaining function is 1 at \((0^6,1)\) and 0 at \((1^6,0)\), and monotonicity makes it equal to \(y\) everywhere. Retaining only the other NOT and its ancestors gives an output NOT whose operand computes \(g\) with at most 14 binary gates and the literals \(x_0,\ldots,x_6,\neg x_i\) as available inputs.

After this pruning, the reused binary gate must still be reused. Otherwise the binary circuit would be a formula over those literals, and the companion verifier gives a 16-binary-gate lower bound even on its 18 samples. The cone of the surviving gate has the same ancestors as before pruning. Its output \(h\) is computed by a formula with \(k\) binary gates. Cutting its \(d\ge 2\) reads leaves an outer formula \(F(h,x_R)\) with \(q\) binary gates, where \(R\) collects distinct raw coordinates appearing with either sign. No other binary gates can be shared between the two formulas. Hence \(k+q\le14\) and \(|R|\le q+1-d\).

For an assignment \(r\) to \(R\), let \(A(r)=g(r,0^{\overline R})\) and \(B(r)=g(r,1^{\overline R})\). These are the extrema of the \(g\) cofactor by monotonicity. The outer formula is monotone in the helper \(h\), so \(F(0,r)\le A(r)\) and \(F(1,r)\ge B(r)\). When \(A(r)=0\) and \(B(r)=1\), it follows that \(F(\cdot,r)\) is the identity. On the other assignments to \(R\) the cofactor is constant. We can therefore replace the outer formula by

\[
A(x_R)\lor\bigl(h(x)\land B(x_R)\bigr).
\]

## At least five outer gates

Suppose \(q\le4\), so \(|R|\le3\). The verifier checks each of the 64 possible supports of size at most three. Except on \(\{0,1,6\},\{0,2,5\},\{0,3,4\}\), the function \(B\) is identically 1. On these nonexceptional supports, \(A\) is identically zero, a conjunction of two or three literals, or \(x_0\land(a\lor b)\) with two ordinary inputs. Thus \(h\lor A\) uses \(h\) once and costs at most \(|R|\le q\) gates after simplifying any constant.

On each exceptional support write its coordinates as \(z=x_0,a,b\). The extrema are \(A=z\land(a\lor b)\) and \(B=z\lor a\lor b\). The leaf bound gives \(q=4\) and \(d=2\). The verifier enumerates every four-gate outer formula with exactly two helper leaves, allowing the positive literals and, in turn, no negative literal or one of \(\neg z,\neg a,\neg b\). It retains the truth tables with \(F(0,r)\le A(r)\) and \(F(1,r)\ge B(r)\) for every \(r\). Every retained truth table admits an expression over the same literals with one use of \(h\) and at most three gates. For no negative literal or for \(\neg z\) there are six candidates. The choices \(\neg a\) and \(\neg b\) each add one candidate, respectively \(h\lor(z\land\neg a\land b)\) and \(h\lor(z\land a\land\neg b)\).

Substituting the inner formula for the single helper leaf now gives a formula for \(g\) with at most 14 binary gates, contrary to the verified formula lower bound. Thus \(q\ge5\) and \(k\le9\).

## At most six reads

If \(d\ge4\) and \(q\le d+2\), then \(|R|\le3\). When \(q\le5\), the support has at most two coordinates and the nonexceptional replacement already costs at most \(q\). When \(q\ge6\), even an exceptional support permits the displayed replacement with at most six gates. Either choice gives a formula for \(g\) costing at most 14 binary gates. Hence \(q\ge d+3\) for \(d\ge4\). Together with \(k\ge5\), this implies \(d\le6\).

## Replay

Run `node verify-clamp.mjs` from this directory. It checks all truth-table preconditions and the outer-formula enumeration with Node.js and its standard library. The lower bound of five gates and the formula lower bound are checked by `node verify.mjs` in the same directory.

```json
{"truthTableRows":128,"fixedBitCofactors":14,"outsideSupports":64,"exceptionalSupports":[25,37,67],"admissibleSignaturesAndLargestOneUseMinimum":[[6,3],[6,3],[7,3],[7,3]]}
```
