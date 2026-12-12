# Two reused binary gates in a one-NOT circuit

Let $f$ be the [seven-input truth table](README.md) with decimal value $27018376255036494321698597066071$. Suppose a circuit for $f$ uses at most 16 gates, one NOT, and exactly two reused binary gates after contracting NOT chains. Then the union of the binary ancestor cones of its two reused gates, counting both gates, has **at least four binary gates**.

The [one-NOT reduction](README.md) leaves a positive circuit for the complement $g$ with at most 15 binary gates. Both reused gates survive, because a circuit with at most one reused binary gate cannot compute $g$ at that budget. Call the two shared values $x$ and $y$, in topological order. Cutting their reads leaves a positive formula that can use raw inputs and $x,y$ as leaves. Every other binary gate in the union of the two cones has one reader. None of those gates can also feed the remaining formula directly, since that would give a third reused gate.

With two gates in the union, $x$ reads raw inputs and $y$ reads raw inputs or $x$. With three gates, write $z$ for the extra gate. If $z$ feeds $x$, it reads raw inputs and $y$ reads raw inputs or $x$. A direct read of $z$ by $y$ as well would make $z$ a third reused gate. If $z$ feeds $y$, place it between $x$ and $y$, ordering independent gates as needed. Then $x$ reads raw inputs, $z$ reads raw inputs or $x$, and $y$ reads raw inputs, $x$, or $z$. These constructions exhaust the possible inputs of the two shared values. The verifier allows redundant operands and tests the two-gate possibilities again at the three-gate budget.

For each pair, record the signatures of $x$ and $y$ on the 10 minimal true and eight maximal false rows of $g$. The [separator recurrence](small-cone.md) computes the exact outer formula minimum on those samples with both signatures available freely. The verified 24 automorphisms of the truth table, and interchange of the two helper leaf names, preserve that minimum. The counts below use one representative per orbit.

| Binary gates in the union | Signature pairs | Orbits | Minimum outer gate cost | Available outer gates |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 1,603 | 126 | 14 | 13 |
| 3 | 17,536 | 1,026 | 13 | 12 |

Both minima exceed the available budget. Run `node verify-two-reused.mjs` from this directory to replay the counts and minima.

The [four-gate calculation](two-reused-four/README.md) strengthens this lower bound to five gates in the union.
