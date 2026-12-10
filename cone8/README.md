# Eight-gate first-NOT ledgers for L-meta-97013

Gavin Lewis (MoistGavin), December 2026

These are the recorded finite-case ledgers for the seven-input truth table `27018376255036494321698597066071`. They cover the branch of a hypothetical 14-gate circuit in which the earliest NOT has exactly eight binary ancestors, and those ancestors collectively read all seven inputs. The 16 operand slots require at least seven raw-input reads and at least seven internal reads to connect the binary ancestors. That leaves five checked multiplicity cases, grouped in the archive as follows.

| Internal reads | Case | Labeled candidates after initial cuts |
| ---: | --- | ---: |
| 9 | One tripled internal gate | 5,599 |
| 9 | Two doubled internal gates, nested or disjoint | 27,604 |
| 8 | One doubled internal gate and one doubled raw input | 143,900 |
| 7 | One tripled raw input | 1,213 |
| 7 | Two doubled raw inputs | 116,361 |

The checkers verify live operand references, the relevant multiplicity pattern, and coverage of the labeled candidates in each stored ledger. For the three repeated-raw ledgers, the checker also tests the covered binary budgets and required recorded second-NOT solver verdicts. These checks read the stored verdicts. A fresh solver run and regeneration of the initial catalogs are separate verification steps. The repository's Lean-checked bounds of 13–17 apply to general circuits.

## Replay the ledger checks

Download `circuit97013-cone8-ledgers.tar.gz` from the [release](https://github.com/MoistGavin/pnp-circuit-97013/releases/tag/cone8-ledgers-2026-12-10) and extract it into an empty directory. The commands use only the Python 3 standard library.

```sh
tar -xzf circuit97013-cone8-ledgers.tar.gz
python3 -B cone8/circuit97013_cone8_shared_verify.py cone8/tripled cone8/doubled
for case in one-shared tree-triple tree-double; do
  python3 -B cone8/circuit97013_cone8_repeated_verify.py "$case" "cone8/$case"
done
```

The output should confirm coverage of all 294,677 labeled candidates in the table. The archived case directories contain the original numerical data fields used by these two checkers.
