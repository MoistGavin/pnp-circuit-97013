# Lean-checked 13–17 gate bounds for L-meta-97013

Gavin Lewis (MoistGavin), December 2026

The seven-input Boolean function whose decimal truth table is `27018376255036494321698597066071` requires at least 13 gates and admits a circuit with 17 gates. The gate basis is AND, OR and NOT with fan-in at most two, with input wires free. For inputs \(x_0,\ldots,x_6\), read the truth-table bit at \(\sum_{i=0}^6 2^i x_i\), with the least significant bit numbered zero. The definitions are pinned to the upstream project version used for the proof. [PEqualNP circuit definitions](https://github.com/open-goat/pequalnp-proofs/blob/5ba1e089e8c30217a4ad5d6cf4d60796cac99bce/lean/PEqualNP/Defs/MetaComplexity.lean)

The lower bound combines circuit restriction and gate elimination with a Lean-checked LRAT refutation for a five-input cofactor. The direct 17-gate witness is checked on all 128 inputs. See the [proof outline](proof-outline.md), [assembled theorem](src/VerifyCircuit97013ExactLower13.lean) and [upper-bound witness](src/VerifyCircuit97013Upper17.lean).

## Replay

Use Git, Python 3.9 or newer, and Lean installed through `elan`. From the directory containing this README, fetch the pinned OpenGoat project and its Mathlib cache. The repository specifies Lean 4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. [Pinned OpenGoat commit](https://github.com/open-goat/pequalnp-proofs/commit/5ba1e089e8c30217a4ad5d6cf4d60796cac99bce)

```sh
git init pequalnp-proofs
git -C pequalnp-proofs fetch --depth=1 https://github.com/open-goat/pequalnp-proofs.git \
  5ba1e089e8c30217a4ad5d6cf4d60796cac99bce
git -C pequalnp-proofs checkout --detach FETCH_HEAD
(cd pequalnp-proofs/lean && lake exe cache get)
python3 replay.py pequalnp-proofs
```

The replay builds the four imported OpenGoat modules and recompiles all 273 supplied Lean sources in a temporary directory. Each certificate check runs in Lean. An external SAT solver is unnecessary. Use `--jobs 1` to lower peak memory. The default is two Lean processes, with a 4,800 MB cap per process. The Mathlib cache needs several gigabytes of disk space. The certificate replay can take tens of minutes.

The final output reports `propext`, `Classical.choice` and `Quot.sound` for both `VerifyCircuit97013ExactLower13.lower13` and `VerifyCircuit97013ExactLower13.bounds`. The included source establishes a size interval for this specific function.

## Formula size

The exact minimum for formulas is 17 gates for the target and 16 gates for its complement. If the target's output gate is AND or OR, the minimum is 18. The separator recurrence uses 25 sample inputs for the lower bounds and verifies the reconstructed formulas on all 128 inputs. [Formula proof and replay](formula/README.md)

Every circuit of at most 16 gates for the target reuses a binary gate after NOT chains are contracted. The proof treats reuse of raw-input negations explicitly. [Binary reuse proof and replay](binary-reuse/README.md)

A circuit with one NOT and at most one reused binary gate has exact minimum 17. In particular, a circuit of at most 16 gates that uses only one NOT must reuse at least two distinct binary gates. If exactly two are reused, the union of their binary ancestor cones contains at least five gates. [Single reuse proof and replay](shared-cone/README.md) · [Two reused gates](shared-cone/two-reused.md) · [Four-gate union exclusion](shared-cone/two-reused-four/README.md)

With two NOTs, exactly one negating a raw input, and exactly one reused binary gate, a circuit of at most 16 gates has a shared cone of seven to nine binary gates and two or three reads of that gate in the retained circuit below the output NOT. [Raw-negation proof and replays](raw-not-helper/layers-5-6/README.md) · [Four-read exclusion](raw-not-helper/four-reads/README.md)

## Circuit enumeration ledgers

The computational study of 14-gate circuits includes coverage ledgers for 294,677 candidates with eight binary ancestors before the first NOT. The archive contains the five all-input case ledgers and the corresponding coverage checks. [Ledger archive and replay](cone8/README.md)

## Provenance

The structural Lean proofs and the generated Lean modules encoding the finite certificate come from Gavin Lewis’s December 4–5, 2026 research run. The verification uses OpenGoat’s circuit semantics and LRAT checker from the pinned upstream checkout. Lean and Mathlib are fetched separately by the replay setup. [OpenGoat library and license](https://github.com/open-goat/pequalnp-proofs/tree/5ba1e089e8c30217a4ad5d6cf4d60796cac99bce)
