import VerifyCircuit97013PositiveLayout
import VerifyCircuit97013TightFormula

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace VerifyCircuit97013RawTriangle

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.MetaComplexity.Helpers.Readers
open VerifyCircuit97013Endpoint VerifyCircuit97013FormulaLedger VerifyCircuit97013TightFormula
open VerifyCircuit97013Unroll VerifyCircuit97013PositiveLayout
open scoped BigOperators

private theorem anchor_leaves {n : Nat} {S : Finset (Fin n)} {F : Formula n} (anchor : F.anchor S) : F.leaves = 1 := by
  cases F with
  | lit i phase => rfl
  | merge op l r => exact (show False from anchor).elim

private theorem output_valid (D : Layout) : D.output < 6 + D.gates.length := by
  by_contra h
  obtain ⟨x,y,neq⟩ := dep_nc (positive_dep 0)
  apply neq
  rw [← D.least.hev, ← D.least.hev, vl_beyond D.gates x D.output (by omega),
    vl_beyond D.gates y D.output (by omega)]

def third (D : Layout) (raw : D.extra < 6) : Fin 6 := ⟨D.extra, raw⟩

private theorem all_mass (D : Layout) (raw : D.extra < 6) (a : Fin 6 → Nat) :
    (unroll 5 D.gates D.output).mass a = (∑ i, a i) + a D.first + a D.second + a (third D raw) := by
  have eq := D.mass a
  rw [unroll_input 5 D.gates D.extra raw, Formula.mass] at eq
  simpa only [third, Nat.add_assoc] using eq

private theorem leaf_amount (D : Layout) (raw : D.extra < 6) : (unroll 5 D.gates D.output).leaves = 9 := by
  have eq := all_mass D raw (fun _ => 1)
  simpa [Formula.mass_one] using eq

theorem occurrence_amount (D : Layout) (raw : D.extra < 6) (i : Fin 6) :
    (unroll 5 D.gates D.output).occurs i = 1 + (if D.first = i then 1 else 0) +
      (if D.second = i then 1 else 0) + (if third D raw = i then 1 else 0) := by
  have eq := all_mass D raw (fun r => if r = i then 1 else 0)
  simpa [Formula.mass_indicator] using eq

private theorem sum_set (S : Finset (Fin 6)) : (∑ i, if i ∈ S then (1 : Nat) else 0) = S.card := by
  rw [Finset.sum_ite_mem]
  simp

private theorem singleton_amount (D : Layout) (raw : D.extra < 6) (S : Finset (Fin 6))
    (a : D.first ∉ S) (b : D.second ∉ S) (c : third D raw ∉ S) :
    (unroll 5 D.gates D.output).singletons S = S.card := by
  have eq := all_mass D raw (fun i => if i ∈ S then 1 else 0)
  simpa [Formula.mass_set, sum_set, a,b,c] using eq

private theorem once (D : Layout) (raw : D.extra < 6) (S : Finset (Fin 6))
    (a : D.first ∉ S) (b : D.second ∉ S) (c : third D raw ∉ S) :
    ∀ i ∈ S, (unroll 5 D.gates D.output).occurs i = 1 := by
  intro i hi
  have pa : D.first ≠ i := fun h => a (h.symm ▸ hi)
  have pb : D.second ≠ i := fun h => b (h.symm ▸ hi)
  have pc : third D raw ≠ i := fun h => c (h.symm ▸ hi)
  rw [occurrence_amount D raw i]
  simp [pa,pb,pc]

private theorem formula_stable (D : Layout) : Stable (fun x => (unroll 5 D.gates D.output).eval x) := by
  have computes : (fun x => (unroll 5 D.gates D.output).eval x) = positiveCofactor := funext D.evaluates
  rw [computes]
  exact fun p q difference b => positive_keeps p q difference (positive_dep q) b

private theorem no_anchor (D : Layout) (raw : D.extra < 6) (S : Finset (Fin 6)) :
    ¬ (unroll 5 D.gates D.output).anchor S := by
  intro anchor
  have one := anchor_leaves anchor
  have nine := leaf_amount D raw
  omega

theorem third_distinct (D : Layout) (raw : D.extra < 6) :
    third D raw ≠ D.first ∧ third D raw ≠ D.second := by
  let S := ((Finset.univ : Finset (Fin 6)).erase D.first).erase D.second
  have a : D.first ∉ S := by simp [S]
  have b : D.second ∉ S := by simp [S]
  have card : S.card = 4 := by
    have secondMem : D.second ∈ (Finset.univ : Finset (Fin 6)).erase D.first := by simp [D.distinct.symm]
    change (((Finset.univ : Finset (Fin 6)).erase D.first).erase D.second).card = 4
    rw [Finset.card_erase_of_mem secondMem, Finset.card_erase_of_mem (Finset.mem_univ D.first),
      Finset.card_univ, Fintype.card_fin]
  have member : third D raw ∈ S := by
    by_contra absent
    have budget := lossless_formula_budget S (unroll 5 D.gates D.output) (formula_stable D)
      (once D raw S a b absent) (no_anchor D raw S)
    rw [singleton_amount D raw S a b absent, card, leaf_amount D raw] at budget
    omega
  exact ⟨fun eq => a (eq ▸ member), fun eq => b (eq ▸ member)⟩

def anchors (D : Layout) (raw : D.extra < 6) : Finset (Fin 6) :=
  (((Finset.univ : Finset (Fin 6)).erase D.first).erase D.second).erase (third D raw)

theorem raw_triangle_shape (D : Layout) (raw : D.extra < 6) :
    let f := unroll 5 D.gates D.output
    f.Positive ∧ ∃ op inner a b c,
      Block (anchors D raw) a ∧ Block (anchors D raw) b ∧ Block (anchors D raw) c ∧
        (f = .merge op (.merge inner a b) c ∨ f = .merge op c (.merge inner a b)) := by
  intro f
  let S := anchors D raw
  have a : D.first ∉ S := by simp [S, anchors]
  have b : D.second ∉ S := by simp [S, anchors]
  have c : third D raw ∉ S := by simp [S, anchors]
  have t := third_distinct D raw
  have card : S.card = 3 := by
    have secondMem : D.second ∈ (Finset.univ : Finset (Fin 6)).erase D.first := by simp [D.distinct.symm]
    have thirdMem : third D raw ∈ ((Finset.univ : Finset (Fin 6)).erase D.first).erase D.second := by
      simp [t.1,t.2]
    change ((((Finset.univ : Finset (Fin 6)).erase D.first).erase D.second).erase (third D raw)).card = 3
    rw [Finset.card_erase_of_mem thirdMem, Finset.card_erase_of_mem secondMem,
      Finset.card_erase_of_mem (Finset.mem_univ D.first), Finset.card_univ, Fintype.card_fin]
  have shape : f.admissible S := admissible_of_lossless S f (formula_stable D) (once D raw S a b c)
  have three : f.singletons S = 3 := (singleton_amount D raw S a b c).trans card
  have tight : f.leaves = 3 * f.singletons S := by rw [three, show f.leaves = 9 from leaf_amount D raw]
  exact ⟨unroll_positive D.least.hcl D.positive D.output (output_valid D),
    tight_three (tight_classification S f shape tight) three⟩

#print axioms third_distinct
#print axioms raw_triangle_shape

end VerifyCircuit97013RawTriangle
