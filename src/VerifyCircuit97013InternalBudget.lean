import VerifyCircuit97013InternalLossless

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace VerifyCircuit97013InternalBudget

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.MetaComplexity.Helpers.Readers VerifyCircuit97013FormulaLedger VerifyCircuit97013Unroll
open VerifyCircuit97013PositiveLayout VerifyCircuit97013InternalParts VerifyCircuit97013InternalLossless
open VerifyCircuit97013PartialFormula
open scoped BigOperators

def cutWeight (i : Fin 7) : Nat := if i = Fin.last 6 then 2 else 1

theorem weight_raw (i : Fin 7) (h : i ∈ raw) : cutWeight i = 1 := by
  have neq := (Finset.mem_erase.1 h).1
  exact ite_eq_right neq

theorem weight_outside (i : Fin 7) (h : i ∉ raw) : 2 ≤ cutWeight i := by
  have eq : i = Fin.last 6 := by simpa only [raw, Finset.mem_erase, Finset.mem_univ, and_true, not_not] using h
  simp [cutWeight,eq]

theorem weight_nonzero (i : Fin 7) : 1 ≤ cutWeight i := by
  by_cases h : i = Fin.last 6 <;> simp only [cutWeight,h,ite_true,ite_false] <;> decide

theorem mass_cut (f : Formula 7) : f.mass cutWeight = f.leaves + f.occurs (Fin.last 6) := by
  have weights : cutWeight = fun i => 1 + if i = Fin.last 6 then 1 else 0 := by
    funext i
    by_cases h : i = Fin.last 6 <;> simp only [cutWeight, h, ite_true, ite_false]
  rw [weights, Formula.mass_add, Formula.mass_one, Formula.mass_indicator]

private theorem singles_sum {n : Nat} (f : Formula n) (S : Finset (Fin n)) :
    f.singletons S = ∑ i ∈ S, f.occurs i := by
  induction f with
  | lit i phase =>
      simp only [Formula.singletons, Formula.occurs, Finset.sum_ite_eq]
  | merge op l r il ir => simp only [Formula.singletons, Formula.occurs, Finset.sum_add_distrib, il, ir]

theorem singles_eq_card {n : Nat} (f : Formula n) (S : Finset (Fin n))
    (one : ∀ i ∈ S, f.occurs i = 1) : f.singletons S = S.card := by
  rw [singles_sum]
  calc
    _ = ∑ _ ∈ S, (1 : Nat) := Finset.sum_congr rfl one
    _ = _ := by simp

private theorem leaves_sum {n : Nat} (f : Formula n) : f.leaves = ∑ i, f.occurs i := by
  induction f with
  | lit i phase => simp [Formula.leaves, Formula.occurs]
  | merge op l r il ir => simp only [Formula.leaves, Formula.occurs, Finset.sum_add_distrib, il, ir]

private theorem count_cast (p q : Fin 6) (neq : p ≠ q) : Fin.castSucc p ≠ Fin.castSucc q := by
  intro eq
  exact neq (Fin.ext (congrArg (fun i : Fin 7 => i.val) eq))

private theorem inner_bound (D : Layout) (internal : 6 ≤ D.extra) :
    (inner D).leaves ≤ (innerSingles D).card + 4 := by
  rw [leaves_sum]
  have point (i : Fin 7) : (inner D).occurs i ≤
      (if i ∈ innerSingles D then 1 else 0) +
        (if i = Fin.castSucc D.first then 2 else 0) + (if i = Fin.castSucc D.second then 2 else 0) := by
    by_cases ip : i = Fin.castSucc D.first
    · rw [ip]
      have counts := occurrences_raw D internal D.first
      simp [D.distinct.symm] at counts
      simp [count_cast _ _ D.distinct]
      omega
    by_cases iq : i = Fin.castSucc D.second
    · rw [iq]
      have counts := occurrences_raw D internal D.second
      simp [D.distinct] at counts
      simp [count_cast _ _ D.distinct.symm]
      omega
    · by_cases ir : i ∈ raw
      · have base : i ∈ singles D := by simp [singles,ip,iq,ir]
        have counts := needs_single D internal i base
        by_cases inside : (inner D).occurs i = 1
        · have yes : i ∈ innerSingles D := Finset.mem_filter.2 ⟨base,inside⟩
          simp [yes,ip,iq,inside]
        · have zero : (inner D).occurs i = 0 := by omega
          rw [zero]
          exact Nat.zero_le _
      · have h : i = Fin.last 6 := by simpa only [raw, Finset.mem_erase, Finset.mem_univ, and_true, not_not] using ir
        rw [h, inner_no_cut D]
        exact Nat.zero_le _
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin 7) _ => point i)
  exact bound.trans_eq (by simp [Finset.sum_add_distrib, Finset.sum_ite_mem])

private theorem inner_two (D : Layout) (internal : 6 ≤ D.extra) : 2 ≤ (inner D).leaves := by
  obtain ⟨q, index⟩ : ∃ q, D.extra = 6+q := ⟨D.extra-6, by omega⟩
  have extraInside := Finset.mem_range.1 (Finset.mem_erase.1 D.extraLive).2
  have qvalid : q < D.gates.length := by omega
  let g := D.gates[q]
  have entry : D.gates[q]? = some g := List.getElem?_eq_getElem qvalid
  rw [inner, index, unroll_gate D.least.hcl entry]
  rcases D.least.hcl q g entry with ⟨neg,_,_,_⟩ | ⟨ops,a,b,_,_,source⟩
  · exact (D.positive g (List.mem_of_getElem? entry) neg).elim
  · have left := leaves_positive ((unroll 5 D.gates a).reindex Fin.castSucc)
    have right := leaves_positive ((unroll 5 D.gates b).reindex Fin.castSucc)
    rcases ops with op | op <;> simp only [applyGate, op, source, Formula.reindex, Formula.leaves] <;> omega

private theorem inner_no_anchor (D : Layout) (internal : 6 ≤ D.extra) : ¬ (inner D).anchor (innerSingles D) := by
  intro h
  have two := inner_two D internal
  generalize eq : inner D = f at h two
  cases f with
  | lit i phase => simp [Formula.leaves] at two
  | merge op l r => exact (show False from h)

private theorem outer_no_anchor (D : Layout) (internal : 6 ≤ D.extra) : ¬ (outer D).anchor (outerSingles D) := by
  intro h
  have two := outer_cut_twice D internal
  generalize eq : outer D = f at h two
  cases f with
  | lit i phase => by_cases same : i = Fin.last 6 <;> simp only [Formula.occurs,same,ite_true,ite_false] at two <;> omega
  | merge op l r => exact (show False from h)

theorem inner_admissible (D : Layout) (internal : 6 ≤ D.extra) :
    Admissible (innerSingles D) cutWeight (inner D) :=
  admissible_from_partial raw (innerSingles D) cutWeight
    (fun _ h => singles_raw D (Finset.mem_filter.1 h).1) weight_nonzero weight_outside
    (inner D) (inner_partial D internal) (fun _ h => (Finset.mem_filter.1 h).2)

theorem outer_admissible (D : Layout) (internal : 6 ≤ D.extra) :
    Admissible (outerSingles D) cutWeight (outer D) :=
  admissible_from_partial raw (outerSingles D) cutWeight
    (fun _ h => singles_raw D (Finset.mem_filter.1 h).1) weight_nonzero weight_outside
    (outer D) (outer_partial D internal) (fun _ h => (Finset.mem_filter.1 h).2)

/-- Both parts attain the resource bound. The inner part has one or two singleton inputs. -/
theorem internal_tight (D : Layout) (internal : 6 ≤ D.extra) :
    (inner D).leaves = 3 * (innerSingles D).card ∧
    (outer D).mass cutWeight = 3 * (outerSingles D).card ∧
    ((innerSingles D).card = 1 ∨ (innerSingles D).card = 2) := by
  have innerCost (i : Fin 7) (mem : i ∈ innerSingles D) : cutWeight i = 1 :=
    weight_raw i (singles_raw D (Finset.mem_filter.1 mem).1)
  have outerCost (i : Fin 7) (mem : i ∈ outerSingles D) : cutWeight i = 1 :=
    weight_raw i (singles_raw D (Finset.mem_filter.1 mem).1)
  have innerCount := singles_eq_card (inner D) (innerSingles D) (fun _ h => (Finset.mem_filter.1 h).2)
  have outerCount := singles_eq_card (outer D) (outerSingles D) (fun _ h => (Finset.mem_filter.1 h).2)
  have ilower := weighted_budget (innerSingles D) cutWeight (inner D) innerCost
    (inner_admissible D internal) (inner_no_anchor D internal)
  have olower := weighted_budget (outerSingles D) cutWeight (outer D) outerCost
    (outer_admissible D internal) (outer_no_anchor D internal)
  rw [innerCount, mass_cut, inner_no_cut] at ilower
  rw [outerCount, mass_cut, outer_cut_twice D internal] at olower
  have totalLeaves := leaf_total D internal
  have totalSingles := singles_parts_count D internal
  have maxInner := inner_bound D internal
  have minInner := inner_two D internal
  rw [mass_cut, outer_cut_twice D internal]
  omega

#print axioms internal_tight

end VerifyCircuit97013InternalBudget
