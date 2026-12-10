import VerifyCircuit97013InternalParts
import VerifyCircuit97013PartialFormula

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace VerifyCircuit97013InternalLossless

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.MetaComplexity.Helpers.Readers
open VerifyCircuit97013Endpoint VerifyCircuit97013ReadLedger VerifyCircuit97013FormulaLedger
open VerifyCircuit97013Unroll VerifyCircuit97013MarkedUnroll VerifyCircuit97013PositiveLayout
open VerifyCircuit97013InternalParts VerifyCircuit97013PartialFormula
open scoped BigOperators

def raw : Finset (Fin 7) := Finset.univ.erase (Fin.last 6)

theorem raw_index (i : Fin 7) : i ∈ raw ↔ i.val < 6 := by
  simp only [raw, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · intro neq
    by_contra h
    exact neq (Fin.ext (by have bound := i.isLt; change i.val = 6; omega))
  · intro small eq
    rw [eq] at small
    exact (show ¬ (Fin.last 6).val < 6 by decide) small

theorem raw_cast (i : Fin 6) : Fin.castSucc i ∈ raw := (raw_index _).2 i.isLt

theorem raw_as_cast (i : Fin 7) (h : i ∈ raw) : ∃ j : Fin 6, i = Fin.castSucc j :=
  ⟨⟨i.val,(raw_index i).1 h⟩, Fin.ext rfl⟩

private theorem not_last (i : Fin 6) : Fin.castSucc i ≠ Fin.last 6 := by
  intro h
  have e := congrArg Fin.val h
  have hi := i.isLt
  change i.val = 6 at e
  omega

theorem occurrences_raw (D : Layout) (internal : 6 ≤ D.extra) (i : Fin 6) :
    (inner D).occurs (Fin.castSucc i) + (outer D).occurs (Fin.castSucc i) =
      1 + (if D.first = i then 1 else 0) + (if D.second = i then 1 else 0) := by
  have eq := parts_mass D internal (fun j => if j = Fin.castSucc i then 1 else 0)
  have sum : (∑ j : Fin 6, if j = i then (1 : Nat) else 0) = 1 := by simp
  simpa only [Formula.mass_indicator, sum, Fin.castSucc_inj, Ne.symm (not_last i),
    ite_false, Nat.mul_zero, Nat.add_zero] using eq

theorem inner_no_cut (D : Layout) : (inner D).occurs (Fin.last 6) = 0 := by
  rw [← Formula.mass_indicator, inner, Formula.reindex_mass]
  have zeroWeight : (fun j : Fin 7 => if j = Fin.last 6 then (1 : Nat) else 0) ∘ Fin.castSucc =
      (fun _ : Fin 6 => 0) := by
    funext i
    change (if Fin.castSucc i = Fin.last 6 then (1 : Nat) else 0) = 0
    simp only [not_last i, ite_false]
  rw [zeroWeight, Formula.mass_zero]

theorem outer_cut_twice (D : Layout) (internal : 6 ≤ D.extra) : (outer D).occurs (Fin.last 6) = 2 := by
  have eq := parts_mass D internal (fun j => if j = Fin.last 6 then 1 else 0)
  simpa only [Formula.mass_indicator, inner_no_cut D, not_last, ite_false, eq_self, ite_true,
    Finset.sum_const_zero, Nat.zero_add, Nat.mul_one] using eq

theorem leaf_total (D : Layout) (internal : 6 ≤ D.extra) : (inner D).leaves + (outer D).leaves = 10 := by
  simpa [Formula.mass_one] using parts_mass D internal (fun _ => 1)

def singles (D : Layout) : Finset (Fin 7) := (raw.erase (Fin.castSucc D.first)).erase (Fin.castSucc D.second)

def innerSingles (D : Layout) : Finset (Fin 7) := (singles D).filter (fun i => (inner D).occurs i = 1)

def outerSingles (D : Layout) : Finset (Fin 7) := (singles D).filter (fun i => (outer D).occurs i = 1)

theorem singles_raw (D : Layout) : singles D ⊆ raw := fun _ h => (Finset.mem_erase.1 (Finset.mem_erase.1 h).2).2

theorem needs_single (D : Layout) (internal : 6 ≤ D.extra) (i : Fin 7) (h : i ∈ singles D) :
    (inner D).occurs i + (outer D).occurs i = 1 := by
  obtain ⟨j,rfl⟩ := raw_as_cast i (singles_raw D h)
  have p : D.first ≠ j := fun eq => (Finset.mem_erase.1 (Finset.mem_erase.1 h).2).1 (congrArg Fin.castSucc eq.symm)
  have q : D.second ≠ j := fun eq => (Finset.mem_erase.1 h).1 (congrArg Fin.castSucc eq.symm)
  simpa [p,q] using occurrences_raw D internal j

theorem singles_count (D : Layout) : (singles D).card = 4 := by
  have first := raw_cast D.first
  have second : Fin.castSucc D.second ∈ raw.erase (Fin.castSucc D.first) := by
    refine Finset.mem_erase.2 ⟨?_, raw_cast D.second⟩
    intro eq
    have values := congrArg (fun x : Fin 7 => x.val) eq
    exact D.distinct.symm (Fin.ext values)
  have total : raw.card = 6 := by simp [raw]
  rw [singles, Finset.card_erase_of_mem second, Finset.card_erase_of_mem first, total]

theorem singles_parts_count (D : Layout) (internal : 6 ≤ D.extra) :
    (innerSingles D).card + (outerSingles D).card = 4 := by
  have union : innerSingles D ∪ outerSingles D = singles D := by
    ext i
    simp only [Finset.mem_union, innerSingles, outerSingles, Finset.mem_filter]
    constructor
    · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
    · intro h
      have split := needs_single D internal i h
      by_cases a : (inner D).occurs i = 1
      · exact Or.inl ⟨h,a⟩
      · exact Or.inr ⟨h,by omega⟩
  have disjoint : Disjoint (innerSingles D) (outerSingles D) := by
    apply Finset.disjoint_left.2
    intro i hi ho
    obtain ⟨member,ci⟩ := Finset.mem_filter.1 hi
    obtain ⟨_,co⟩ := Finset.mem_filter.1 ho
    have split := needs_single D internal i member
    omega
  rw [← Finset.card_union_of_disjoint disjoint, union, singles_count]

private theorem raw_agreement (x : Fin 6 → Bool) (p q : Fin 6) (b : Bool) :
    ∀ i, i ≠ q → (Function.update (Function.update x q (!x q)) p b) i = (Function.update x p b) i := by
  intro i neq
  by_cases ip : i = p
  · simp [ip]
  · simp [Function.update_of_ne ip, Function.update_of_ne neq]

private theorem extend_agreement {x y : Fin 6 → Bool} {c d : Bool} (q : Fin 6) (same : c = d)
    (agree : ∀ i, i ≠ q → x i = y i) :
    ∀ j, j ≠ Fin.castSucc q → extend x c j = extend y d j := by
  intro j neq
  by_cases h : j.val < 6
  · obtain ⟨i,rfl⟩ := raw_as_cast j ((raw_index j).2 h)
    rw [extend_input, extend_input]
    exact agree i (fun eq => neq (congrArg Fin.castSucc eq))
  · simp [extend,h,same]

theorem outer_partial (D : Layout) (internal : 6 ≤ D.extra) :
    PartialStable raw (outerSingles D) (outer D) := by
  intro p hp q hq different b
  obtain ⟨p,rfl⟩ := raw_as_cast p hp
  obtain ⟨q,rfl⟩ := raw_as_cast q (singles_raw D (Finset.mem_filter.1 hq).1)
  have neq : q ≠ p := fun e => different (congrArg Fin.castSucc e)
  obtain ⟨x,hx⟩ := positive_keeps p q neq (positive_dep q) b
  let a := Function.update (Function.update x q (!x q)) p b
  let c := Function.update x p b
  let z := fun t : Fin 6 → Bool => (inner D).eval (extend t false)
  have all := needs_single D internal (Fin.castSucc q) (Finset.mem_filter.1 hq).1
  have exterior := (Finset.mem_filter.1 hq).2
  have innerAbsent : (inner D).occurs (Fin.castSucc q) = 0 := by omega
  have eq : z a = z c := agree_if_absent (inner D) (Fin.castSucc q) _ _
    (extend_agreement q rfl (raw_agreement x p q b)) innerAbsent
  refine ⟨extend a (z a), extend c (z c), extend_agreement q eq (raw_agreement x p q b),?_,?_,?_⟩
  · simp [a]
  · simp [c]
  · rw [show (outer D).eval (extend a (z a)) = positiveCofactor a from evaluate_parts D internal a,
        show (outer D).eval (extend c (z c)) = positiveCofactor c from evaluate_parts D internal c]
    exact hx

/-- An inner pin fixing the cut still leaves every different outer singleton essential. -/
theorem outer_pinned (D : Layout) (internal : 6 ≤ D.extra) (p q : Fin 7)
    (hp : p ∈ raw) (hq : q ∈ outerSingles D) (different : q ≠ p) (b : Bool)
    (force : ∀ x : Fin 7 → Bool, x p = b → (inner D).eval x = b) :
    ∃ x y : Fin 7 → Bool, (∀ i, i ≠ q → x i = y i) ∧
      x (Fin.last 6) = b ∧ y (Fin.last 6) = b ∧ (outer D).eval x ≠ (outer D).eval y := by
  obtain ⟨p,rfl⟩ := raw_as_cast p hp
  obtain ⟨q,rfl⟩ := raw_as_cast q (singles_raw D (Finset.mem_filter.1 hq).1)
  have neq : q ≠ p := fun e => different (congrArg Fin.castSucc e)
  obtain ⟨x,hx⟩ := positive_keeps p q neq (positive_dep q) b
  let a := Function.update (Function.update x q (!x q)) p b
  let c := Function.update x p b
  have ha : (inner D).eval (extend a false) = b := force _ (by simp [a])
  have hc : (inner D).eval (extend c false) = b := force _ (by simp [c])
  refine ⟨extend a b, extend c b, extend_agreement q rfl (raw_agreement x p q b),
    extend_last a b,extend_last c b,?_⟩
  have ae := evaluate_parts D internal a
  have ce := evaluate_parts D internal c
  rw [ha] at ae
  rw [hc] at ce
  rwa [ae,ce]

theorem inner_pinned (D : Layout) (internal : 6 ≤ D.extra) (p q : Fin 7)
    (hp : p ∈ raw) (hq : q ∈ raw) (absent : (outer D).occurs q = 0)
    (different : q ≠ p) (b : Bool) :
    ∃ x y : Fin 7 → Bool, (∀ i, i ≠ q → x i = y i) ∧
      x p = b ∧ y p = b ∧ (inner D).eval x ≠ (inner D).eval y := by
  obtain ⟨p,rfl⟩ := raw_as_cast p hp
  obtain ⟨q,rfl⟩ := raw_as_cast q hq
  have neq : q ≠ p := fun e => different (congrArg Fin.castSucc e)
  obtain ⟨x,hx⟩ := positive_keeps p q neq (positive_dep q) b
  let a := Function.update (Function.update x q (!x q)) p b
  let c := Function.update x p b
  let z := fun t : Fin 6 → Bool => (inner D).eval (extend t false)
  refine ⟨extend a false, extend c false, extend_agreement q rfl (raw_agreement x p q b),?_,?_,?_⟩
  · simp [a]
  · simp [c]
  · intro innerEq
    apply hx
    change positiveCofactor a = positiveCofactor c
    rw [← evaluate_parts D internal a, ← evaluate_parts D internal c]
    exact agree_if_absent (outer D) (Fin.castSucc q) _ _
      (extend_agreement q (show z a = z c from innerEq) (raw_agreement x p q b)) absent

theorem inner_partial (D : Layout) (internal : 6 ≤ D.extra) :
    PartialStable raw (innerSingles D) (inner D) := by
  intro p hp q hq different b
  obtain ⟨base,interior⟩ := Finset.mem_filter.1 hq
  have count := needs_single D internal q base
  exact inner_pinned D internal p q hp (singles_raw D base) (by omega) different b

#print axioms outer_partial
#print axioms outer_pinned
#print axioms inner_partial

end VerifyCircuit97013InternalLossless
