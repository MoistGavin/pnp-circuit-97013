import VerifyCircuit97013InternalBudget

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace VerifyCircuit97013WeightedTight

open VerifyCircuit97013FormulaLedger VerifyCircuit97013Unroll
open VerifyCircuit97013PartialFormula VerifyCircuit97013InternalBudget
open VerifyCircuit97013InternalLossless VerifyCircuit97013InternalParts VerifyCircuit97013PositiveLayout

abbrev cut : Fin 7 := Fin.last 6

def bitop (op a b : Bool) : Bool := if op then a || b else a && b

@[simp] theorem eval_merge (x : Fin 7 → Bool) (op : Bool) (l r : Formula 7) :
    (.merge op l r : Formula 7).eval x = bitop op (l.eval x) (r.eval x) := rfl

@[simp] theorem eval_lit (x : Fin 7 → Bool) (i : Fin 7) :
    (.lit i false : Formula 7).eval x = x i := by simp [Formula.eval]

theorem bitop_comm (op a b : Bool) : bitop op a b = bitop op b a := by
  cases op <;> cases a <;> cases b <;> rfl

@[simp] theorem bitop_absorb_left (op a : Bool) : bitop op op a = op := by cases op <;> rfl
@[simp] theorem bitop_absorb_right (op a : Bool) : bitop op a op = op := by cases op <;> cases a <;> rfl

def Block (S : Finset (Fin 7)) (f : Formula 7) : Prop :=
  ∃ (op : Bool) (a : Fin 7) (phase : Bool) (r : Formula 7),
    a ∈ S ∧ r.singletons S = 0 ∧ r.mass cutWeight = 2 ∧
      (f = .merge op (.lit a phase) r ∨ f = .merge op r (.lit a phase))

inductive Tight (S : Finset (Fin 7)) : Formula 7 → Prop
  | atom (f : Formula 7) (block : Block S f) : Tight S f
  | join (op : Bool) (u v : Formula 7) (left : Tight S u) (right : Tight S v) :
      Tight S (.merge op u v)

theorem tight_classification (S : Finset (Fin 7)) (f : Formula 7)
    (anchorCost : ∀ i ∈ S, cutWeight i = 1) (admissible : Admissible S cutWeight f)
    (tight : f.mass cutWeight = 3 * f.singletons S) : Tight S f := by
  induction f with
  | lit i phase =>
      by_cases member : i ∈ S
      · simp [Formula.mass,Formula.singletons,member,anchorCost i member] at tight
      · simp [Formula.mass,Formula.singletons,member] at tight
        have w := weight_nonzero i
        omega
  | merge op l r il ir =>
      obtain ⟨adL,adR,left,right⟩ := admissible
      change l.mass cutWeight + r.mass cutWeight = 3 * (l.singletons S + r.singletons S) at tight
      by_cases hL : l.anchor S
      · obtain ⟨none, bound⟩ := left hL
        cases l with
        | lit a phase =>
            change a ∈ S at hL
            obtain ⟨one,cost⟩ := anchor_amount S cutWeight (.lit a phase) anchorCost hL
            exact .atom _ ⟨op,a,phase,r,hL,none,by omega,Or.inl rfl⟩
        | merge op' a b => exact (show False from hL).elim
      by_cases hR : r.anchor S
      · obtain ⟨none,bound⟩ := right hR
        cases r with
        | lit a phase =>
            change a ∈ S at hR
            obtain ⟨one,cost⟩ := anchor_amount S cutWeight (.lit a phase) anchorCost hR
            exact .atom _ ⟨op,a,phase,l,hR,none,by omega,Or.inr rfl⟩
        | merge op' a b => exact (show False from hR).elim
      · have boundL := weighted_budget S cutWeight l anchorCost adL hL
        have boundR := weighted_budget S cutWeight r anchorCost adR hR
        exact .join op l r (il adL (by omega)) (ir adR (by omega))

private theorem block_one {S : Finset (Fin 7)} {f : Formula 7} (block : Block S f) :
    f.singletons S = 1 := by
  obtain ⟨op,a,phase,r,ha,none,_,eq⟩ := block
  rcases eq with rfl | rfl <;> simp [Formula.singletons,ha,none]

private theorem tight_positive {S : Finset (Fin 7)} {f : Formula 7} (tight : Tight S f) :
    0 < f.singletons S := by
  induction tight with
  | atom f atom => rw [block_one atom]; decide
  | join op l r hl hr il ir => change 0 < l.singletons S + r.singletons S; omega

theorem tight_one {S : Finset (Fin 7)} {f : Formula 7} (tight : Tight S f)
    (one : f.singletons S = 1) : Block S f := by
  cases tight with
  | atom _ atom => exact atom
  | join op l r hl hr =>
      have sL := tight_positive hl
      have sR := tight_positive hr
      change l.singletons S + r.singletons S = 1 at one
      omega

theorem tight_two {S : Finset (Fin 7)} {f : Formula 7} (tight : Tight S f)
    (two : f.singletons S = 2) : ∃ op a b, Block S a ∧ Block S b ∧ f = .merge op a b := by
  cases tight with
  | atom _ atom => have h := block_one atom; omega
  | join op l r hl hr =>
      have sL := tight_positive hl
      have sR := tight_positive hr
      change l.singletons S + r.singletons S = 2 at two
      exact ⟨op,l,r,tight_one hl (by omega),tight_one hr (by omega),rfl⟩

theorem tight_three {S : Finset (Fin 7)} {f : Formula 7} (tight : Tight S f)
    (three : f.singletons S = 3) : ∃ op inner a b c,
      Block S a ∧ Block S b ∧ Block S c ∧
        (f = .merge op (.merge inner a b) c ∨ f = .merge op c (.merge inner a b)) := by
  cases tight with
  | atom _ atom => have h := block_one atom; omega
  | join op l r hl hr =>
      have sL := tight_positive hl
      have sR := tight_positive hr
      change l.singletons S + r.singletons S = 3 at three
      by_cases leftOne : l.singletons S = 1
      · obtain ⟨inner,a,b,ha,hb,eq⟩ := tight_two hr (by omega)
        exact ⟨op,inner,a,b,l,ha,hb,tight_one hl leftOne,Or.inr (by rw [eq])⟩
      · obtain ⟨inner,a,b,ha,hb,eq⟩ := tight_two hl (by omega)
        exact ⟨op,inner,a,b,r,ha,hb,tight_one hr (by omega),Or.inl (by rw [eq])⟩

theorem inner_tight_shape (D : Layout) (internal : 6 ≤ D.extra) :
    Tight (innerSingles D) (inner D) ∧ (inner D).singletons (innerSingles D) = (innerSingles D).card := by
  have eq := singles_eq_card (inner D) (innerSingles D) (fun _ h => (Finset.mem_filter.1 h).2)
  refine ⟨tight_classification _ _ (fun _ h => weight_raw _ (singles_raw D (Finset.mem_filter.1 h).1))
    (inner_admissible D internal) ?_,eq⟩
  rw [eq,mass_cut,inner_no_cut,Nat.add_zero]
  exact (internal_tight D internal).1

theorem outer_tight_shape (D : Layout) (internal : 6 ≤ D.extra) :
    Tight (outerSingles D) (outer D) ∧ (outer D).singletons (outerSingles D) = (outerSingles D).card := by
  have eq := singles_eq_card (outer D) (outerSingles D) (fun _ h => (Finset.mem_filter.1 h).2)
  refine ⟨tight_classification _ _ (fun _ h => weight_raw _ (singles_raw D (Finset.mem_filter.1 h).1))
    (outer_admissible D internal) ?_,eq⟩
  rw [eq]
  exact (internal_tight D internal).2.1

/-- In a positive block the two units of sibling mass are a cut leaf or two raw leaves. -/
theorem block_split {S : Finset (Fin 7)} {f : Formula 7} (block : Block S f) (positive : f.Positive) :
    ∃ op a r, a ∈ S ∧ r.singletons S = 0 ∧
      (r = .lit cut false ∨ ∃ pair p q, p ∈ raw ∧ q ∈ raw ∧ r = .merge pair (.lit p false) (.lit q false)) ∧
      (f = .merge op (.lit a false) r ∨ f = .merge op r (.lit a false)) := by
  obtain ⟨op,a,phase,r,ha,noSingles,two,shape⟩ := block
  have pos : phase = false ∧ r.Positive := by
    rcases shape with h | h
    · rw [h] at positive
      exact positive
    · rw [h] at positive
      exact ⟨positive.2,positive.1⟩
  obtain ⟨rfl,rp⟩ := pos
  refine ⟨op,a,r,ha,noSingles,?_,shape⟩
  cases r with
  | lit i phase =>
      change phase = false at rp
      subst phase
      have same : i = cut := by
        change cutWeight i = 2 at two
        by_contra h
        rw [cutWeight, ite_eq_right h] at two
        omega
      exact Or.inl (by rw [same])
  | merge pair l r =>
      change l.mass cutWeight + r.mass cutWeight = 2 at two
      change l.Positive ∧ r.Positive at rp
      have lp := mass_positive cutWeight weight_nonzero l
      have rp' := mass_positive cutWeight weight_nonzero r
      have one_leaf (v : Formula 7) (pos : v.Positive) (one : v.mass cutWeight = 1) :
          ∃ i ∈ raw, v = .lit i false := by
        cases v with
        | lit i phase =>
            change phase = false at pos
            subst phase
            have diff : i ≠ cut := by
              intro h
              change cutWeight i = 1 at one
              rw [cutWeight, ite_eq_left h] at one
              omega
            exact ⟨i,Finset.mem_erase.2 ⟨diff,Finset.mem_univ _⟩,rfl⟩
        | merge op l r =>
            change l.mass cutWeight + r.mass cutWeight = 1 at one
            have x := mass_positive cutWeight weight_nonzero l
            have y := mass_positive cutWeight weight_nonzero r
            omega
      obtain ⟨p,hp,rfl⟩ := one_leaf l rp.1 (by omega)
      obtain ⟨q,hq,rfl⟩ := one_leaf r rp.2 (by omega)
      exact Or.inr ⟨pair,p,q,hp,hq,rfl⟩

structure Piece (S : Finset (Fin 7)) (f : Formula 7) where
  op : Bool
  anchor : Fin 7
  other : Formula 7
  selected : anchor ∈ S
  noSingles : other.singletons S = 0
  split : other = .lit cut false ∨
    ∃ pair p q, p ∈ raw ∧ q ∈ raw ∧ other = .merge pair (.lit p false) (.lit q false)
  shape : f = .merge op (.lit anchor false) other ∨ f = .merge op other (.lit anchor false)

theorem piece {S : Finset (Fin 7)} {f : Formula 7} (block : Block S f) (positive : f.Positive) :
    Nonempty (Piece S f) := by
  obtain ⟨op,a,r,selected,noSingles,split,shape⟩ := block_split block positive
  exact ⟨⟨op,a,r,selected,noSingles,split,shape⟩⟩

theorem Piece.eval {S : Finset (Fin 7)} {f : Formula 7} (B : Piece S f) (x : Fin 7 → Bool) :
    f.eval x = bitop B.op (x B.anchor) (B.other.eval x) := by
  rcases B.shape with eq | eq
  · simpa only [eval_merge,eval_lit] using congrArg (Formula.eval x) eq
  · rw [bitop_comm]
    simpa only [eval_merge,eval_lit] using congrArg (Formula.eval x) eq

theorem Piece.occurs {S : Finset (Fin 7)} {f : Formula 7} (B : Piece S f) (i : Fin 7) :
    f.occurs i = (if B.anchor = i then 1 else 0) + B.other.occurs i := by
  rcases B.shape with eq | eq
  · exact congrArg (Formula.occurs i) eq
  · rw [Nat.add_comm]
    exact congrArg (Formula.occurs i) eq

theorem Piece.leaves {S : Finset (Fin 7)} {f : Formula 7} (B : Piece S f) :
    f.leaves = 1 + B.other.leaves := by
  rcases B.shape with eq | eq
  · exact congrArg Formula.leaves eq
  · rw [Nat.add_comm]
    exact congrArg Formula.leaves eq

theorem Piece.anchor_count {S : Finset (Fin 7)} {f : Formula 7} (B : Piece S f) :
    1 ≤ f.occurs B.anchor := by rw [B.occurs, ite_eq_left rfl]; omega

theorem Piece.raw_pair {S : Finset (Fin 7)} {f : Formula 7} (B : Piece S f)
    (noCut : f.occurs cut = 0) :
    ∃ pair p q, p ∈ raw ∧ q ∈ raw ∧ B.other = .merge pair (.lit p false) (.lit q false) := by
  rcases B.split with cutEq | pair
  · rw [B.occurs,cutEq,Formula.occurs,ite_eq_left rfl] at noCut
    omega
  · exact pair

#print axioms inner_tight_shape
#print axioms outer_tight_shape
#print axioms block_split

end VerifyCircuit97013WeightedTight
