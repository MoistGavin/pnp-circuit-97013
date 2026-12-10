import VerifyCircuit97013FormulaLedger

set_option autoImplicit false

namespace VerifyCircuit97013TightFormula

open VerifyCircuit97013FormulaLedger

private theorem one_leaf {n : Nat} (f : Formula n) (one : f.leaves = 1) :
    ∃ i phase, f = .lit i phase := by
  cases f with
  | lit i phase => exact ⟨i, phase, rfl⟩
  | merge op l r =>
      change l.leaves + r.leaves = 1 at one
      have hl := leaves_positive l
      have hr := leaves_positive r
      omega

private theorem two_leaves {n : Nat} (f : Formula n) (two : f.leaves = 2) :
    ∃ op i j pi pj, f = .merge op (.lit i pi) (.lit j pj) := by
  cases f with
  | lit i phase => simp [Formula.leaves] at two
  | merge op l r =>
      change l.leaves + r.leaves = 2 at two
      have hl := leaves_positive l
      have hr := leaves_positive r
      obtain ⟨i, pi, ei⟩ := one_leaf l (by omega)
      obtain ⟨j, pj, ej⟩ := one_leaf r (by omega)
      exact ⟨op, i, j, pi, pj, by rw [ei, ej]⟩

def Block {n : Nat} (S : Finset (Fin n)) (f : Formula n) : Prop :=
  ∃ op pairOp a p q na np nq, a ∈ S ∧ p ∉ S ∧ q ∉ S ∧
    (f = .merge op (.lit a na) (.merge pairOp (.lit p np) (.lit q nq)) ∨
     f = .merge op (.merge pairOp (.lit p np) (.lit q nq)) (.lit a na))

inductive Tight {n : Nat} (S : Finset (Fin n)) : Formula n → Prop
  | atom (f : Formula n) (block : Block S f) : Tight S f
  | join (op : Bool) (u v : Formula n) (left : Tight S u) (right : Tight S v) :
      Tight S (.merge op u v)

private theorem not_in_pair {n : Nat} (S : Finset (Fin n)) (op np nq : Bool) (p q : Fin n)
    (none : (Formula.merge op (.lit p np) (.lit q nq)).singletons S = 0) : p ∉ S ∧ q ∉ S := by
  constructor
  · intro inside
    simp [Formula.singletons, inside] at none
  · intro inside
    simp [Formula.singletons, inside] at none

theorem tight_classification {n : Nat} (S : Finset (Fin n)) (f : Formula n)
    (admissible : f.admissible S) (tight : f.leaves = 3 * f.singletons S) : Tight S f := by
  induction f with
  | lit i phase =>
      by_cases member : i ∈ S <;> simp [Formula.leaves, Formula.singletons, member] at tight
  | merge op l r il ir =>
      obtain ⟨adL,adR,left,right⟩ := admissible
      change l.leaves + r.leaves = 3 * (l.singletons S + r.singletons S) at tight
      by_cases hL : l.anchor S
      · obtain ⟨none, pair⟩ := left hL
        cases l with
        | lit a na =>
            change a ∈ S at hL
            have sr : (Formula.lit a na).singletons S = 1 := by simp [Formula.singletons, hL]
            have lr : (Formula.lit a na).leaves = 1 := rfl
            have two : r.leaves = 2 := by omega
            obtain ⟨pairOp,p,q,np,nq,rfl⟩ := two_leaves r two
            obtain ⟨pOutside,qOutside⟩ := not_in_pair S pairOp np nq p q none
            exact .atom _ ⟨op,pairOp,a,p,q,na,np,nq,hL,pOutside,qOutside,Or.inl rfl⟩
        | merge op' a b => exact (show False from hL).elim
      by_cases hR : r.anchor S
      · obtain ⟨none, pair⟩ := right hR
        cases r with
        | lit a na =>
            change a ∈ S at hR
            have sr : (Formula.lit a na).singletons S = 1 := by simp [Formula.singletons, hR]
            have lr : (Formula.lit a na).leaves = 1 := rfl
            have two : l.leaves = 2 := by omega
            obtain ⟨pairOp,p,q,np,nq,rfl⟩ := two_leaves l two
            obtain ⟨pOutside,qOutside⟩ := not_in_pair S pairOp np nq p q none
            exact .atom _ ⟨op,pairOp,a,p,q,na,np,nq,hR,pOutside,qOutside,Or.inr rfl⟩
        | merge op' a b => exact (show False from hR).elim
      · have boundL := leaf_budget S l adL hL
        have boundR := leaf_budget S r adR hR
        exact .join op l r (il adL (by omega)) (ir adR (by omega))

private theorem block_one {n : Nat} {S : Finset (Fin n)} {f : Formula n} (block : Block S f) :
    f.singletons S = 1 := by
  obtain ⟨op,pairOp,a,p,q,na,np,nq,ha,hp,hq,eq⟩ := block
  rcases eq with rfl | rfl <;> simp [Formula.singletons, ha,hp,hq]

private theorem tight_positive {n : Nat} {S : Finset (Fin n)} {f : Formula n} (tight : Tight S f) :
    0 < f.singletons S := by
  induction tight with
  | atom f atom => rw [block_one atom]; decide
  | join op l r hl hr il ir => change 0 < l.singletons S + r.singletons S; omega

private theorem tight_one {n : Nat} {S : Finset (Fin n)} {f : Formula n} (tight : Tight S f)
    (one : f.singletons S = 1) : Block S f := by
  cases tight with
  | atom _ atom => exact atom
  | join op l r hl hr =>
      have sL := tight_positive hl
      have sR := tight_positive hr
      change l.singletons S + r.singletons S = 1 at one
      omega

private theorem tight_two {n : Nat} {S : Finset (Fin n)} {f : Formula n} (tight : Tight S f)
    (two : f.singletons S = 2) : ∃ op a b, Block S a ∧ Block S b ∧ f = .merge op a b := by
  cases tight with
  | atom _ atom => have h := block_one atom; omega
  | join op l r hl hr =>
      have sL := tight_positive hl
      have sR := tight_positive hr
      change l.singletons S + r.singletons S = 2 at two
      exact ⟨op,l,r,tight_one hl (by omega),tight_one hr (by omega),rfl⟩

/-- A tight formula with three singleton leaves consists of three anchored pairs and two joins. -/
theorem tight_three {n : Nat} {S : Finset (Fin n)} {f : Formula n} (tight : Tight S f)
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

#print axioms tight_classification
#print axioms tight_three

end VerifyCircuit97013TightFormula
