import PEqualNP.MetaComplexity.Helpers.ReadersExport

set_option autoImplicit false

namespace VerifyCircuit97013FormulaLedger

open PEqualNP.MetaComplexity.Helpers.Readers

inductive Formula (n : Nat) where
  | lit (i : Fin n) (negated : Bool)
  | merge (disjunction : Bool) (left right : Formula n)

def Formula.leaves {n : Nat} : Formula n → Nat
  | .lit .. => 1
  | .merge _ l r => l.leaves + r.leaves

def Formula.singletons {n : Nat} (S : Finset (Fin n)) : Formula n → Nat
  | .lit i _ => if i ∈ S then 1 else 0
  | .merge _ l r => l.singletons S + r.singletons S

def Formula.anchor {n : Nat} (S : Finset (Fin n)) : Formula n → Prop
  | .lit i _ => i ∈ S
  | .merge .. => False

def Formula.admissible {n : Nat} (S : Finset (Fin n)) : Formula n → Prop
  | .lit .. => True
  | .merge _ l r => l.admissible S ∧ r.admissible S ∧
      (l.anchor S → r.singletons S = 0 ∧ 2 ≤ r.leaves) ∧
      (r.anchor S → l.singletons S = 0 ∧ 2 ≤ l.leaves)

private theorem anchor_counts {n : Nat} {S : Finset (Fin n)} {f : Formula n} (h : f.anchor S) :
    f.singletons S = 1 ∧ f.leaves = 1 := by
  cases f with
  | lit i negated =>
      change i ∈ S at h
      simp [Formula.singletons, Formula.leaves, h]
  | merge op l r => exact (show False from h).elim

/-- Each single-occurrence leaf consumes itself and two leaves in its sibling subtree. -/
theorem leaf_budget {n : Nat} (S : Finset (Fin n)) (f : Formula n)
    (shape : f.admissible S) (notAnchor : ¬ f.anchor S) : 3 * f.singletons S ≤ f.leaves := by
  induction f with
  | lit i negated =>
      change i ∉ S at notAnchor
      simp [Formula.singletons, Formula.leaves, notAnchor]
  | merge op l r ihl ihr =>
      obtain ⟨sl, sr, left, right⟩ := shape
      change 3 * (l.singletons S + r.singletons S) ≤ l.leaves + r.leaves
      by_cases hl : l.anchor S
      · obtain ⟨single, leaf⟩ := anchor_counts hl
        obtain ⟨none, pair⟩ := left hl
        omega
      by_cases hr : r.anchor S
      · obtain ⟨single, leaf⟩ := anchor_counts hr
        obtain ⟨none, pair⟩ := right hr
        omega
      · have low := ihl sl hl
        have high := ihr sr hr
        omega

private def combine (op a b : Bool) : Bool := if op then a || b else a && b

def Formula.eval {n : Nat} (x : Fin n → Bool) : Formula n → Bool
  | .lit i neg => xor (x i) neg
  | .merge op l r => combine op (l.eval x) (r.eval x)

def Formula.occurs {n : Nat} (q : Fin n) : Formula n → Nat
  | .lit i _ => if i = q then 1 else 0
  | .merge _ l r => l.occurs q + r.occurs q

theorem agree_if_absent {n : Nat} (f : Formula n) (q : Fin n) (x y : Fin n → Bool)
    (same : ∀ i, i ≠ q → x i = y i) (absent : f.occurs q = 0) : f.eval x = f.eval y := by
  induction f with
  | lit i neg =>
      have h : i ≠ q := by intro e; simp [Formula.occurs, e] at absent
      simp [Formula.eval, same i h]
  | merge op l r ihl ihr =>
      change l.occurs q + r.occurs q = 0 at absent
      rw [Formula.eval, Formula.eval, ihl (by omega), ihr (by omega)]

theorem no_singletons {n : Nat} (S : Finset (Fin n)) (f : Formula n)
    (absent : ∀ q ∈ S, f.occurs q = 0) : f.singletons S = 0 := by
  induction f with
  | lit i neg =>
      have h : i ∉ S := fun mem => by have bad := absent i mem; simp [Formula.occurs] at bad
      simp [Formula.singletons, h]
  | merge op l r ihl ihr =>
      have hl : ∀ q ∈ S, l.occurs q = 0 := fun q h => by
        have both := absent q h
        change l.occurs q + r.occurs q = 0 at both
        omega
      have hr : ∀ q ∈ S, r.occurs q = 0 := fun q h => by
        have both := absent q h
        change l.occurs q + r.occurs q = 0 at both
        omega
      simp [Formula.singletons, ihl hl, ihr hr]

theorem leaves_positive {n : Nat} (f : Formula n) : 1 ≤ f.leaves := by
  induction f with
  | lit i neg => exact le_rfl
  | merge _ l r ihl ihr => change 1 ≤ l.leaves + r.leaves; omega

inductive Context (n : Nat) where
  | hole
  | left (op : Bool) (outer : Context n) (right : Formula n)
  | right (op : Bool) (left : Formula n) (outer : Context n)

def Context.plug {n : Nat} : Context n → Formula n → Formula n
  | .hole, f => f
  | .left op K r, f => K.plug (.merge op f r)
  | .right op l K, f => K.plug (.merge op l f)

def Context.outside {n : Nat} (q : Fin n) : Context n → Nat
  | .hole => 0
  | .left _ K r => K.outside q + r.occurs q
  | .right _ l K => K.outside q + l.occurs q

theorem Context.occurs_plug {n : Nat} (K : Context n) (f : Formula n) (q : Fin n) :
    (K.plug f).occurs q = K.outside q + f.occurs q := by
  induction K generalizing f with
  | hole => simp [Context.plug, Context.outside]
  | left op K r ih => simp only [Context.plug, Context.outside, ih, Formula.occurs]; omega
  | right op l K ih => simp only [Context.plug, Context.outside, ih, Formula.occurs]; omega

theorem Context.eval_plug_eq {n : Nat} (K : Context n) (x : Fin n → Bool)
    (f g : Formula n) (same : f.eval x = g.eval x) : (K.plug f).eval x = (K.plug g).eval x := by
  induction K generalizing f g with
  | hole => exact same
  | left op K r ih =>
      apply ih
      simp only [Formula.eval, same]
  | right op l K ih =>
      apply ih
      simp only [Formula.eval, same]

theorem Context.eval_plug_agree {n : Nat} (K : Context n) (f : Formula n) (q : Fin n)
    (x y : Fin n → Bool) (agree : ∀ i, i ≠ q → x i = y i) (absent : K.outside q = 0)
    (same : f.eval x = f.eval y) : (K.plug f).eval x = (K.plug f).eval y := by
  induction K generalizing f with
  | hole => exact same
  | left op K r ih =>
      change K.outside q + r.occurs q = 0 at absent
      apply ih _ (by omega)
      simp only [Formula.eval, same, agree_if_absent r q x y agree (by omega)]
  | right op l K ih =>
      change K.outside q + l.occurs q = 0 at absent
      apply ih _ (by omega)
      simp only [Formula.eval, same, agree_if_absent l q x y agree (by omega)]

def Stable {n : Nat} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ p q : Fin n, q ≠ p → ∀ b, Dep (fun x => f (Function.update x p b)) q

private theorem pin_conflict {n : Nat} (K : Context n) (f : Formula n) (p q : Fin n) (b : Bool)
    (different : q ≠ p) (stable : Stable (fun x => (K.plug f).eval x)) (absent : K.outside q = 0)
    (pin : ∀ x y : Fin n → Bool, x p = b → y p = b → f.eval x = f.eval y) : False := by
  obtain ⟨x, hx⟩ := stable p q different b
  apply hx
  refine K.eval_plug_agree f q _ _ ?_ absent ?_
  · intro i ne
    by_cases ip : i = p
    · simp [ip]
    · simp [Function.update_of_ne ip, Function.update_of_ne ne]
  · apply pin <;> simp only [Function.update_self]

theorem pin_left {n : Nat} (op neg : Bool) (i : Fin n) (r : Formula n) (x : Fin n → Bool)
    (key : x i = xor op neg) : (Formula.merge op (.lit i neg) r).eval x = op := by
  simp only [Formula.eval, key]
  cases op <;> cases neg <;> cases r.eval x <;> rfl

theorem pin_right {n : Nat} (op neg : Bool) (i : Fin n) (l : Formula n) (x : Fin n → Bool)
    (key : x i = xor op neg) : (Formula.merge op l (.lit i neg)).eval x = op := by
  simp only [Formula.eval, key]
  cases op <;> cases neg <;> cases l.eval x <;> rfl

private theorem left_anchor_budget {n : Nat} (S : Finset (Fin n)) (K : Context n)
    (op neg : Bool) (p : Fin n) (r : Formula n) (anchor : p ∈ S)
    (stable : Stable (fun x => (K.plug (.merge op (.lit p neg) r)).eval x))
    (once : ∀ i ∈ S, (K.plug (.merge op (.lit p neg) r)).occurs i = 1) :
    r.singletons S = 0 ∧ 2 ≤ r.leaves := by
  have pcount := once p anchor
  simp only [Context.occurs_plug, Formula.occurs, eq_self, ite_true] at pcount
  have others : ∀ q ∈ S, r.occurs q = 0 := by
    intro q member
    by_cases same : q = p
    · subst q
      omega
    by_contra found
    have qcount := once q member
    simp only [Context.occurs_plug, Formula.occurs, ite_eq_right (Ne.symm same)] at qcount
    have absent : K.outside q = 0 := by omega
    exact pin_conflict K (.merge op (.lit p neg) r) p q (xor op neg) same stable absent
      (fun x y hx hy => (pin_left op neg p r x hx).trans (pin_left op neg p r y hy).symm)
  refine ⟨no_singletons S r others, ?_⟩
  cases r with
  | merge op' l r =>
      change 2 ≤ l.leaves + r.leaves
      have hl := leaves_positive l
      have hr := leaves_positive r
      omega
  | lit q phase =>
      have different : p ≠ q := by
        intro same
        subst q
        have count : (Formula.lit p phase).occurs p = 1 := by simp [Formula.occurs]
        omega
      have absent : K.outside p = 0 := by omega
      exact (pin_conflict K (.merge op (.lit p neg) (.lit q phase)) q p (xor op phase)
        different stable absent (fun x y hx hy =>
          (pin_right op phase q (.lit p neg) x hx).trans (pin_right op phase q (.lit p neg) y hy).symm)).elim

private theorem right_anchor_budget {n : Nat} (S : Finset (Fin n)) (K : Context n)
    (op neg : Bool) (p : Fin n) (l : Formula n) (anchor : p ∈ S)
    (stable : Stable (fun x => (K.plug (.merge op l (.lit p neg))).eval x))
    (once : ∀ i ∈ S, (K.plug (.merge op l (.lit p neg))).occurs i = 1) :
    l.singletons S = 0 ∧ 2 ≤ l.leaves := by
  apply left_anchor_budget S K op neg p l anchor
  · have eval_eq : (fun x => (K.plug (.merge op (.lit p neg) l)).eval x) =
        (fun x => (K.plug (.merge op l (.lit p neg))).eval x) := by
      funext x
      apply K.eval_plug_eq
      simp only [Formula.eval]
      cases op
      · exact Bool.and_comm _ _
      · exact Bool.or_comm _ _
    exact eval_eq.symm ▸ stable
  · intro q member
    have count := once q member
    simp only [Context.occurs_plug, Formula.occurs] at count ⊢
    omega

private theorem shape_in_context {n : Nat} (S : Finset (Fin n)) (K : Context n) (f : Formula n)
    (stable : Stable (fun x => (K.plug f).eval x))
    (once : ∀ i ∈ S, (K.plug f).occurs i = 1) : f.admissible S := by
  induction f generalizing K with
  | lit i neg => trivial
  | merge op l r ihl ihr =>
      refine ⟨ihl (.left op K r) stable once, ihr (.right op l K) stable once, ?_, ?_⟩
      · cases l with
        | lit p neg => exact fun anchor => left_anchor_budget S K op neg p r anchor stable once
        | merge op' a b => intro impossible; exact (show False from impossible).elim
      · cases r with
        | lit p neg => exact fun anchor => right_anchor_budget S K op neg p l anchor stable once
        | merge op' a b => intro impossible; exact (show False from impossible).elim

/-- Lossless restrictions force the singleton leaves to have sufficient siblings. -/
theorem admissible_of_lossless {n : Nat} (S : Finset (Fin n)) (f : Formula n)
    (stable : Stable (fun x => f.eval x)) (once : ∀ i ∈ S, f.occurs i = 1) : f.admissible S :=
  shape_in_context S .hole f stable once

theorem lossless_formula_budget {n : Nat} (S : Finset (Fin n)) (f : Formula n)
    (stable : Stable (fun x => f.eval x)) (once : ∀ i ∈ S, f.occurs i = 1)
    (notAnchor : ¬ f.anchor S) : 3 * f.singletons S ≤ f.leaves :=
  leaf_budget S f (shape_in_context S .hole f stable once) notAnchor

#print axioms leaf_budget
#print axioms lossless_formula_budget

end VerifyCircuit97013FormulaLedger
