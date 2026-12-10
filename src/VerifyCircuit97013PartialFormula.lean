import VerifyCircuit97013Unroll

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace VerifyCircuit97013PartialFormula

open VerifyCircuit97013FormulaLedger

/-- Pins range over `raw`, and losses are tested on the designated singleton inputs. -/
def PartialStable {n : Nat} (raw singles : Finset (Fin n)) (f : Formula n) : Prop :=
  ∀ p ∈ raw, ∀ q ∈ singles, q ≠ p → ∀ b : Bool,
    ∃ x y : Fin n → Bool, (∀ i, i ≠ q → x i = y i) ∧ x p = b ∧ y p = b ∧ f.eval x ≠ f.eval y

def Admissible {n : Nat} (singles : Finset (Fin n)) (a : Fin n → Nat) : Formula n → Prop
  | .lit .. => True
  | .merge _ l r => Admissible singles a l ∧ Admissible singles a r ∧
      (l.anchor singles → r.singletons singles = 0 ∧ 2 ≤ r.mass a) ∧
      (r.anchor singles → l.singletons singles = 0 ∧ 2 ≤ l.mass a)

theorem mass_positive {n : Nat} (a : Fin n → Nat) (positive : ∀ i, 1 ≤ a i) (f : Formula n) :
    1 ≤ f.mass a := by
  induction f with
  | lit i phase => exact positive i
  | merge op l r lh rh => change 1 ≤ l.mass a + r.mass a; omega

private theorem pin_conflict {n : Nat} (raw singles : Finset (Fin n)) (K : Context n) (f : Formula n)
    (p q : Fin n) (b : Bool) (rawPin : p ∈ raw) (tested : q ∈ singles) (different : q ≠ p)
    (stable : PartialStable raw singles (K.plug f)) (absent : K.outside q = 0)
    (pin : ∀ x y : Fin n → Bool, x p = b → y p = b → f.eval x = f.eval y) : False := by
  obtain ⟨x,y,agree,hx,hy,diff⟩ := stable p rawPin q tested different b
  exact diff (K.eval_plug_agree f q x y agree absent (pin x y hx hy))

private theorem left_admissible {n : Nat} (raw singles : Finset (Fin n)) (a : Fin n → Nat)
    (subset : singles ⊆ raw) (positive : ∀ i, 1 ≤ a i) (heavy : ∀ i, i ∉ raw → 2 ≤ a i)
    (K : Context n) (op neg : Bool) (p : Fin n) (r : Formula n) (anchor : p ∈ singles)
    (stable : PartialStable raw singles (K.plug (.merge op (.lit p neg) r)))
    (once : ∀ i ∈ singles, (K.plug (.merge op (.lit p neg) r)).occurs i = 1) :
    r.singletons singles = 0 ∧ 2 ≤ r.mass a := by
  have pcount := once p anchor
  simp only [Context.occurs_plug, Formula.occurs, eq_self, ite_true] at pcount
  have others : ∀ q ∈ singles, r.occurs q = 0 := by
    intro q member
    by_cases same : q = p
    · subst q
      omega
    by_contra found
    have qcount := once q member
    simp only [Context.occurs_plug, Formula.occurs, ite_eq_right (Ne.symm same)] at qcount
    have absent : K.outside q = 0 := by omega
    exact pin_conflict raw singles K (.merge op (.lit p neg) r) p q (xor op neg)
      (subset anchor) member same stable absent
      (fun x y hx hy => (pin_left op neg p r x hx).trans (pin_left op neg p r y hy).symm)
  refine ⟨no_singletons singles r others, ?_⟩
  cases r with
  | merge op' l r =>
      change 2 ≤ l.mass a + r.mass a
      have hl := mass_positive a positive l
      have hr := mass_positive a positive r
      omega
  | lit q nq =>
      by_cases rawQ : q ∈ raw
      · have different : p ≠ q := by
          intro same
          subst q
          have count : (Formula.lit p nq).occurs p = 1 := by simp [Formula.occurs]
          omega
        have absent : K.outside p = 0 := by omega
        exact (pin_conflict raw singles K (.merge op (.lit p neg) (.lit q nq)) q p (xor op nq)
          rawQ anchor different stable absent (fun x y hx hy =>
            (pin_right op nq q (.lit p neg) x hx).trans (pin_right op nq q (.lit p neg) y hy).symm)).elim
      · exact heavy q rawQ

private theorem right_admissible {n : Nat} (raw singles : Finset (Fin n)) (a : Fin n → Nat)
    (subset : singles ⊆ raw) (positive : ∀ i, 1 ≤ a i) (heavy : ∀ i, i ∉ raw → 2 ≤ a i)
    (K : Context n) (op neg : Bool) (p : Fin n) (l : Formula n) (anchor : p ∈ singles)
    (stable : PartialStable raw singles (K.plug (.merge op l (.lit p neg))))
    (once : ∀ i ∈ singles, (K.plug (.merge op l (.lit p neg))).occurs i = 1) :
    l.singletons singles = 0 ∧ 2 ≤ l.mass a := by
  apply left_admissible raw singles a subset positive heavy K op neg p l anchor
  · have e (x : Fin n → Bool) : (K.plug (.merge op (.lit p neg) l)).eval x =
        (K.plug (.merge op l (.lit p neg))).eval x := by
      apply K.eval_plug_eq
      simp only [Formula.eval]
      cases op
      · exact Bool.and_comm _ _
      · exact Bool.or_comm _ _
    intro i hi j hj neq b
    obtain ⟨x,y,agree,hx,hy,diff⟩ := stable i hi j hj neq b
    exact ⟨x,y,agree,hx,hy,by rw [e,e]; exact diff⟩
  · intro q member
    have count := once q member
    simp only [Context.occurs_plug, Formula.occurs] at count ⊢
    omega

private theorem admissible_in_context {n : Nat} (raw singles : Finset (Fin n)) (a : Fin n → Nat)
    (subset : singles ⊆ raw) (positive : ∀ i, 1 ≤ a i) (heavy : ∀ i, i ∉ raw → 2 ≤ a i)
    (K : Context n) (f : Formula n) (stable : PartialStable raw singles (K.plug f))
    (once : ∀ i ∈ singles, (K.plug f).occurs i = 1) : Admissible singles a f := by
  induction f generalizing K with
  | lit i neg => trivial
  | merge op l r il ir =>
      refine ⟨il (.left op K r) stable once, ir (.right op l K) stable once, ?_, ?_⟩
      · cases l with
        | lit p neg => exact fun anchor =>
            left_admissible raw singles a subset positive heavy K op neg p r anchor stable once
        | merge op' u v => intro impossible; exact (show False from impossible).elim
      · cases r with
        | lit p neg => exact fun anchor =>
            right_admissible raw singles a subset positive heavy K op neg p l anchor stable once
        | merge op' u v => intro impossible; exact (show False from impossible).elim

theorem admissible_from_partial {n : Nat} (raw singles : Finset (Fin n)) (a : Fin n → Nat)
    (subset : singles ⊆ raw) (positive : ∀ i, 1 ≤ a i) (heavy : ∀ i, i ∉ raw → 2 ≤ a i)
    (f : Formula n) (stable : PartialStable raw singles f) (once : ∀ i ∈ singles, f.occurs i = 1) :
    Admissible singles a f := admissible_in_context raw singles a subset positive heavy .hole f stable once

theorem anchor_amount {n : Nat} (singles : Finset (Fin n)) (a : Fin n → Nat) (f : Formula n)
    (anchorWeight : ∀ i ∈ singles, a i = 1) (anchor : f.anchor singles) :
    f.singletons singles = 1 ∧ f.mass a = 1 := by
  cases f with
  | lit i phase =>
      change i ∈ singles at anchor
      simp [Formula.singletons, Formula.mass, anchor, anchorWeight i anchor]
  | merge op l r => exact (show False from anchor).elim

/-- A singleton needs two units of sibling mass, allowing a heavier cut leaf. -/
theorem weighted_budget {n : Nat} (singles : Finset (Fin n)) (a : Fin n → Nat) (f : Formula n)
    (anchorWeight : ∀ i ∈ singles, a i = 1) (shape : Admissible singles a f)
    (notAnchor : ¬ f.anchor singles) : 3 * f.singletons singles ≤ f.mass a := by
  induction f with
  | lit i phase =>
      change i ∉ singles at notAnchor
      simp [Formula.singletons, notAnchor]
  | merge op l r il ir =>
      obtain ⟨hl,hr,left,right⟩ := shape
      change 3 * (l.singletons singles + r.singletons singles) ≤ l.mass a + r.mass a
      by_cases anchorL : l.anchor singles
      · obtain ⟨one, mass⟩ := anchor_amount singles a l anchorWeight anchorL
        obtain ⟨none, two⟩ := left anchorL
        omega
      by_cases anchorR : r.anchor singles
      · obtain ⟨one, mass⟩ := anchor_amount singles a r anchorWeight anchorR
        obtain ⟨none, two⟩ := right anchorR
        omega
      · have low := il hl anchorL
        have high := ir hr anchorR
        omega

#print axioms admissible_from_partial
#print axioms weighted_budget

end VerifyCircuit97013PartialFormula
