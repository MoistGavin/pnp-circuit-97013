import VerifyCircuit97013Unroll

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace VerifyCircuit97013FormulaLedger

def Formula.reindex {m n : Nat} (a : Fin m → Fin n) : Formula m → Formula n
  | .lit i phase => .lit (a i) phase
  | .merge op l r => .merge op (l.reindex a) (r.reindex a)

theorem Formula.reindex_eq_negate {m n : Nat} (a : Fin m → Fin n) (f : Formula m) :
    f.negate.reindex a = (f.reindex a).negate := by
  induction f with
  | lit i phase => rfl
  | merge op l r il ir => simp [Formula.reindex, Formula.negate, il, ir]

theorem Formula.reindex_eval {m n : Nat} (a : Fin m → Fin n) (f : Formula m) (x : Fin n → Bool) :
    (f.reindex a).eval x = f.eval (x ∘ a) := by
  induction f with
  | lit i phase => rfl
  | merge op l r il ir => simp [Formula.reindex, Formula.eval, il, ir]

theorem Formula.reindex_mass {m n : Nat} (a : Fin m → Fin n) (f : Formula m) (weight : Fin n → Nat) :
    (f.reindex a).mass weight = f.mass (weight ∘ a) := by
  induction f with
  | lit i phase => rfl
  | merge op l r il ir => simp [Formula.reindex, Formula.mass, il, ir]

end VerifyCircuit97013FormulaLedger

namespace VerifyCircuit97013MarkedUnroll

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.MetaComplexity.Helpers.Readers VerifyCircuit97013FormulaLedger VerifyCircuit97013Unroll

private def default : Formula 7 := .lit 0 false

def mark (cut w : Nat) : Option (Formula 7) :=
  if w = cut then some (.lit (Fin.last 6) false)
  else if hw : w < 6 then some (.lit (Fin.castSucc ⟨w,hw⟩) false) else none

def extend (x : Fin 6 → Bool) (b : Bool) (i : Fin 7) : Bool :=
  if h : i.val < 6 then x ⟨i.val,h⟩ else b

@[simp] theorem extend_input (x : Fin 6 → Bool) (b : Bool) (i : Fin 6) :
    extend x b (Fin.castSucc i) = x i := by simp [extend, i.isLt]

@[simp] theorem extend_last (x : Fin 6 → Bool) (b : Bool) : extend x b (Fin.last 6) = b := by
  simp [extend]

private def expand (gs : List Gate) (cut : Nat) : Nat → Nat → Formula 7
  | 0, _ => default
  | d+1, w =>
    match mark cut w with
    | some f => f
    | none => match gs[w-6]? with
      | none => default
      | some g => applyGate 6 g (expand gs cut d)

private theorem expand_here {gs : List Gate} {cut w d : Nat} {f : Formula 7}
    (marked : mark cut w = some f) : expand gs cut (d+1) w = f := by simp [expand, marked]

private theorem expand_gate {gs : List Gate} {cut q : Nat} {g : Gate}
    (h : gs[q]? = some g) (unmarked : mark cut (6+q) = none) (d : Nat) :
    expand gs cut (d+1) (6+q) = applyGate 6 g (expand gs cut d) := by
  simp [expand, unmarked, h]

private theorem expand_same (gs : List Gate) (clean : CleanL 6 gs) (cut w : Nat) :
    ∀ d e, w < d → w < e → expand gs cut d w = expand gs cut e w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro d e hd he
      cases d with
      | zero => omega
      | succ d =>
          cases e with
          | zero => omega
          | succ e =>
              cases marker : mark cut w with
              | some f => rw [expand_here marker, expand_here marker]
              | none =>
                  have wGate : 6 ≤ w := by
                    by_contra nt
                    have small : w < 6 := by omega
                    by_cases same : w = cut <;> simp [mark, same, small] at marker
                  obtain ⟨q, rfl⟩ : ∃ q, w = 6+q := ⟨w-6,by omega⟩
                  cases h : gs[q]? with
                  | none => simp [expand, marker, h]
                  | some g =>
                      rw [expand_gate h marker d, expand_gate h marker e]
                      rcases clean q g h with ⟨op, a, ha, inputs⟩ | ⟨op, a, b, ha, hb, inputs⟩
                      · simp only [applyGate, op, inputs, ih a ha d e (by omega) (by omega)]
                      · have ea := ih a ha d e (by omega) (by omega)
                        have eb := ih b hb d e (by omega) (by omega)
                        rcases op with op | op <;> simp only [applyGate, op, inputs, ea, eb]

def cutWire (gs : List Gate) (cut w : Nat) : Formula 7 := expand gs cut (w+1) w

theorem cutWire_here {gs : List Gate} {cut w : Nat} {f : Formula 7} (marker : mark cut w = some f) :
    cutWire gs cut w = f := expand_here marker

theorem cutWire_raw (gs : List Gate) (cut w : Nat) (hcut : 6 ≤ cut) (hw : w < 6) :
    cutWire gs cut w = .lit (Fin.castSucc ⟨w,hw⟩) false := by
  apply cutWire_here
  have different : w ≠ cut := by omega
  simp [mark, different, hw]

theorem cutWire_gate {gs : List Gate} {cut q : Nat} {g : Gate} (clean : CleanL 6 gs)
    (h : gs[q]? = some g) (notCut : 6+q ≠ cut) :
    cutWire gs cut (6+q) = applyGate 6 g (cutWire gs cut) := by
  have unmarked : mark cut (6+q) = none := by simp [mark,notCut]
  rw [cutWire, expand_gate h unmarked (6+q)]
  have earlier (w : Nat) (hw : w < 6+q) : expand gs cut (6+q) w = cutWire gs cut w :=
    expand_same gs clean cut w (6+q) (w+1) hw (by omega)
  rcases clean q g h with ⟨op, a, ha, inputs⟩ | ⟨op, a, b, ha, hb, inputs⟩
  · simp only [applyGate, op, inputs, earlier a ha]
  · rcases op with op | op <;> simp only [applyGate, op, inputs, earlier a ha, earlier b hb]

theorem cut_before {gs : List Gate} (clean : CleanL 6 gs) (cut : Nat) (hcut : 6 ≤ cut) (w : Nat) :
    w < cut → w < 6+gs.length →
      cutWire gs cut w = (unroll 5 gs w).reindex Fin.castSucc := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro wBefore within
      by_cases raw : w < 6
      · rw [cutWire_raw gs cut w hcut raw, unroll_input 5 gs w raw]
        rfl
      · obtain ⟨q, rfl⟩ : ∃ q, w = 6+q := ⟨w-6, by omega⟩
        have qidx : q < gs.length := by omega
        let g := gs[q]
        have entry : gs[q]? = some g := List.getElem?_eq_getElem qidx
        rw [cutWire_gate clean entry (by omega), unroll_gate clean entry]
        rcases clean q g entry with ⟨op, a, ha, inputs⟩ | ⟨op, a, b, ha, hb, inputs⟩
        · have same := ih a ha (by omega) (by omega)
          simp only [applyGate, op, inputs, same, Formula.reindex_eq_negate]
        · have sa := ih a ha (by omega) (by omega)
          have sb := ih b hb (by omega) (by omega)
          rcases op with op | op <;> simp only [applyGate, op, inputs, sa, sb, Formula.reindex]

theorem cut_eval {gs : List Gate} (clean : CleanL 6 gs) (cut : Nat) (hcut : 6 ≤ cut)
    (x : Fin 6 → Bool) (w : Nat) : w < 6+gs.length →
      (cutWire gs cut w).eval (extend x (vl gs x cut)) = vl gs x w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro within
      by_cases same : w = cut
      · subst w
        have marker : mark cut cut = some (.lit (Fin.last 6) false) := by simp [mark]
        rw [cutWire_here marker]
        change xor (extend x (vl gs x cut) (Fin.last 6)) false = vl gs x cut
        rw [extend_last]
        simp
      · by_cases raw : w < 6
        · rw [cutWire_raw gs cut w hcut raw, vl_input gs x w raw]
          change xor (extend x (vl gs x cut) (Fin.castSucc ⟨w,raw⟩)) false = x ⟨w,raw⟩
          rw [extend_input]
          simp
        · obtain ⟨q, rfl⟩ : ∃ q, w = 6+q := ⟨w-6, by omega⟩
          have qidx : q < gs.length := by omega
          let g := gs[q]
          have entry : gs[q]? = some g := List.getElem?_eq_getElem qidx
          rw [cutWire_gate clean entry same, vl_gate gs clean x q g entry]
          rcases clean q g entry with ⟨op, a, ha, inputs⟩ | ⟨op, a, b, ha, hb, inputs⟩
          · have sa := ih a ha (by omega)
            simp [applyGate, op, inputs, Formula.eval_negate, sa, GateOp.eval]
          · have sa := ih a ha (by omega)
            have sb := ih b hb (by omega)
            rcases op with op | op
            · simp only [applyGate, op, inputs, List.map_cons, List.map_nil, Formula.eval, sa, sb]
              cases vl gs x a <;> cases vl gs x b <;> rfl
            · simp only [applyGate, op, inputs, List.map_cons, List.map_nil, Formula.eval, sa, sb]
              cases vl gs x a <;> cases vl gs x b <;> rfl

theorem cut_mass {gs : List Gate} (clean : CleanL 6 gs) (cut : Nat) (weight : Fin 7 → Nat)
    (q : Nat) (g : Gate) (entry : gs[q]? = some g) (notCut : 6+q ≠ cut) :
    (cutWire gs cut (6+q)).mass weight = (g.inputs.map (fun w => (cutWire gs cut w).mass weight)).sum := by
  rw [cutWire_gate clean entry notCut]
  rcases clean q g entry with ⟨op, a, _, inputs⟩ | ⟨op, a, b, _, _, inputs⟩
  · simp [applyGate, op, inputs, Formula.mass_negate]
  · rcases op with op | op <;> simp [applyGate, op, inputs, Formula.mass]

#print axioms cut_before
#print axioms cut_eval
#print axioms cut_mass

end VerifyCircuit97013MarkedUnroll
