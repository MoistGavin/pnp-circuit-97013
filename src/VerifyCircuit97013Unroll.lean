import VerifyCircuit97013FormulaLedger
import VerifyCircuit97013ReadLedger

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace VerifyCircuit97013FormulaLedger

def Formula.negate {m : Nat} : Formula m → Formula m
  | .lit i phase => .lit i (!phase)
  | .merge op l r => .merge (!op) l.negate r.negate

theorem Formula.eval_negate {m : Nat} (f : Formula m) (x : Fin m → Bool) :
    f.negate.eval x = !(f.eval x) := by
  induction f with
  | lit i phase =>
      simp only [Formula.negate, Formula.eval]
      cases x i <;> cases phase <;> rfl
  | merge op l r ihl ihr =>
      cases op
      · change (l.negate.eval x || r.negate.eval x) = !(l.eval x && r.eval x)
        rw [ihl, ihr]
        cases l.eval x <;> cases r.eval x <;> rfl
      · change (l.negate.eval x && r.negate.eval x) = !(l.eval x || r.eval x)
        rw [ihl, ihr]
        cases l.eval x <;> cases r.eval x <;> rfl

def Formula.mass {m : Nat} (weight : Fin m → Nat) : Formula m → Nat
  | .lit i _ => weight i
  | .merge _ l r => l.mass weight + r.mass weight

theorem Formula.mass_negate {m : Nat} (f : Formula m) (weight : Fin m → Nat) :
    f.negate.mass weight = f.mass weight := by
  induction f with
  | lit i phase => rfl
  | merge op l r ihl ihr => change l.negate.mass weight + r.negate.mass weight = _; rw [ihl, ihr]; rfl

theorem Formula.mass_one {m : Nat} (f : Formula m) : f.mass (fun _ => 1) = f.leaves := by
  induction f with
  | lit i phase => rfl
  | merge op l r ihl ihr => simp [Formula.mass, Formula.leaves, ihl, ihr]

theorem Formula.mass_indicator {m : Nat} (f : Formula m) (q : Fin m) :
    f.mass (fun i => if i = q then 1 else 0) = f.occurs q := by
  induction f with
  | lit i phase => rfl
  | merge op l r ihl ihr => simp [Formula.mass, Formula.occurs, ihl, ihr]

theorem Formula.mass_set {m : Nat} (f : Formula m) (S : Finset (Fin m)) :
    f.mass (fun i => if i ∈ S then 1 else 0) = f.singletons S := by
  induction f with
  | lit i phase => rfl
  | merge op l r ihl ihr => simp [Formula.mass, Formula.singletons, ihl, ihr]

theorem Formula.mass_zero {m : Nat} (f : Formula m) : f.mass (fun _ => 0) = 0 := by
  induction f with
  | lit i phase => rfl
  | merge op l r il ir => simp [Formula.mass, il, ir]

theorem Formula.mass_add {m : Nat} (f : Formula m) (a b : Fin m → Nat) :
    f.mass (fun i => a i + b i) = f.mass a + f.mass b := by
  induction f with
  | lit i phase => rfl
  | merge op l r il ir => simp only [Formula.mass, il, ir]; omega

def Formula.Positive {m : Nat} : Formula m → Prop
  | .lit _ phase => phase = false
  | .merge _ l r => l.Positive ∧ r.Positive

end VerifyCircuit97013FormulaLedger

namespace VerifyCircuit97013Unroll

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.MetaComplexity.Helpers.Readers VerifyCircuit97013FormulaLedger

private def default (n : Nat) : Formula (n+1) := .lit 0 false

def applyGate (n : Nat) (g : Gate) (child : Nat → Formula (n+1)) : Formula (n+1) :=
  match g.op, g.inputs with
  | .not, [a] => (child a).negate
  | .and, [a,b] => .merge false (child a) (child b)
  | .or, [a,b] => .merge true (child a) (child b)
  | _, _ => default n

private def expand (n : Nat) (gs : List Gate) : Nat → Nat → Formula (n+1)
  | 0, _ => default n
  | d+1, w =>
    if h : w < n+1 then .lit ⟨w,h⟩ false
    else match gs[w-(n+1)]? with
      | none => default n
      | some g => applyGate n g (expand n gs d)

private theorem expand_raw (n : Nat) (gs : List Gate) (d w : Nat) (hw : w < n+1) :
    expand n gs (d+1) w = .lit ⟨w, hw⟩ false := by
  simp [expand, hw]

private theorem expand_gate {n : Nat} {gs : List Gate} {q : Nat} {g : Gate}
    (h : gs[q]? = some g) (d : Nat) :
    expand n gs (d+1) (n+1+q) = applyGate n g (expand n gs d) := by
  have hnot : ¬ n+1+q < n+1 := by omega
  simp [expand, hnot, h]

private theorem expand_same (n : Nat) (gs : List Gate) (clean : CleanL (n+1) gs) (w : Nat) :
    ∀ d e, w < d → w < e → expand n gs d w = expand n gs e w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro d e hd he
      cases d with
      | zero => omega
      | succ d =>
          cases e with
          | zero => omega
          | succ e =>
              by_cases raw : w < n+1
              · rw [expand_raw n gs d w raw, expand_raw n gs e w raw]
              · obtain ⟨q, rfl⟩ : ∃ q, w = n+1+q := ⟨w-(n+1),by omega⟩
                cases h : gs[q]? with
                | none =>
                    have out : ¬ n+1+q < n+1 := by omega
                    simp [expand, out, h]
                | some g =>
                    rw [expand_gate h d, expand_gate h e]
                    rcases clean q g h with ⟨op, a, ha, inputs⟩ | ⟨op, a, b, ha, hb, inputs⟩
                    · simp only [applyGate, op, inputs, ih a ha d e (by omega) (by omega)]
                    · have ea := ih a ha d e (by omega) (by omega)
                      have eb := ih b hb d e (by omega) (by omega)
                      rcases op with op | op <;> simp only [applyGate, op, inputs, ea, eb]

def unroll (n : Nat) (gs : List Gate) (w : Nat) : Formula (n+1) := expand n gs (w+1) w

theorem unroll_input (n : Nat) (gs : List Gate) (w : Nat) (h : w < n+1) :
    unroll n gs w = .lit ⟨w,h⟩ false := expand_raw n gs w w h

theorem unroll_gate {n : Nat} {gs : List Gate} {q : Nat} {g : Gate}
    (clean : CleanL (n+1) gs) (h : gs[q]? = some g) :
    unroll n gs (n+1+q) = applyGate n g (unroll n gs) := by
  rw [unroll, expand_gate h (n+1+q)]
  have earlier (w : Nat) (hw : w < n+1+q) : expand n gs (n+1+q) w = unroll n gs w :=
    expand_same n gs clean w (n+1+q) (w+1) hw (by omega)
  rcases clean q g h with ⟨op, a, ha, inputs⟩ | ⟨op, a, b, ha, hb, inputs⟩
  · simp only [applyGate, op, inputs, earlier a ha]
  · rcases op with op | op <;> simp only [applyGate, op, inputs, earlier a ha, earlier b hb]

theorem unroll_evaluates {n : Nat} {gs : List Gate} (clean : CleanL (n+1) gs) (x : Fin (n+1) → Bool)
    (w : Nat) : w < n+1+gs.length → (unroll n gs w).eval x = vl gs x w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro within
      by_cases raw : w < n+1
      · rw [unroll_input n gs w raw, vl_input gs x w raw]
        simp [Formula.eval]
      · obtain ⟨q,rfl⟩ : ∃ q, w = n+1+q := ⟨w-(n+1),by omega⟩
        have hi : q < gs.length := by omega
        let g := gs[q]
        have entry : gs[q]? = some g := List.getElem?_eq_getElem hi
        rw [unroll_gate clean entry, vl_gate gs clean x q g entry]
        rcases clean q g entry with ⟨op, a, ha, inputs⟩ | ⟨op, a, b, ha, hb, inputs⟩
        · have ea := ih a ha (by omega)
          simp [applyGate, op, inputs, Formula.eval_negate, ea, GateOp.eval]
        · have ea := ih a ha (by omega)
          have eb := ih b hb (by omega)
          rcases op with op | op
          · simp only [applyGate, op, inputs, List.map_cons, List.map_nil, Formula.eval, ea, eb]
            cases vl gs x a <;> cases vl gs x b <;> rfl
          · simp only [applyGate, op, inputs, List.map_cons, List.map_nil, Formula.eval, ea, eb]
            cases vl gs x a <;> cases vl gs x b <;> rfl

theorem wire_mass {n : Nat} {gs : List Gate} (clean : CleanL (n+1) gs)
    (weight : Fin (n+1) → Nat) (q : Nat) (g : Gate) (entry : gs[q]? = some g) :
    (unroll n gs (n+1+q)).mass weight = (g.inputs.map (fun w => (unroll n gs w).mass weight)).sum := by
  rw [unroll_gate clean entry]
  rcases clean q g entry with ⟨op, a, _, inputs⟩ | ⟨op, a, b, _, _, inputs⟩
  · simp [applyGate, op, inputs, Formula.mass_negate]
  · rcases op with op | op <;> simp [applyGate, op, inputs, Formula.mass]

theorem unroll_positive {n : Nat} {gs : List Gate} (clean : CleanL (n+1) gs)
    (positive : ∀ g ∈ gs, g.op ≠ .not) (w : Nat) : w < n+1+gs.length → (unroll n gs w).Positive := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro valid
      by_cases raw : w < n+1
      · rw [unroll_input n gs w raw]
        exact rfl
      · obtain ⟨q, rfl⟩ : ∃ q, w = n+1+q := ⟨w-(n+1), by omega⟩
        have idx : q < gs.length := by omega
        let g := gs[q]
        have entry : gs[q]? = some g := List.getElem?_eq_getElem idx
        rw [unroll_gate clean entry]
        rcases clean q g entry with ⟨op,_,_,_⟩ | ⟨ops,a,b,ha,hb,src⟩
        · exact (positive g (List.mem_of_getElem? entry) op).elim
        · have pa := ih a ha (by omega)
          have pb := ih b hb (by omega)
          rcases ops with op | op <;> simpa [applyGate, op, src, Formula.Positive] using And.intro pa pb

#print axioms unroll_evaluates
#print axioms wire_mass

end VerifyCircuit97013Unroll
