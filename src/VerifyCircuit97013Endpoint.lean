import VerifyCircuit97013CofactorFacts
import VerifyCircuit97013EightBinary

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace VerifyCircuit97013Endpoint

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers
open PEqualNP.MetaComplexity.Helpers.Readers VerifyCircuit97013ReadLedger
open VerifyCircuit97013Conditional13 VerifyCircuit97013CofactorFacts VerifyCircuit97013EightBinary

private theorem wire_order {m : Nat} (gs : List Gate) (clean : CleanL m gs)
    (x y : Fin m → Bool) (inputs : ∀ i, x i = true → y i = true)
    (not_order : ∀ q g, gs[q]? = some g → g.op = GateOp.not →
      vl gs x (m+q) = true → vl gs y (m+q) = true) (w : Nat) :
    w < m + gs.length → vl gs x w = true → vl gs y w = true := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro within value
      by_cases raw : w < m
      · rw [vl_input gs x w raw] at value
        rw [vl_input gs y w raw]
        exact inputs _ value
      · obtain ⟨q, rfl⟩ : ∃ q, w = m+q := ⟨w-m, by omega⟩
        have hi : q < gs.length := by omega
        let g := gs[q]
        have entry : gs[q]? = some g := List.getElem?_eq_getElem hi
        rcases clean q g entry with ⟨op, _, _, _⟩ | ⟨ops, a, b, ha, hb, src⟩
        · exact not_order q g entry op value
        · have la := ih a ha (by omega)
          have lb := ih b hb (by omega)
          rw [vl_gate gs clean x q g entry, src] at value
          rw [vl_gate gs clean y q g entry, src]
          rcases ops with op | op
          · simp [op, GateOp.eval] at value ⊢
            exact ⟨la value.1, lb value.2⟩
          · simp [op, GateOp.eval] at value ⊢
            exact value.imp la lb

private theorem output_in_range {m : Nat} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : Nat}
    (L : Least m f gs o) (ends : f (fun _ => false) = true ∧ f (fun _ => true) = false) :
    o < m + gs.length := by
  by_contra h
  have atZero := L.hev (fun _ => false)
  rw [vl_beyond gs _ o (by omega), ends.1] at atZero
  exact Bool.false_ne_true atZero

private theorem has_not {m : Nat} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : Nat}
    (L : Least m f gs o) (ends : f (fun _ => false) = true ∧ f (fun _ => true) = false) :
    ∃ (q : Nat) (g : Gate), gs[q]? = some g ∧ g.op = GateOp.not := by
  classical
  by_contra none
  have start : vl gs (fun _ => false) o = true := (L.hev _).trans ends.1
  have final : vl gs (fun _ => true) o = true :=
    wire_order gs L.hcl _ _ (fun _ _ => rfl)
      (fun q g entry op _ => (none ⟨q,g,entry,op⟩).elim) o (output_in_range L ends) start
  rw [L.hev, ends.2] at final
  exact Bool.false_ne_true final

private theorem sole_not_output {m : Nat} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o q : Nat}
    (L : Least m f gs o) (ends : f (fun _ => false) = true ∧ f (fun _ => true) = false)
    (unique : ∀ r g, gs[r]? = some g → g.op = GateOp.not → r = q) (x : Fin m → Bool) :
    vl gs x (m+q) = f x := by
  have valid := output_in_range L ends
  cases state : vl gs x (m+q) with
  | false =>
      cases fx : f x with
      | false => rfl
      | true =>
          exfalso
          have start : vl gs x o = true := (L.hev _).trans fx
          have final : vl gs (fun _ => true) o = true :=
            wire_order gs L.hcl x _ (fun _ _ => rfl) (fun r g entry op value => by
              rw [unique r g entry op, state] at value
              exact (Bool.false_ne_true value).elim) o valid start
          rw [L.hev, ends.2] at final
          exact Bool.false_ne_true final
  | true =>
      have start : vl gs (fun _ => false) o = true := (L.hev _).trans ends.1
      have final : vl gs x o = true :=
        wire_order gs L.hcl _ x (fun _ bad => (Bool.false_ne_true bad).elim)
          (fun r g entry op _ => by rw [unique r g entry op]; exact state) o valid start
      exact (L.hev x).symm.trans final |>.symm

private theorem wires_initial_prefix (gs : List Gate) (init : List Bool) :
    init <+: wiresFrom gs init := by
  induction gs generalizing init with
  | nil => exact List.prefix_refl _
  | cons g rest ih =>
      change init <+: wiresFrom rest (init ++ [g.op.eval (g.inputs.map fun i => init.getD i false)])
      exact (List.prefix_append init _).trans (ih _)

private theorem wiresFrom_append' (a b : List Gate) (init : List Bool) :
    wiresFrom (a ++ b) init = wiresFrom b (wiresFrom a init) := by
  induction a generalizing init with
  | nil => rfl
  | cons g a ih => exact ih _

private theorem prefix_value {m : Nat} (gs : List Gate) (r j : Nat) (rWithin : r ≤ gs.length)
    (earlier : j < m+r) (x : Fin m → Bool) : vl (gs.take r) x j = vl gs x j := by
  obtain ⟨rest, eq⟩ := wires_initial_prefix (gs.drop r) (wiresFrom (gs.take r) (List.ofFn x))
  have len : j < (wiresFrom (gs.take r) (List.ofFn x)).length := by
    rw [length_wiresFrom]
    simpa [List.length_take, Nat.min_eq_left rWithin, Nat.add_comm] using earlier
  have parts : gs = gs.take r ++ gs.drop r := (List.take_append_drop r gs).symm
  have combine : wiresFrom gs (List.ofFn x) = wiresFrom (gs.take r) (List.ofFn x) ++ rest := by
    conv_lhs => rw [parts, wiresFrom_append']
    exact eq.symm
  simp [vl, combine, List.getD_eq_getElem?_getD, List.getElem?_append_left len]

private theorem one_not_prefix {m : Nat} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : Nat}
    (L : Least m f gs o) (ends : f (fun _ => false) = true ∧ f (fun _ => true) = false)
    (unary : unaryCount gs ≤ 1) (s : Nat) (size : gs.length ≤ s+1) :
    HasCircuitSize m (fun x => !(f x)) s := by
  obtain ⟨q,g,entry,op⟩ := has_not L ends
  have unique (r : Nat) (g' : Gate) (entry' : gs[r]? = some g') (op' : g'.op = GateOp.not) : r = q :=
    unary_indices_equal unary entry' entry op' op
  have within := (List.getElem?_eq_some_iff.1 entry).1
  rcases L.hcl q g entry with ⟨_,p,earlier,src⟩ | ⟨ops,_,_,_,_,_⟩
  · refine ⟨⟨gs.take q,p⟩, ?_, ?_, ?_⟩
    · intro g' member
      exact (clean_nok m gs L.hcl g' (List.mem_of_mem_take member)).1
    · change (gs.take q).length ≤ s
      rw [List.length_take, Nat.min_eq_left (by omega)]
      omega
    · intro x
      change vl (gs.take q) x p = !(f x)
      rw [prefix_value gs q p (by omega) earlier x, ← sole_not_output L ends unique x,
        vl_not gs L.hcl x q g entry p op src, Bool.not_not]
  · rcases ops with andOp | orOp
    · exact GateOp.noConfusion (op.symm.trans andOp)
    · exact GateOp.noConfusion (op.symm.trans orOp)

theorem cofactor_dep (i : Fin 6) : Dep falseCofactor i := by
  let p : Fin 6 := if i = 0 then 1 else 0
  have neq : i ≠ p := by
    intro eq
    by_cases h : i = 0
    · simp [p,h] at eq
    · simp [p,h] at eq
  obtain ⟨x, hx⟩ := all_restrictions_lossless p i neq false
  let y := Function.update x p false
  refine ⟨y, ?_⟩
  have comm : Function.update y i (!y i) = Function.update (Function.update x i (!x i)) p false := by
    funext j
    by_cases hp : j = p
    · subst j
      simp [y, Function.update_of_ne (Ne.symm neq)]
    · by_cases hi : j = i
      · subst j
        simp [y, Function.update_of_ne neq]
      · simp [y, Function.update_of_ne hp, Function.update_of_ne hi]
  rw [comm]
  exact hx

theorem cofactor_restrict : RestrNC falseCofactor := by
  intro p _ b
  let q : Fin 6 := if p = 0 then 1 else 0
  have different : q ≠ p := by
    intro e
    by_cases hp : p = 0
    · simp [q,hp] at e
    · have ep : (0 : Fin 6) = p := by simpa [q,hp] using e
      exact hp ep.symm
  exact dep_nc (all_restrictions_lossless p q different b)

/-- Any nine-gate circuit for the falling cofactor yields an eight-gate circuit for its complement. -/
theorem cofactor_cap9_reduces (h : HasCircuitSize 6 falseCofactor 9) :
    HasCircuitSize 6 (fun x => !(falseCofactor x)) 8 := by
  obtain ⟨gs,o,L,size⟩ := exists_least 6 falseCofactor 9 (dep_nc (cofactor_dep 0)) h
  have bin : 8 ≤ binaryCount gs := stable_requires_binary (n:=5) (by decide)
    L cofactor_restrict cofactor_dep (fun p q neq _ b => all_restrictions_lossless p q neq b)
  have count := gate_count_partition gs
  exact one_not_prefix L endpoints (by omega) 8 size

def positiveCofactor (x : Fin 6 → Bool) : Bool := !(falseCofactor x)

private theorem not_dep {m : Nat} {f : (Fin m → Bool) → Bool} {i : Fin m}
    (d : Dep f i) : Dep (fun x => !(f x)) i := by
  obtain ⟨x, dx⟩ := d
  refine ⟨x, fun eq => dx ?_⟩
  simpa only [Bool.not_not] using congrArg (fun a : Bool => !a) eq

theorem positive_dep (i : Fin 6) : Dep positiveCofactor i := not_dep (cofactor_dep i)

theorem positive_keeps (p : Fin 6) : VerifyCircuit97013PaidEdge.Keeps positiveCofactor p :=
  fun q different _ b => not_dep (all_restrictions_lossless p q different b)

theorem positive_restrict : RestrNC positiveCofactor := by
  intro p _ b
  obtain ⟨x,y,neq⟩ := cofactor_restrict p (cofactor_dep p) b
  refine ⟨x,y,fun eq => neq ?_⟩
  simpa only [positiveCofactor, Bool.not_not] using congrArg (fun a : Bool => !a) eq

/-- For decreasing endpoint values, the prefix before the sole NOT computes the complement. -/
theorem sole_not_prefix {m : Nat} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : Nat}
    (L : Least m f gs o) (ends : f (fun _ => false) = true ∧ f (fun _ => true) = false)
    (unary : unaryCount gs ≤ 1) (s : Nat) (size : gs.length ≤ s+1) :
    HasCircuitSize m (fun x => !(f x)) s :=
  one_not_prefix L ends unary s size

/-- A least signed circuit for the increasing cofactor at cap eight is already positive. -/
theorem positive_cap8_clean (h : HasCircuitSize 6 positiveCofactor 8) :
    ∃ (gs : List Gate) (o : Nat), Least 6 positiveCofactor gs o ∧ gs.length = 8 ∧
      ∀ g ∈ gs, g.op ≠ .not := by
  obtain ⟨gs,o,L,size⟩ := exists_least 6 positiveCofactor 8 (dep_nc (positive_dep 0)) h
  have bin : 8 ≤ binaryCount gs := stable_requires_binary (n:=5) (by decide)
    L positive_restrict positive_dep positive_keeps
  have count := gate_count_partition gs
  exact ⟨gs,o,L,by omega,fun _ member => unary_zero_excludes_not (by omega) member⟩

theorem cofactor_cap9_gives_monotone8 (h : HasCircuitSize 6 falseCofactor 9) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ 8 ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = positiveCofactor x := by
  obtain ⟨gs,o,L,size,positive⟩ := positive_cap8_clean (cofactor_cap9_reduces h)
  refine ⟨⟨gs,o⟩, ?_, by change gs.length ≤ 8; omega, L.hev⟩
  intro g member
  obtain ⟨q,entry⟩ := List.mem_iff_getElem?.1 member
  rcases L.hcl q g entry with ⟨op,_,_,_⟩ | ⟨ops,_,_,_,_,inputs⟩
  · exact (positive g member op).elim
  · exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ops, by simp [inputs]⟩

theorem lower13_of_positive_floor
    (floor : ∀ C : Circuit, Monotone2 C →
      (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = positiveCofactor x) → 9 ≤ C.size)
    (s : Nat) (h : HasCircuitSize 7 target s) : 13 ≤ s := by
  apply lower13 _ s h
  intro t ht
  by_contra small
  obtain ⟨C,fan,size,eval⟩ := ht
  have nine : HasCircuitSize 6 falseCofactor 9 := ⟨C,fan,by omega,eval⟩
  obtain ⟨D, positive, atMost, computes⟩ := cofactor_cap9_gives_monotone8 nine
  have tooLarge := floor D positive computes
  omega

#print axioms cofactor_cap9_reduces
#print axioms lower13_of_positive_floor

end VerifyCircuit97013Endpoint
