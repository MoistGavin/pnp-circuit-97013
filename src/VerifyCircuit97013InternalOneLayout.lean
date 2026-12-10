import VerifyCircuit97013WeightedTight

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace VerifyCircuit97013InternalOneLayout

open VerifyCircuit97013FormulaLedger VerifyCircuit97013Unroll VerifyCircuit97013WeightedTight
open VerifyCircuit97013InternalLossless VerifyCircuit97013InternalParts VerifyCircuit97013PositiveLayout

structure Arranged (D : Layout) where
  a : Formula 7
  b : Formula 7
  tail : Formula 7
  first : Piece (outerSingles D) a
  second : Piece (outerSingles D) b
  firstCut : first.other = .lit cut false
  secondCut : second.other = .lit cut false
  tailClear : tail.occurs cut = 0
  big : Bool
  small : Bool
  siblings : Bool
  eval : ∀ x : Fin 7 → Bool, (outer D).eval x =
    if siblings then bitop big (bitop small (a.eval x) (b.eval x)) (tail.eval x)
    else bitop big (bitop small (a.eval x) (tail.eval x)) (b.eval x)
  mass : ∀ weight : Fin 7 → Nat, (outer D).mass weight =
    a.mass weight + b.mass weight + tail.mass weight
  firstContext : ∃ K : Context 7, outer D = K.plug a
  secondContext : ∃ K : Context 7, outer D = K.plug b

private theorem piece_cut (D : Layout) {f : Formula 7} (B : Piece (outerSingles D) f) :
    (B.other = .lit cut false ∧ f.occurs cut = 1) ∨ f.occurs cut = 0 := by
  have different := (Finset.mem_erase.1 (singles_raw D (Finset.mem_filter.1 B.selected).1)).1
  rcases B.split with eq | ⟨pair,p,q,hp,hq,eq⟩
  · exact Or.inl ⟨eq,by simp only [B.occurs,eq,Formula.occurs,different,ite_false,eq_self,ite_true,
      Nat.zero_add]⟩
  · have dp := (Finset.mem_erase.1 hp).1
    have dq := (Finset.mem_erase.1 hq).1
    exact Or.inr (by simp only [B.occurs,eq,Formula.occurs,different,dp,dq,ite_false,Nat.add_zero])

/-- With one inner singleton the outer formula consists of two cut attachments and one raw block. -/
theorem arrange (D : Layout) (internal : 6 ≤ D.extra) (one : (innerSingles D).card = 1) :
    Nonempty (Arranged D) := by
  have part := singles_parts_count D internal
  obtain ⟨tight,count⟩ := outer_tight_shape D internal
  have three : (outer D).singletons (outerSingles D) = 3 := by omega
  obtain ⟨big,small,a,b,c,ha,hb,hc,root⟩ := tight_three tight three
  have positive := outer_positive D internal
  have pos : a.Positive ∧ b.Positive ∧ c.Positive := by
    rcases root with eq | eq
    · rw [eq] at positive
      exact ⟨positive.1.1,positive.1.2,positive.2⟩
    · rw [eq] at positive
      exact ⟨positive.2.1,positive.2.2,positive.1⟩
  obtain ⟨A⟩ := piece ha pos.1
  obtain ⟨B⟩ := piece hb pos.2.1
  obtain ⟨C⟩ := piece hc pos.2.2
  have eval (x : Fin 7 → Bool) : (outer D).eval x =
      bitop big (bitop small (a.eval x) (b.eval x)) (c.eval x) := by
    rcases root with eq | eq
    · rw [eq,eval_merge,eval_merge]
    · rw [eq,eval_merge,eval_merge,bitop_comm big]
  have mass (w : Fin 7 → Nat) : (outer D).mass w = a.mass w + b.mass w + c.mass w := by
    rcases root with eq | eq
    · rw [eq,Formula.mass,Formula.mass]
    · rw [eq,Formula.mass,Formula.mass,Nat.add_comm]
  have occurs : a.occurs cut + b.occurs cut + c.occurs cut = 2 := by
    have base := outer_cut_twice D internal
    rcases root with eq | eq
    · rw [eq,Formula.occurs,Formula.occurs] at base
      exact base
    · rw [eq,Formula.occurs,Formula.occurs,Nat.add_comm] at base
      exact base
  obtain ⟨KA,eA,KB,eB,KC,eC⟩ :
      ∃ (KA : Context 7), outer D = KA.plug a ∧
        ∃ (KB : Context 7), outer D = KB.plug b ∧
          ∃ (KC : Context 7), outer D = KC.plug c := by
    rcases root with eq | eq
    · exact ⟨.left small (.left big .hole c) b,eq,.right small a (.left big .hole c),eq,
        .right big (.merge small a b) .hole,eq⟩
    · exact ⟨.left small (.right big c .hole) b,eq,.right small a (.right big c .hole),eq,
        .left big .hole (.merge small a b),eq⟩
  rcases piece_cut D A with ⟨aCut,ac⟩ | ac <;>
    rcases piece_cut D B with ⟨bCut,bc⟩ | bc <;>
    rcases piece_cut D C with ⟨cCut,cc⟩ | cc <;> try omega
  · exact ⟨⟨a,b,c,A,B,aCut,bCut,cc,big,small,true,eval,mass,⟨KA,eA⟩,⟨KB,eB⟩⟩⟩
  · refine ⟨⟨a,c,b,A,C,aCut,cCut,bc,big,small,false,eval,?_,⟨KA,eA⟩,⟨KC,eC⟩⟩⟩
    intro w
    rw [mass]
    omega
  · refine ⟨⟨b,c,a,B,C,bCut,cCut,ac,big,small,false,?_,?_,⟨KB,eB⟩,⟨KC,eC⟩⟩⟩
    · intro x
      rw [eval,bitop_comm small]
      rfl
    · intro w
      rw [mass]
      omega

#print axioms arrange

end VerifyCircuit97013InternalOneLayout
