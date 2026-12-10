import L90RootedArm

namespace OMA.S_oeis_a225551.SolUpper97
open Shared SolLower45 SolLower90

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def rootFirstOffsets97 : List P45 :=
  [(-1,-1),(-1,0),(-1,1),(0,1),(1,-1),(1,1)]

/-- Exact first Black menu after Kb2 at the named centre root. This
exhibits the missing universal choice already at the first reply. -/
theorem rootFirstBlack97 {n t : ℕ} {f : P45} (near : 4≤t) (far : t+1<n) :
    BMove n (1,1) (1,0) ((t:ℤ),(t:ℤ)) f ↔
    (f.1-(t:ℤ),f.2-(t:ℤ))∈rootFirstOffsets97 := by
  rcases f with ⟨x,y⟩
  constructor
  · rintro ⟨_,⟨ne,hx,hy⟩,_,_,ht⟩
    simp only [abs_le] at hx hy
    have pivot : ¬ ((t:ℤ)=x ∧ (t:ℤ)=y) := by
      rintro ⟨a,b⟩
      exact ne (Prod.ext a b)
    have hq : (x,y)≠((1,0):P45) := by simp [Prod.ext_iff];omega
    have noLine : x-y≠1 := by
      intro line
      have att : Attacked (1,1) (1,0) (x,y) :=
        by
          refine ⟨(1,1),by decide,y.toNat,by omega,?_,?_⟩
          · simp [Prod.ext_iff];omega
          · intro j lo hi hit
            simp [Prod.ext_iff] at hit
            omega
      exact (ht.resolve_left hq) att
    simp only [rootFirstOffsets97,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    omega
  · intro h
    simp only [rootFirstOffsets97,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    refine ⟨?_,?_,?_,?_,Or.inr (centre_not_attacked ?_)⟩
    all_goals simp [OnBoard,KAdj,abs_le,DefenseLine,Prod.ext_iff] <;> omega

theorem namedRoot97 {r : ℕ} (large : 4≤r) :
    let n := 4*r+15
    let z : P45 := (2*(r:ℤ)+8,2*(r:ℤ)+8)
    Start n (0,0) (1,0) z ∧ WMove n (0,0) (1,0) z (1,1) (1,0) ∧
    upperT90 n=6*r+20 := by
  dsimp only
  have safe : ¬ Attacked (0,0) (1,0) (2*(r:ℤ)+8,2*(r:ℤ)+8) :=
    centre_not_attacked (by simp [DefenseLine];omega)
  refine ⟨?_,Or.inl ?_,?_⟩
  · simp [Start,OnBoard,KAdj,abs_le,safe,Prod.ext_iff] <;> omega
  · simp [OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
  · simp [upperT90] <;> omega

#print axioms rootFirstBlack97
#print axioms namedRoot97
end OMA.S_oeis_a225551.SolUpper97
