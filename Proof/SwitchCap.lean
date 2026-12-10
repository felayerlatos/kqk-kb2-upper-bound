import NorthHandoff
import PreAnchorWest

namespace OMA.S_oeis_a225551.SixthSwitchableCap
open KnightRun Shared SolLower45 SolUpper94 SolUpper102 SixthLive49

/-- Local contraction: the king removes the whole back rank of the
king's reply square, regardless of the queen's choice of a real edge. -/
theorem capFan {n : ℕ} {x y : ℤ} {q f : P45}
    (h : BMove n (x,y-2) q (x,y) f) :
    f=(x-1,y) ∨ f=(x+1,y) ∨ f=(x-1,y+1) ∨ f=(x,y+1) ∨ f=(x+1,y+1) := by
  rcases f with ⟨a,b⟩
  rcases h with ⟨_,adj,ne,guard,_⟩
  simp [KAdj,Prod.ext_iff,abs_le] at adj ne guard ⊢
  omega

theorem westFan : List.Perm (replies94 (0,-2) (2,1)) [(-1,0)] := by decide
theorem northFan : List.Perm (replies94 (0,-2) (3,-4)) [(-1,1),(0,1),(1,0),(1,1)] :=
  by decide
theorem extraWest : ((-1,0) : P45) ∈ replies94 (0,-2) (2,-4) := by decide

/-- The white king step is chosen first. Each legal reply may use its own
real edge and certified price, paid out of the same remaining budget. -/
theorem capOfBudget {n k : ℕ} {z w q f₀ : P45}
    (move : move94 ⟨w,q,0,(0,-2),q⟩=true)
    (U : OnBoard n (add45 z (0,-2))) (V : OnBoard n (add45 z q))
    (alive : f₀∈replies94 (0,-2) q) (on : OnBoard n (add45 z f₀))
    (tail : ∀ f, BMove n (add45 z (0,-2)) (add45 z q) z (add45 z f) →
      f≠q ∧ ∃ m≤k, Win n m (add45 z (0,-2)) (add45 z q) (add45 z f)) :
    Win n (k+1) (add45 z w) (add45 z q) z := by
  have white : WMove n (add45 z w) (add45 z q) z (add45 z (0,-2)) (add45 z q) := by
    simp only [move94,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
      nearShift94 (z:=z),nearFalseShift94 (z:=z),travelShift94 (z:=z),shiftZero94] at move
    rcases move with ⟨⟨⟨eq,adj⟩,neq,no⟩,safe⟩|⟨⟨eq,nt,nb⟩,reach⟩
    · exact Or.inl ⟨rfl,U,adj,fun e=>neq (shiftEq94.mp e),
        fun e=>no (shiftEq94.mp (e.trans (shiftZero94 z).symm)),safe⟩
    · exact Or.inr ⟨by rw [eq],V,fun e=>nt (shiftEq94.mp e),
        fun e=>nb (shiftEq94.mp (e.trans (shiftZero94 z).symm)),reach⟩
  refine ⟨_,_,white,Or.inr ⟨_,replyShift94.mpr ⟨on,alive⟩⟩,?_⟩
  intro dest h
  let f : P45 := (dest.1-z.1,dest.2-z.2)
  have same : add45 z f=dest := by simp [f,add45]
  rw [←same] at h ⊢
  obtain ⟨safe,m,fit,after⟩ := tail f h
  exact ⟨fun e=>safe (shiftEq94.mp e),liftBudget after fit⟩

theorem mirrorNorth {n d : ℕ} {x : ℤ}
    (D : 8≤d) (L : (d:ℤ)+2≤x) (R : x+d+9≤(n:ℤ)) :
    Win n (2*d+3) ((n:ℤ)-2-x,(n:ℤ)-4-d)
      ((n:ℤ)-4-x,(n:ℤ)-5-d) ((n:ℤ)-1-x,(n:ℤ)-1-d) := by
  have h := DeepArrival.FileMirror.rotateWin (trueNorthHandoff D L R)
  convert h using 1 <;> try simp [DeepArrival.FileMirror.rot,Prod.ext_iff] <;> omega

theorem northEarlier103 : Win 103 96 (49,53) (51,52) (48,56) :=
  liftBudget handoff103 (by decide)
theorem northEarlier109 : Win 109 102 (52,56) (54,55) (51,59) :=
  liftBudget handoff109 (by decide)
theorem northMirror103 : Win 103 95 (53,53) (51,52) (54,56) :=
  mirrorNorth (d:=46) (x:=48) (by decide) (by decide) (by decide)
theorem northMirror109 : Win 109 101 (56,56) (54,55) (57,59) :=
  mirrorNorth (d:=49) (x:=51) (by decide) (by decide) (by decide)

#check @capOfBudget
#check @mirrorNorth
#print axioms capFan
#print axioms westFan
#print axioms northFan
#print axioms extraWest
#print axioms capOfBudget
#print axioms mirrorNorth
#print axioms northEarlier103
#print axioms northEarlier109
#print axioms northMirror103
#print axioms northMirror109
end OMA.S_oeis_a225551.SixthSwitchableCap

