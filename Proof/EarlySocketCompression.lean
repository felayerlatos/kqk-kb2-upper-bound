import SolRules

namespace OMA.S_oeis_a225551.WindowsSol
open KnightRun
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

private theorem lineSocket {f : ℤ × ℤ → Prop} {u v : ℤ × ℤ} (h : Reach f u v) :
    u.1=v.1 ∨ u.2=v.2 ∨ u.1-u.2=v.1-v.2 ∨ u.1+u.2=v.1+v.2 := by
  obtain ⟨d, hd, j, hj, same, room⟩ := h
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Prod.ext_iff] at same <;> omega

/-- Exact actual-board Black menu; no clipping to a search window. -/
theorem mergedQueenMainMenu {n : ℕ} {x y : ℤ} {z : ℤ × ℤ}
    (hx : 2≤x) (hy : 3≤y) (hiX : x+2<(n:ℤ)) (hiY : y+3<(n:ℤ)) :
    BMove n (x+1,y+2) (x-1,y-3) (x,y) z ↔ z=(x,y-1) ∨ z=(x+1,y) := by
  rcases z with ⟨u,v⟩
  constructor
  · intro bm
    have step := bm.2.1
    simp only [KAdj,ne_eq,Prod.ext_iff,Prod.fst,Prod.snd,abs_le] at step
    have cases : (u=x-1 ∧ v=y-1) ∨ (u=x-1 ∧ v=y) ∨ (u=x-1 ∧ v=y+1) ∨ (u=x ∧ v=y-1) ∨ (u=x ∧ v=y+1) ∨ (u=x+1 ∧ v=y-1) ∨ (u=x+1 ∧ v=y) ∨ (u=x+1 ∧ v=y+1) := by omega
    rcases cases with ⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩
    · exfalso
      rcases bm.2.2.2.2 with cap|miss
      · simp [Prod.ext_iff] at cap <;> omega
      · apply miss
        rw [ex,ey]
        refine ⟨(0,1),by decide,2,by decide,?_,?_⟩
        · simp [Prod.ext_iff] <;> omega
        · intro j hj hl block
          simp [Prod.ext_iff] at block <;> omega
    · exfalso
      rcases bm.2.2.2.2 with cap|miss
      · simp [Prod.ext_iff] at cap <;> omega
      · apply miss
        rw [ex,ey]
        refine ⟨(0,1),by decide,3,by decide,?_,?_⟩
        · simp [Prod.ext_iff] <;> omega
        · intro j hj hl block
          simp [Prod.ext_iff] at block <;> omega
    · exfalso
      rcases bm.2.2.2.2 with cap|miss
      · simp [Prod.ext_iff] at cap <;> omega
      · apply miss
        rw [ex,ey]
        refine ⟨(0,1),by decide,4,by decide,?_,?_⟩
        · simp [Prod.ext_iff] <;> omega
        · intro j hj hl block
          simp [Prod.ext_iff] at block <;> omega
    · rw [ex,ey] <;> exact Or.inl rfl
    · exact False.elim (bm.2.2.2.1 (by simp [KAdj,Prod.ext_iff,abs_le];omega))
    · exfalso
      rcases bm.2.2.2.2 with cap|miss
      · simp [Prod.ext_iff] at cap <;> omega
      · apply miss
        rw [ex,ey]
        refine ⟨(1,1),by decide,2,by decide,?_,?_⟩
        · simp [Prod.ext_iff] <;> omega
        · intro j hj hl block
          simp [Prod.ext_iff] at block <;> omega
    · rw [ex,ey] <;> exact Or.inr (rfl)
    · exact False.elim (bm.2.2.2.1 (by simp [KAdj,Prod.ext_iff,abs_le];omega))
  · intro h
    rcases h with e|e <;> rw [e] <;>
      refine ⟨?_,?_,?_,?_,Or.inr ?_⟩
    all_goals first | (simp [OnBoard,KAdj,Prod.ext_iff,abs_le] <;> omega) | skip
    all_goals
      intro atck
      have lin := lineSocket atck
      simp only [Prod.fst,Prod.snd] at lin
      omega

/-- Exact actual-board Black menu; no clipping to a search window. -/
theorem mergedQueenFollowMenu {n : ℕ} {x y : ℤ} {z : ℤ × ℤ}
    (hx : 2≤x) (hy : 3≤y) (hiX : x+2<(n:ℤ)) (hiY : y+3<(n:ℤ)) :
    BMove n (x+1,y+1) (x-1,y-3) (x,y-1) z ↔ z=(x+1,y-2) := by
  rcases z with ⟨u,v⟩
  constructor
  · intro bm
    have step := bm.2.1
    simp only [KAdj,ne_eq,Prod.ext_iff,Prod.fst,Prod.snd,abs_le] at step
    have cases : (u=x-1 ∧ v=y-2) ∨ (u=x-1 ∧ v=y-1) ∨ (u=x-1 ∧ v=y) ∨ (u=x ∧ v=y-2) ∨ (u=x ∧ v=y) ∨ (u=x+1 ∧ v=y-2) ∨ (u=x+1 ∧ v=y-1) ∨ (u=x+1 ∧ v=y) := by omega
    rcases cases with ⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩
    · exfalso
      rcases bm.2.2.2.2 with cap|miss
      · simp [Prod.ext_iff] at cap <;> omega
      · apply miss
        rw [ex,ey]
        refine ⟨(0,1),by decide,1,by decide,?_,?_⟩
        · simp [Prod.ext_iff] <;> omega
        · intro j hj hl block
          simp [Prod.ext_iff] at block <;> omega
    · exfalso
      rcases bm.2.2.2.2 with cap|miss
      · simp [Prod.ext_iff] at cap <;> omega
      · apply miss
        rw [ex,ey]
        refine ⟨(0,1),by decide,2,by decide,?_,?_⟩
        · simp [Prod.ext_iff] <;> omega
        · intro j hj hl block
          simp [Prod.ext_iff] at block <;> omega
    · exfalso
      rcases bm.2.2.2.2 with cap|miss
      · simp [Prod.ext_iff] at cap <;> omega
      · apply miss
        rw [ex,ey]
        refine ⟨(0,1),by decide,3,by decide,?_,?_⟩
        · simp [Prod.ext_iff] <;> omega
        · intro j hj hl block
          simp [Prod.ext_iff] at block <;> omega
    · exfalso
      rcases bm.2.2.2.2 with cap|miss
      · simp [Prod.ext_iff] at cap <;> omega
      · apply miss
        rw [ex,ey]
        refine ⟨(1,1),by decide,1,by decide,?_,?_⟩
        · simp [Prod.ext_iff] <;> omega
        · intro j hj hl block
          simp [Prod.ext_iff] at block <;> omega
    · exact False.elim (bm.2.2.2.1 (by simp [KAdj,Prod.ext_iff,abs_le];omega))
    · rw [ex,ey] <;> exact rfl
    · exfalso
      rcases bm.2.2.2.2 with cap|miss
      · simp [Prod.ext_iff] at cap <;> omega
      · apply miss
        rw [ex,ey]
        refine ⟨(1,1),by decide,2,by decide,?_,?_⟩
        · simp [Prod.ext_iff] <;> omega
        · intro j hj hl block
          simp [Prod.ext_iff] at block <;> omega
    · exact False.elim (bm.2.2.2.1 (by simp [KAdj,Prod.ext_iff,abs_le];omega))
  · intro h
    rw [h] <;>
      refine ⟨?_,?_,?_,?_,Or.inr ?_⟩
    all_goals first | (simp [OnBoard,KAdj,Prod.ext_iff,abs_le] <;> omega) | skip
    all_goals
      intro atck
      have lin := lineSocket atck
      simp only [Prod.fst,Prod.snd] at lin
      omega

/-- Exact actual-board Black menu; no clipping to a search window. -/
theorem guardedQueenPivotMenu {n : ℕ} {x y : ℤ} {z : ℤ × ℤ}
    (hx : 2≤x) (hy : 3≤y) (hiX : x+2<(n:ℤ)) (hiY : y+3<(n:ℤ)) :
    BMove n (x+1,y+2) (x+1,y+1) (x,y) z ↔ z=(x-1,y) ∨ z=(x,y-1) := by
  rcases z with ⟨u,v⟩
  constructor
  · intro bm
    have step := bm.2.1
    simp only [KAdj,ne_eq,Prod.ext_iff,Prod.fst,Prod.snd,abs_le] at step
    have cases : (u=x-1 ∧ v=y-1) ∨ (u=x-1 ∧ v=y) ∨ (u=x-1 ∧ v=y+1) ∨ (u=x ∧ v=y-1) ∨ (u=x ∧ v=y+1) ∨ (u=x+1 ∧ v=y-1) ∨ (u=x+1 ∧ v=y) ∨ (u=x+1 ∧ v=y+1) := by omega
    rcases cases with ⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩
    · exfalso
      rcases bm.2.2.2.2 with cap|miss
      · simp [Prod.ext_iff] at cap <;> omega
      · apply miss
        rw [ex,ey]
        refine ⟨(-1,-1),by decide,2,by decide,?_,?_⟩
        · simp [Prod.ext_iff] <;> omega
        · intro j hj hl block
          simp [Prod.ext_iff] at block <;> omega
    · rw [ex,ey] <;> exact Or.inl rfl
    · exfalso
      rcases bm.2.2.2.2 with cap|miss
      · simp [Prod.ext_iff] at cap <;> omega
      · apply miss
        rw [ex,ey]
        refine ⟨(-1,0),by decide,2,by decide,?_,?_⟩
        · simp [Prod.ext_iff] <;> omega
        · intro j hj hl block
          simp [Prod.ext_iff] at block <;> omega
    · rw [ex,ey] <;> exact Or.inr (rfl)
    · exact False.elim (bm.2.2.2.1 (by simp [KAdj,Prod.ext_iff,abs_le];omega))
    · exfalso
      rcases bm.2.2.2.2 with cap|miss
      · simp [Prod.ext_iff] at cap <;> omega
      · apply miss
        rw [ex,ey]
        refine ⟨(0,-1),by decide,2,by decide,?_,?_⟩
        · simp [Prod.ext_iff] <;> omega
        · intro j hj hl block
          simp [Prod.ext_iff] at block <;> omega
    · exfalso
      rcases bm.2.2.2.2 with cap|miss
      · simp [Prod.ext_iff] at cap <;> omega
      · apply miss
        rw [ex,ey]
        refine ⟨(0,-1),by decide,1,by decide,?_,?_⟩
        · simp [Prod.ext_iff] <;> omega
        · intro j hj hl block
          simp [Prod.ext_iff] at block <;> omega
    · exact False.elim (bm.2.2.2.1 (by simp [KAdj,Prod.ext_iff,abs_le];omega))
  · intro h
    rcases h with e|e <;> rw [e] <;>
      refine ⟨?_,?_,?_,?_,Or.inr ?_⟩
    all_goals first | (simp [OnBoard,KAdj,Prod.ext_iff,abs_le] <;> omega) | skip
    all_goals
      intro atck
      have lin := lineSocket atck
      simp only [Prod.fst,Prod.snd] at lin
      omega

/-- The merged queen slide gives a paid credit-three socket after
the downward reply, provided that the independent horizontal reply
can also be paid. The same coordinates cover the transposed west route. -/
theorem mergedQueenSocket {n k : ℕ} {x y : ℤ}
    (hx : 2≤x) (hy : 3≤y) (hiX : x+2<(n:ℤ)) (hiY : y+3<(n:ℤ))
    (held : Win n (k+1) (x+1,y+2) (x-1,y-3) (x+1,y))
    (paid : Win n k (x+1,y+1) (x-1,y-3) (x+1,y-2)) :
    Win n (k+2) (x+1,y+2) (x-1,y+3) (x,y) := by
  have w : WMove n (x+1,y+2) (x-1,y+3) (x,y) (x+1,y+2) (x-1,y-3) := by
    refine Or.inr ⟨rfl,?_,?_,?_,?_⟩
    · simp [OnBoard] <;> omega
    · simp [Prod.ext_iff] <;> omega
    · simp [Prod.ext_iff] <;> omega
    · refine ⟨(0,-1),by decide,6,by decide,?_,?_⟩
      · simp [Prod.ext_iff] <;> omega
      · intro j hj hl b
        rcases b with b|b <;> simp [Prod.ext_iff] at b <;> omega
  have f₀ := (mergedQueenMainMenu (z:=(x,y-1)) hx hy hiX hiY).mpr (Or.inl rfl)
  refine ⟨_,_,w,Or.inr ⟨_,f₀⟩,?_⟩
  intro z m
  rcases (mergedQueenMainMenu hx hy hiX hiY).mp m with rfl|rfl
  · refine ⟨by simp [Prod.ext_iff] <;> omega,?_⟩
    have k1 : WMove n (x+1,y+2) (x-1,y-3) (x,y-1) (x+1,y+1) (x-1,y-3) := by
      refine Or.inl ⟨rfl,?_,?_,?_,?_,?_⟩ <;>
        simp [OnBoard,KAdj,Prod.ext_iff,abs_le] <;> omega
    have f := (mergedQueenFollowMenu (z:=(x+1,y-2)) hx hy hiX hiY).mpr rfl
    refine ⟨_,_,k1,Or.inr ⟨_,f⟩,?_⟩
    intro w1 fm
    have same := (mergedQueenFollowMenu hx hy hiX hiY).mp fm
    rw [same]
    exact ⟨by simp [Prod.ext_iff] <;> omega,paid⟩
  · exact ⟨by simp [Prod.ext_iff] <;> omega,held⟩

/-- Alternative: the guarded diagonal queen gives the known true-south
receiver at unchanged budget, or an actual smaller-west-gap socket. -/
theorem guardedQueenPivot {n k : ℕ} {x y : ℤ}
    (hx : 2≤x) (hy : 3≤y) (hiX : x+2<(n:ℤ)) (hiY : y+3<(n:ℤ))
    (west : Win n k (x+1,y+2) (x+1,y+1) (x-1,y))
    (south : Win n k (x+1,y+2) (x+1,y+1) (x,y-1)) :
    Win n (k+1) (x+1,y+2) (x-1,y+3) (x,y) := by
  have w : WMove n (x+1,y+2) (x-1,y+3) (x,y) (x+1,y+2) (x+1,y+1) := by
    refine Or.inr ⟨rfl,?_,?_,?_,?_⟩
    · simp [OnBoard] <;> omega
    · simp [Prod.ext_iff] <;> omega
    · simp [Prod.ext_iff] <;> omega
    · refine ⟨(1,-1),by decide,2,by decide,?_,?_⟩
      · simp [Prod.ext_iff] <;> omega
      · intro j hj hl b
        rcases b with b|b <;> simp [Prod.ext_iff] at b <;> omega
  have f := (guardedQueenPivotMenu (z:=(x-1,y)) hx hy hiX hiY).mpr (Or.inl rfl)
  refine ⟨_,_,w,Or.inr ⟨_,f⟩,?_⟩
  intro z m
  rcases (guardedQueenPivotMenu hx hy hiX hiY).mp m with rfl|rfl
  · exact ⟨by simp [Prod.ext_iff] <;> omega,west⟩
  · exact ⟨by simp [Prod.ext_iff] <;> omega,south⟩

theorem sharedUpstreamClock (n : ℕ) (x y : ℤ) :
    2*y+1-2-2*(y-2)=3 ∧
    2*y+1-1-2*y=0 ∧
    2*y+1-1-2*(y-1)=2 ∧
    (x+1)-(y-2)=x-y+3 ∧ (n:ℤ)-1-(x+1)-(y-2)=(n:ℤ)-1-x-y+1 ∧
    (x-1)-y=x-y-1 ∧ (n:ℤ)-1-(x-1)-y=(n:ℤ)-1-x-y+1 := by omega

#print axioms mergedQueenMainMenu
#print axioms mergedQueenFollowMenu
#print axioms guardedQueenPivotMenu
#print axioms mergedQueenSocket
#print axioms guardedQueenPivot
#print axioms sharedUpstreamClock
end OMA.S_oeis_a225551.WindowsSol

