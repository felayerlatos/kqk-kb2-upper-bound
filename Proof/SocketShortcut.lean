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
theorem socketForcedEastMenu {n : ℕ} {x y : ℤ} {z : ℤ × ℤ}
    (hx : 2≤x) (hy : 1≤y) (hiX : x+2<(n:ℤ)) (hiY : y+3<(n:ℤ)) :
    BMove n (x,y+2) (x-2,y-1) (x,y) z ↔ z=(x+1,y) := by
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
        refine ⟨(1,0),by decide,1,by decide,?_,?_⟩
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
    · exfalso
      rcases bm.2.2.2.2 with cap|miss
      · simp [Prod.ext_iff] at cap <;> omega
      · apply miss
        rw [ex,ey]
        refine ⟨(1,0),by decide,2,by decide,?_,?_⟩
        · simp [Prod.ext_iff] <;> omega
        · intro j hj hl block
          simp [Prod.ext_iff] at block <;> omega
    · exact False.elim (bm.2.2.2.1 (by simp [KAdj,Prod.ext_iff,abs_le];omega))
    · exfalso
      rcases bm.2.2.2.2 with cap|miss
      · simp [Prod.ext_iff] at cap <;> omega
      · apply miss
        rw [ex,ey]
        refine ⟨(1,0),by decide,3,by decide,?_,?_⟩
        · simp [Prod.ext_iff] <;> omega
        · intro j hj hl block
          simp [Prod.ext_iff] at block <;> omega
    · rw [ex,ey] <;> exact rfl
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
theorem socketSavingQueenMenu {n : ℕ} {x y : ℤ} {z : ℤ × ℤ}
    (hx : 2≤x) (hy : 1≤y) (hiX : x+2<(n:ℤ)) (hiY : y+3<(n:ℤ)) :
    BMove n (x,y+2) (x,y+1) (x+1,y) z ↔ z=(x+1,y-1) ∨ z=(x+2,y) := by
  rcases z with ⟨u,v⟩
  constructor
  · intro bm
    have step := bm.2.1
    simp only [KAdj,ne_eq,Prod.ext_iff,Prod.fst,Prod.snd,abs_le] at step
    have cases : (u=x ∧ v=y-1) ∨ (u=x ∧ v=y) ∨ (u=x ∧ v=y+1) ∨ (u=x+1 ∧ v=y-1) ∨ (u=x+1 ∧ v=y+1) ∨ (u=x+2 ∧ v=y-1) ∨ (u=x+2 ∧ v=y) ∨ (u=x+2 ∧ v=y+1) := by omega
    rcases cases with ⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩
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
    · rw [ex,ey] <;> exact Or.inl rfl
    · exact False.elim (bm.2.2.2.1 (by simp [KAdj,Prod.ext_iff,abs_le];omega))
    · exfalso
      rcases bm.2.2.2.2 with cap|miss
      · simp [Prod.ext_iff] at cap <;> omega
      · apply miss
        rw [ex,ey]
        refine ⟨(1,-1),by decide,2,by decide,?_,?_⟩
        · simp [Prod.ext_iff] <;> omega
        · intro j hj hl block
          simp [Prod.ext_iff] at block <;> omega
    · rw [ex,ey] <;> exact Or.inr (rfl)
    · exfalso
      rcases bm.2.2.2.2 with cap|miss
      · simp [Prod.ext_iff] at cap <;> omega
      · apply miss
        rw [ex,ey]
        refine ⟨(1,0),by decide,2,by decide,?_,?_⟩
        · simp [Prod.ext_iff] <;> omega
        · intro j hj hl block
          simp [Prod.ext_iff] at block <;> omega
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
theorem socketEarlySealMenu {n : ℕ} {x y : ℤ} {z : ℤ × ℤ}
    (hx : 2≤x) (hy : 1≤y) (hiX : x+2<(n:ℤ)) (hiY : y+3<(n:ℤ)) :
    BMove n (x,y+3) (x-2,y+1) (x,y) z ↔ z=(x-1,y-1) ∨ z=(x+1,y-1) ∨ z=(x+1,y) := by
  rcases z with ⟨u,v⟩
  constructor
  · intro bm
    have step := bm.2.1
    simp only [KAdj,ne_eq,Prod.ext_iff,Prod.fst,Prod.snd,abs_le] at step
    have cases : (u=x-1 ∧ v=y-1) ∨ (u=x-1 ∧ v=y) ∨ (u=x-1 ∧ v=y+1) ∨ (u=x ∧ v=y-1) ∨ (u=x ∧ v=y+1) ∨ (u=x+1 ∧ v=y-1) ∨ (u=x+1 ∧ v=y) ∨ (u=x+1 ∧ v=y+1) := by omega
    rcases cases with ⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩|⟨ex,ey⟩
    · rw [ex,ey] <;> exact Or.inl rfl
    · exfalso
      rcases bm.2.2.2.2 with cap|miss
      · simp [Prod.ext_iff] at cap <;> omega
      · apply miss
        rw [ex,ey]
        refine ⟨(1,-1),by decide,1,by decide,?_,?_⟩
        · simp [Prod.ext_iff] <;> omega
        · intro j hj hl block
          simp [Prod.ext_iff] at block <;> omega
    · exfalso
      rcases bm.2.2.2.2 with cap|miss
      · simp [Prod.ext_iff] at cap <;> omega
      · apply miss
        rw [ex,ey]
        refine ⟨(1,0),by decide,1,by decide,?_,?_⟩
        · simp [Prod.ext_iff] <;> omega
        · intro j hj hl block
          simp [Prod.ext_iff] at block <;> omega
    · exfalso
      rcases bm.2.2.2.2 with cap|miss
      · simp [Prod.ext_iff] at cap <;> omega
      · apply miss
        rw [ex,ey]
        refine ⟨(1,-1),by decide,2,by decide,?_,?_⟩
        · simp [Prod.ext_iff] <;> omega
        · intro j hj hl block
          simp [Prod.ext_iff] at block <;> omega
    · exfalso
      rcases bm.2.2.2.2 with cap|miss
      · simp [Prod.ext_iff] at cap <;> omega
      · apply miss
        rw [ex,ey]
        refine ⟨(1,0),by decide,2,by decide,?_,?_⟩
        · simp [Prod.ext_iff] <;> omega
        · intro j hj hl block
          simp [Prod.ext_iff] at block <;> omega
    · rw [ex,ey] <;> exact Or.inr (Or.inl rfl)
    · rw [ex,ey] <;> exact Or.inr (Or.inr (rfl))
    · exfalso
      rcases bm.2.2.2.2 with cap|miss
      · simp [Prod.ext_iff] at cap <;> omega
      · apply miss
        rw [ex,ey]
        refine ⟨(1,0),by decide,3,by decide,?_,?_⟩
        · simp [Prod.ext_iff] <;> omega
        · intro j hj hl block
          simp [Prod.ext_iff] at block <;> omega
  · intro h
    rcases h with e|e|e <;> rw [e] <;>
      refine ⟨?_,?_,?_,?_,Or.inr ?_⟩
    all_goals first | (simp [OnBoard,KAdj,Prod.ext_iff,abs_le] <;> omega) | skip
    all_goals
      intro atck
      have lin := lineSocket atck
      simp only [Prod.fst,Prod.snd] at lin
      omega

/-- The second queen move of the old lane can be advanced by one tempo.
The check reuses the old south contract, but exposes a genuinely new
east reply. No assertion is made that the east reply is paid. -/
theorem socketShortcut {n k : ℕ} {x y : ℤ}
    (hx : 2≤x) (hy : 1≤y) (hX : x+2<(n:ℤ)) (hY : y+3<(n:ℤ))
    (south : Win n k (x,y+2) (x,y+1) (x+1,y-1))
    (east : Win n k (x,y+2) (x,y+1) (x+2,y)) :
    Win n (k+2) (x,y+3) (x-2,y-1) (x,y) := by
  have wm1 : WMove n (x,y+3) (x-2,y-1) (x,y) (x,y+2) (x-2,y-1) := by
    refine Or.inl ⟨rfl,?_,?_,?_,?_,?_⟩ <;>
      simp [OnBoard,KAdj,Prod.ext_iff,abs_le] <;> omega
  have e := (socketForcedEastMenu (z:=(x+1,y)) hx hy hX hY).mpr rfl
  refine ⟨_,_,wm1,Or.inr ⟨_,e⟩,?_⟩
  intro f fm
  have menu := (socketForcedEastMenu hx hy hX hY).mp fm
  rw [menu]
  refine ⟨by simp [Prod.ext_iff] <;> omega,?_⟩
  have wm2 : WMove n (x,y+2) (x-2,y-1) (x+1,y) (x,y+2) (x,y+1) := by
    refine Or.inr ⟨rfl,?_,?_,?_,?_⟩
    · simp [OnBoard] <;> omega
    · simp [Prod.ext_iff] <;> omega
    · simp [Prod.ext_iff] <;> omega
    · refine ⟨(1,1),by decide,2,by decide,?_,?_⟩
      · simp [Prod.ext_iff] <;> omega
      · intro j hj hl h
        rcases h with h|h <;> simp [Prod.ext_iff] at h <;> omega
  have survivor := (socketSavingQueenMenu (z:=(x+1,y-1)) hx hy hX hY).mpr (Or.inl rfl)
  refine ⟨_,_,wm2,Or.inr ⟨_,survivor⟩,?_⟩
  intro f fm
  rcases (socketSavingQueenMenu hx hy hX hY).mp fm with rfl|rfl
  · exact ⟨by simp [Prod.ext_iff] <;> omega,south⟩
  · exact ⟨by simp [Prod.ext_iff] <;> omega,east⟩

/-- At the two actual socket rooms, no non-south port whose own edge
credit is nonnegative can be paid within seven White turns. This bounds
available credit, not the game-theoretic value of an axis pivot. -/
theorem socketNonSouthCredit {n : ℕ} {x y dx dy t : ℤ}
    (westRoom : 5≤x-y) (eastRoom : 6≤(n:ℤ)-1-x-y)
    (short : 0≤t ∧ t≤7) (walkX : -t≤dx ∧ dx≤t) (walkY : -t≤dy ∧ dy≤t) :
    2*y+2-t-2*(x+dx)<0 ∧
    2*y+2-t-2*((n:ℤ)-1-(x+dx))<0 ∧
    2*y+2-t-2*((n:ℤ)-1-(y+dy))<0 := by omega

theorem socketTimings (n : ℕ) (x y : ℤ) :
    2*y+2-1-2*y=1 ∧
    2*y+2-2-2*(y-1)=2 ∧
    2*y+2-2-2*y=0 ∧
    (x+1)-(y-1)=x-y+2 ∧ (n:ℤ)-1-(x+1)-(y-1)=(n:ℤ)-1-x-y ∧
    (x+2)-y=x-y+2 ∧ (n:ℤ)-1-(x+2)-y=(n:ℤ)-1-x-y-2 := by omega

#print axioms socketForcedEastMenu
#print axioms socketSavingQueenMenu
#print axioms socketEarlySealMenu
#print axioms socketShortcut
#print axioms socketNonSouthCredit
#print axioms socketTimings
end OMA.S_oeis_a225551.WindowsSol

