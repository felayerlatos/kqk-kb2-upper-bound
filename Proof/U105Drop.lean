import U105Walk

namespace OMA.S_oeis_a225551.SolUpper105
open KnightRun Shared SolLower45 SolUpper98 SolUpper100 SolUpper103
open EdgeBridge (After)
set_option maxHeartbeats 7600000

local macro "d105" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine,sw100] at * <;> omega))

/-- A new roof may give check. The old SW invariant may therefore
be used only on the replies, not as a premise about the old king seat. -/
theorem startSw105 {n k : ℕ} {i h u v x y : ℤ}
    (wall : 3≤u ∧ 3≤v ∧ u<n ∧ v<n) (above : v<h)
    (old : OnBoard n (x,y) ∧ x<u ∧ y<v) (separation : x≤u-2 ∨ y≤v-2)
    (rest : ∀ f g, KAdj (x,y) (f,g) → sw100 n u v f g →
      Win n k (i,h) (u,v) (f,g)) :
    After n k (i,h) (u,v) (x,y) := by
  have live : Attacked (i,h) (u,v) (x,y) ∨
      ∃ f : P45, BMove n (i,h) (u,v) (x,y) f := by
    by_cases e : x-y=u-v
    · exact Or.inl (defense_attack_box (by d105) (by d105) (Or.inr (by d105)))
    · have band : sw100 n u v x y := ⟨old.1,old.2.1,old.2.2,e⟩
      obtain ⟨f,g,c⟩ := swLive100 wall band
      exact Or.inr ⟨(f,g),(swReplies100 above band).2 c⟩
  refine ⟨live,?_⟩
  rintro ⟨f,g⟩ bm
  obtain ⟨ob,adj,_,_,safe⟩ := bm
  have neq : (f,g)≠((u,v):P45) := by d105
  have no : ¬DefenseLine (u,v) (f,g) := fun e =>
    (safe.resolve_left neq) (defense_attack_box e neq (Or.inr (by d105)))
  exact ⟨neq,rest f g adj (by d105)⟩

theorem followTwo105 {n k : ℕ} {u v : ℤ}
    (wall : 3≤u ∧ 3≤v ∧ u<n ∧ v<n)
    (receive : ∀ i x y, OnBoard n (i,v+1) → |i-x|≤2 →
      sw100 n u v x y → Win n k (i,v+1) (u,v) (x,y))
    (m : ℕ) {i x y : ℤ} (wo : OnBoard n (i,v+1+(m:ℤ)))
    (near : |i-x|≤2) (band : sw100 n u v x y) :
    Win n (k+m) (i,v+1+(m:ℤ)) (u,v) (x,y) := by
  induction m generalizing i x y with
  | zero =>
    simpa using receive i x y (by simpa using wo) near band
  | succ m ih =>
    let j := pressFile100 i x
    have step : |i-j|≤1 ∧ min i x≤j ∧ j≤max i x ∧ |j-x|≤1 := by
      simp [j,pressFile100,min_def,max_def]
      repeat split
      all_goals (simp [abs_le] at *;omega)
    have b : OnBoard n (x,y) := band.1
    have minj : 0≤min i x := le_min wo.1 b.1
    have maxj : max i x<(n:ℤ) := max_lt wo.2.1 b.2.1
    have jw : OnBoard n (j,v+1+(m:ℤ)) := by d105
    have wm : WMove n (i,v+1+((m+1:ℕ):ℤ)) (u,v) (x,y) (j,v+1+(m:ℤ)) (u,v) := by
      left
      d105
    have above : v<v+1+(m:ℤ) := by omega
    refine ⟨_,_,wm,startSw105 wall above ⟨band.1,band.2.1,band.2.2.1⟩ (by d105) ?_⟩
    intro f g close next
    have near' : |j-f|≤2 := by d105
    exact ih jw near' next

/-- For a genuinely deep North contact, one long queen move plus a
synchronous king chase pays exactly s−v+1, even with check after the slide.
Here v=y+2. The inherited bank at release is s+v−1, not a new budget. -/
theorem dropNorth105 {n : ℕ} {s u i x y : ℤ}
    (wall : 4≤s ∧ 3≤u ∧ u<n ∧ s+1<n)
    (wo : OnBoard n (i,s+1)) (near : |i-x|≤1)
    (band : sw100 n u s x y) (depth : 1≤y ∧ y≤s-3)
    (receive : ∀ j f g, OnBoard n (j,y+3) → |j-f|≤2 →
      sw100 n u (y+2) f g → Win n (s+y+1).toNat (j,y+3) (u,y+2) (f,g)) :
    Win n (2*s).toNat (i,s+1) (u,s) (x,y) := by
  let v : ℤ := y+2
  have roof : 3≤u ∧ 3≤v ∧ u<n ∧ v<n := by dsimp [v];omega
  have queen : WMove n (i,s+1) (u,s) (x,y) (i,s+1) (u,v) := by
    right
    refine ⟨rfl,by dsimp [v];d105,by dsimp [v];d105,by dsimp [v];d105,
      (0,-1),by decide,(s-v).toNat,by dsimp [v];omega,by dsimp [v];d105,?_⟩
    intro j lo hi
    dsimp [v] at *
    d105
  -- The queen turn does not move the king. Charge all s−v king steps.
  let steps : ℕ := (s-v).toNat
  have hsteps : v+1+(steps:ℤ)=s+1 := by dsimp [steps,v];omega
  -- One turn must be charged to the queen, not to the royal descent.
  let bank : ℕ := (s+v-1).toNat
  have after : After n (bank+steps) (i,s+1) (u,v) (x,y) := by
    apply startSw105 roof (by dsimp [v];omega) ⟨band.1,band.2.1,by dsimp [v];omega⟩ (Or.inr (by dsimp [v];omega))
    intro f g adj next
    have shifted : |i-f|≤2 := by d105
    have h : v+1=y+3 := by dsimp [v];omega
    have w := followTwo105 (k:=bank) roof
      (fun j B C w near inside => by
        rw [h] at w ⊢
        rw [show bank=(s+y+1).toNat by dsimp [bank,v];omega]
        exact receive j B C w near inside)
      steps (i:=i) (x:=f) (y:=g) (by rwa [hsteps]) shifted next
    simpa only [hsteps] using w
  rw [show (2*s).toNat=bank+steps+1 by dsimp [bank,steps,v];omega]
  exact ⟨_,_,queen,after⟩

#print axioms startSw105
#print axioms followTwo105
#print axioms dropNorth105
end OMA.S_oeis_a225551.SolUpper105
