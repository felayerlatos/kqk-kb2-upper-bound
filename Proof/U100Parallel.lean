import U100Box

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolUpper91
open EdgeBridge (After tr)
set_option maxHeartbeats 8000000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

local macro "westGeo100" : tactic =>
  `(tactic| (simp [se100,OnBoard,KAdj,abs_le,Prod.ext_iff] at * <;> omega))

def westDockSpec100 (n : ℕ) (d : ℤ) : Prop :=
  ∀ a i y : ℤ, Room91 n a ⟨-4,8,14⟩ → -1≤i ∧ i≤3 → 0≤y ∧ y≤d →
    After n (13+d).toNat (tr a (i,d+2)) (tr a (-2,d+1)) (tr a (0,y))

def pressFile100 (i x : ℤ) : ℤ := max (i-1) (min (i+1) x)

theorem pressBounds100 {i x : ℤ} (offset : -1≤i-x ∧ i-x≤3) :
    i-1≤pressFile100 i x ∧ pressFile100 i x≤i+1 ∧
    min i x≤pressFile100 i x ∧ pressFile100 i x≤max i x ∧
    0≤pressFile100 i x-x ∧ pressFile100 i x-x≤2 := by
  simp [pressFile100, max_def, min_def]
  split <;> split <;> split <;> omega

/-- At the end of the parallel king walk, reset the queen horizontally
above the black king. Only rank zero of its receiver is a true edge. -/
theorem dockClock100 {n : ℕ} {s d i x y : ℤ}
    (size : 14≤s ∧ 2*s+3≤n) (levels : 4≤d ∧ d≤s-2) (book : westDockSpec100 n d)
    (roomx : d≤x ∧ x≤2*s-d-2) (offset : -1≤i-x ∧ i-x≤3)
    (band : se100 n (d-3) (d+1) x y) :
    Win n (s+d).toNat (i,d+2) (d-3,d+1) (x,y) := by
  have room : Room91 n x ⟨-4,8,14⟩ := by simp [Room91];omega
  have wm : WMove n (i,d+2) (d-3,d+1) (x,y) (i,d+2) (x-2,d+1) := by
    right
    refine ⟨rfl,by westGeo100,by westGeo100,by westGeo100,
      (1,0),by decide,(x-d+1).toNat,by omega,?_,?_⟩
    · simp [Prod.ext_iff];omega
    · intro j lo hi
      westGeo100
  have raw := book x (i-x) y room offset (by westGeo100)
  have aft : After n (13+d).toNat (i,d+2) (x-2,d+1) (x,y) := by
    simpa [tr,sub_eq_add_neg] using raw
  rw [show (s+d).toNat=((s+d).toNat-1)+1 by omega]
  refine ⟨_,_,wm,aft.1,?_⟩
  intro f move
  obtain ⟨ne,w⟩ := aft.2 f move
  exact ⟨ne,liftBudget w (by omega)⟩

/-- Every royal step advances toward true West and also tracks the
old black file. Only elapsed White moves are charged. -/
theorem parallelWalk100 {n : ℕ} {s d : ℤ}
    (size : 14≤s ∧ 2*s+3≤n) (levels : 4≤d ∧ d≤s-2) (book : westDockSpec100 n d)
    (steps : ℕ) {i x y : ℤ}
    (on : OnBoard n (i,d+2+(steps:ℤ)))
    (roomx : d+(steps:ℤ)≤x ∧ x≤2*s-d-2-(steps:ℤ))
    (offset : -1≤i-x ∧ i-x≤3) (band : se100 n (d-3) (d+1) x y) :
    Win n ((s+d).toNat+steps) (i,d+2+(steps:ℤ)) (d-3,d+1) (x,y) := by
  induction steps generalizing i x y with
  | zero =>
    simp only [Nat.cast_zero,add_zero,sub_zero] at roomx ⊢
    exact dockClock100 size levels book roomx offset band
  | succ L ih =>
    let j : ℤ := pressFile100 i x
    have ax : i-1≤j ∧ j≤i+1 ∧ min i x≤j ∧ j≤max i x ∧ 0≤j-x ∧ j-x≤2 :=
      pressBounds100 offset
    have side : 0≤j ∧ j<n := by
      simp [OnBoard,se100] at on band
      have low : 0≤min i x := le_min on.1 band.1.1
      have high : max i x<n := max_lt on.2.1 band.1.2.1
      omega
    have nj : OnBoard n (j,d+2+(L:ℤ)) := by westGeo100
    have wm : WMove n (i,d+2+((L+1:ℕ):ℤ)) (d-3,d+1) (x,y)
        (j,d+2+(L:ℤ)) (d-3,d+1) := by
      left
      westGeo100
    have above : d+1<d+2+(L:ℤ) := by omega
    obtain ⟨f,g,alive⟩ := seLive100 (by omega) band
    refine ⟨_,_,wm,Or.inr ⟨(f,g),(seReplies100 above band).2 alive⟩,?_⟩
    rintro ⟨F,G⟩ m
    obtain ⟨ad,nb⟩ := (seReplies100 above band).1 m
    exact ⟨by westGeo100, ih nj (by westGeo100) (by westGeo100) nb⟩

/-- At the top of the old box, one diagonal queen move turns its
left boundary into an attack on true West, and fixes the roof used
throughout the parallel walk. -/
theorem westTopRimIf100 {n : ℕ} {s d : ℤ}
    (size : 14≤s ∧ 2*s+3≤n) (levels : 4≤d ∧ d≤s-2)
    (book : westDockSpec100 n d) :
    Win n (2*s-1).toNat (s,s+1) (s+4,s) (d,s-1) := by
  let L : ℕ := (s-d-2).toNat
  have q : WMove n (s+1,s) (s,s+4) (s-1,d) (s+1,s) (d-3,d+1) := by
    right
    refine ⟨rfl,by westGeo100,by westGeo100,by westGeo100,
      (-1,-1),by decide,(s-d+3).toNat,by omega,?_,?_⟩
    · simp [Prod.ext_iff];omega
    · intro j lo hi
      westGeo100
  have start : se100 n (d-3) (d+1) (s-1) d := by westGeo100
  have above : d+1<s := by omega
  obtain ⟨f,g,alive⟩ := seLive100 (by omega) start
  have time : (2*s-1).toNat=((s+d).toNat+L)+1 := by dsimp [L];omega
  have rotated : Win n (2*s-1).toNat (s+1,s) (s,s+4) (s-1,d) := by
    rw [time]
    refine ⟨_,_,q,Or.inr ⟨(f,g),(seReplies100 above start).2 alive⟩,?_⟩
    rintro ⟨F,G⟩ m
    obtain ⟨adj,band⟩ := (seReplies100 above start).1 m
    refine ⟨by westGeo100,?_⟩
    have mid : d+2+(L:ℤ)=s := by dsimp [L];omega
    have progress := parallelWalk100 size levels book L (i:=s+1) (x:=F) (y:=G)
      (by rw [mid];westGeo100) (by dsimp [L];westGeo100) (by westGeo100) band
    simpa only [mid] using progress
  simpa [Prod.swap] using swapWin rotated

#print axioms pressBounds100
#print axioms dockClock100
#print axioms parallelWalk100
#print axioms westTopRimIf100
end OMA.S_oeis_a225551.SolUpper100

