import U100Parallel

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolUpper91
open EdgeBridge (After tr)
set_option maxHeartbeats 8000000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

local macro "trackGeo100" : tactic =>
  `(tactic| (simp [se100,OnBoard,KAdj,abs_le,Prod.ext_iff] at * <;> omega))

/-- If Black ran all the way toward the other wall while being tracked,
he is already inside a bounded true corner. This is a separate receiver. -/
def westCornerSpec100 (n : ℕ) (d : ℤ) : Prop :=
  ∀ i x y : ℤ, d-2≤x → x<d → x-1≤i → i≤d+3 → 0≤y → y≤d → x+y≠2*d-2 →
    Win n (14+d).toNat (i,d+2) (d-3,d+1) (x,y)

theorem pressOrCorner100 {i x f d : ℤ} {l : ℕ}
    (lo : x-1≤i) (cap : i≤max (x+3) (d+3+(l:ℤ)+1)) (step : x-1≤f ∧ f≤x+1) :
    i-1≤pressFile100 i x ∧ pressFile100 i x≤i+1 ∧
    min i x≤pressFile100 i x ∧ pressFile100 i x≤max i x ∧
    f-1≤pressFile100 i x ∧ pressFile100 i x≤max (f+3) (d+3+(l:ℤ)) := by
  by_cases hi : i≤x+3
  · have p := pressBounds100 (i:=i) (x:=x) (by omega)
    exact ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,by omega,le_trans (by omega) (le_max_left ..)⟩
  · have hp : pressFile100 i x=i-1 := by
      rw [pressFile100, min_eq_right (by omega), max_eq_left (by omega)]
    have old : i≤d+3+(l:ℤ)+1 := by
      simp only [max_def] at cap
      split at cap <;> omega
    have hm : min i x=x := min_eq_right (by omega)
    have hx : max i x=i := max_eq_left (by omega)
    simp only [hp,hm,hx]
    exact ⟨le_rfl,by omega,by omega,by omega,by omega,le_trans (by omega) (le_max_right ..)⟩

/-- The king does not have to have caught Black when it reaches the
receiver height. Failure to catch Black is itself a genuine corner exit. -/
theorem westTrack100 {n : ℕ} {s d : ℤ}
    (size : 14≤s ∧ 2*s+3≤n) (levels : 4≤d ∧ d≤s-2) (book : westDockSpec100 n d)
    (corner : westCornerSpec100 n d)
    (steps : ℕ) {i x y : ℤ}
    (on : OnBoard n (i,d+2+(steps:ℤ)))
    (roomx : x≤2*s-d-2-(steps:ℤ))
    (off : x-1≤i) (cap : i≤max (x+3) (d+3+(steps:ℤ)))
    (band : se100 n (d-3) (d+1) x y) :
    Win n ((s+d).toNat+steps) (i,d+2+(steps:ℤ)) (d-3,d+1) (x,y) := by
  induction steps generalizing i x y with
  | zero =>
    simp only [Nat.cast_zero,add_zero,sub_zero] at roomx cap ⊢
    by_cases side : d≤x
    · rw [max_eq_left (by omega)] at cap
      exact dockClock100 size levels book ⟨side,roomx⟩ (by omega) band
    · rw [max_eq_right (by omega)] at cap
      exact liftBudget (corner i x y (by trackGeo100) (by omega) off cap
        (by trackGeo100) (by trackGeo100) (by trackGeo100)) (by omega)
  | succ L ih =>
    let j : ℤ := pressFile100 i x
    have press (F : ℤ) (step : x-1≤F ∧ F≤x+1) :
        i-1≤j ∧ j≤i+1 ∧ min i x≤j ∧ j≤max i x ∧
        F-1≤j ∧ j≤max (F+3) (d+3+(L:ℤ)) :=
      pressOrCorner100 (l:=L) off (by omega) step
    have ax := press x ⟨by omega,by omega⟩
    have side : 0≤j ∧ j<n := by
      simp [OnBoard,se100] at on band
      have low : 0≤min i x := le_min on.1 band.1.1
      have high : max i x<n := max_lt on.2.1 band.1.2.1
      omega
    have nj : OnBoard n (j,d+2+(L:ℤ)) := by trackGeo100
    have wm : WMove n (i,d+2+((L+1:ℕ):ℤ)) (d-3,d+1) (x,y)
        (j,d+2+(L:ℤ)) (d-3,d+1) := by
      left
      trackGeo100
    have above : d+1<d+2+(L:ℤ) := by omega
    obtain ⟨f,g,alive⟩ := seLive100 (by omega) band
    refine ⟨_,_,wm,Or.inr ⟨(f,g),(seReplies100 above band).2 alive⟩,?_⟩
    rintro ⟨F,G⟩ m
    obtain ⟨ad,nb⟩ := (seReplies100 above band).1 m
    have good := press F (by trackGeo100)
    exact ⟨by trackGeo100, ih nj (by trackGeo100) good.2.2.2.2.1 good.2.2.2.2.2 nb⟩

/-- The same White choice now covers a whole growing column of interior
Black starting positions, not just its highest rank. -/
theorem westStripeIf100 {n : ℕ} {s d y : ℤ}
    (size : 14≤s ∧ 2*s+3≤n) (levels : 4≤d ∧ d≤s-2)
    (byy : d-1≤y ∧ y≤s-1) (book : westDockSpec100 n d) (corner : westCornerSpec100 n d) :
    Win n (2*s-1).toNat (s,s+1) (s+4,s) (d,y) := by
  let L : ℕ := (s-d-2).toNat
  have q : WMove n (s+1,s) (s,s+4) (y,d) (s+1,s) (d-3,d+1) := by
    right
    refine ⟨rfl,by trackGeo100,by trackGeo100,by trackGeo100,
      (-1,-1),by decide,(s-d+3).toNat,by omega,?_,?_⟩
    · simp [Prod.ext_iff];omega
    · intro j lo hi
      trackGeo100
  have start : se100 n (d-3) (d+1) y d := by trackGeo100
  have above : d+1<s := by omega
  obtain ⟨f,g,alive⟩ := seLive100 (by omega) start
  have time : (2*s-1).toNat=((s+d).toNat+L)+1 := by dsimp [L];omega
  have rotated : Win n (2*s-1).toNat (s+1,s) (s,s+4) (y,d) := by
    rw [time]
    refine ⟨_,_,q,Or.inr ⟨(f,g),(seReplies100 above start).2 alive⟩,?_⟩
    rintro ⟨F,G⟩ m
    obtain ⟨adj,band⟩ := (seReplies100 above start).1 m
    refine ⟨by trackGeo100,?_⟩
    have mid : d+2+(L:ℤ)=s := by dsimp [L];omega
    have cap : s+1≤max (F+3) (d+3+(L:ℤ)) :=
      le_trans (by omega) (le_max_right ..)
    have progress := westTrack100 size levels book corner L (i:=s+1) (x:=F) (y:=G)
      (by rw [mid];trackGeo100) (by dsimp [L];trackGeo100) (by trackGeo100) cap band
    simpa only [mid] using progress
  simpa [Prod.swap] using swapWin rotated

#print axioms pressOrCorner100
#print axioms westTrack100
#print axioms westStripeIf100
end OMA.S_oeis_a225551.SolUpper100

