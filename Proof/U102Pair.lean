import U102Roof

namespace OMA.S_oeis_a225551.SolUpper102
open KnightRun SolUpper91 SolUpper100
open EdgeBridge (After)
set_option maxHeartbeats 9500000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

local macro "pairGeo102" : tactic =>
  `(tactic| (simp [se100,OnBoard,KAdj,abs_le,Prod.ext_iff] at * <;> omega))

/-- In the small-side exit the lower bound on the arriving white
file pins it to d+3. There is no family of arbitrary king offsets. -/
def narrowCorner102 (n : ℕ) (d : ℤ) : Prop :=
  ∀ x y : ℤ, d-2≤x → x<d → 0≤y → y≤d → x+y≠2*d-2 →
    Win n (14+d).toNat (d+3,d+2) (d-3,d+1) (x,y)

/-- Launch through the true West side. This is not obtained by moving
the original queen through a false centre symmetry. -/
theorem westRimToRoof102 {n : ℕ} {s d x y : ℤ}
    (size : 15≤s ∧ 2*s+3≤n) (height : 5≤d ∧ d≤s-2)
    (start : 1≤x ∧ x≤d ∧ d-1≤y ∧ y≤s-1)
    (book : westDockSpec100 n d) (corner : narrowCorner102 n d) :
    Win n (2*s-1).toNat (s,s+1) (s+4,s) (x,y) := by
  let L : ℕ := (s-d-2).toNat
  let pay : ℕ := (s+d).toNat
  have wall : 0≤d-3 ∧ d-3+3<n ∧ 3≤d+1 ∧ d+1<n := by omega
  have endgame : roofReceiver102 n pay d (d-3) (2*s-d-2) d := by
    intro i f g wide lo trail cap band
    by_cases far : d≤f
    · have fit : Room91 n f ⟨-4,8,14⟩ := by simp [Room91];omega
      rw [max_eq_left (by omega)] at cap
      have p := resetRoof102 (k:=(s+d-1).toNat) (i:=i) (d:=d) (u:=d-3) (x:=f) (y:=g)
        (by omega) fit (by omega) band (by omega) book
      have eq : (s+d-1).toNat+1=pay := by dsimp [pay];omega
      simpa only [eq] using p
    · have iw : i=d+3 := by rw [max_eq_right (by omega)] at cap;omega
      rw [iw]
      exact liftBudget (corner f g (by pairGeo102) (by omega) (by pairGeo102)
        (by pairGeo102) (by pairGeo102)) (by dsimp [pay];omega)
  have q : WMove n (s+1,s) (s,s+4) (y,x) (s+1,s) (d-3,d+1) := by
    right
    refine ⟨rfl,by pairGeo102,by pairGeo102,by pairGeo102,
      (-1,-1),by decide,(s-d+3).toNat,by omega,by pairGeo102,?_⟩
    intro j lo hi
    pairGeo102
  have ordered : After n (pay+L) (s+1,s) (d-3,d+1) (y,x) := by
    apply startRoof102 wall (by omega) (by omega) (by pairGeo102)
    intro f g step new
    have level : d+2+(L:ℤ)=s := by dsimp [L];omega
    have lower : d+3+(L:ℤ)≤s+1 := by dsimp [L];omega
    have cap : s+1≤max (f+3) (d+3+(L:ℤ)) :=
      le_trans (by omega) (le_max_right ..)
    have p := trackRoof102 wall endgame L (i:=s+1) (x:=f) (y:=g)
      (by rw [level];pairGeo102) (by dsimp [L];pairGeo102) (by pairGeo102) lower cap new
    simpa only [level] using p
  have p : Win n (2*s-1).toNat (s+1,s) (s,s+4) (y,x) := by
    rw [show (2*s-1).toNat=pay+L+1 by dsimp [pay,L];omega]
    exact ⟨_,_,q,ordered⟩
  simpa [Prod.swap] using swapWin p

/-- Launch from the right rim and reflect files, keeping the true
rank-zero edge. The same receiver here has one less white tempo.
The left auxiliary corner is behind the fixed queen, hence unreachable. -/
theorem rightRimToRoof102 {n : ℕ} {s d y : ℤ}
    (size : 15≤s ∧ 2*s+3≤n) (height : 5≤d ∧ d≤s-2)
    (seat : 1≤y ∧ y≤d) (book : westDockSpec100 n d) :
    Win n (2*s-1).toNat (s,s+1) (s+4,s) (s+3,y) := by
  let p : ℤ := (n:ℤ)-(2*s+3)
  let L : ℕ := (s-d-1).toNat
  let pay : ℕ := (s+d-1).toNat
  have spare : 0≤p := by dsimp [p];omega
  have eq : (n:ℤ)=p+2*s+3 := by dsimp [p];omega
  have wall : 0≤p+d-1 ∧ p+d-1+3<n ∧ 3≤d+1 ∧ d+1<n := by omega
  have endgame : roofReceiver102 n pay d (p+d-1) (p+2*s-d-1) (p+d) := by
    intro i f g wide lo trail cap band
    have left : p+d≤f := by pairGeo102
    rw [max_eq_left (by omega)] at cap
    have fit : Room91 n f ⟨-4,8,14⟩ := by simp [Room91];omega
    have r := resetRoof102 (k:=(s+d-2).toNat) (i:=i) (d:=d) (u:=p+d-1) (x:=f) (y:=g)
      (by omega) fit (by omega) band (by omega) book
    have e : (s+d-2).toNat+1=pay := by dsimp [pay];omega
    simpa only [e] using r
  have q : WMove n (p+s+2,s+1) (p+s-2,s) (p+s-1,y)
      (p+s+2,s+1) (p+d-1,d+1) := by
    right
    refine ⟨rfl,by pairGeo102,by pairGeo102,by pairGeo102,(-1,-1),by decide,
      L,by dsimp [L];omega,by dsimp [L];pairGeo102,?_⟩
    intro j lo hi
    dsimp [L] at hi
    pairGeo102
  have ordered : After n (pay+L) (p+s+2,s+1) (p+d-1,d+1) (p+s-1,y) := by
    apply startRoof102 wall (by omega) (by omega) (by pairGeo102)
    intro f g step new
    have level : d+2+(L:ℤ)=s+1 := by dsimp [L];omega
    have lower : p+d+3+(L:ℤ)≤p+s+2 := by dsimp [L];omega
    have cap : p+s+2≤max (f+3) (p+d+3+(L:ℤ)) := le_trans (by omega) (le_max_right ..)
    have r := trackRoof102 wall endgame L (i:=p+s+2) (x:=f) (y:=g)
      (by rw [level];pairGeo102) (by dsimp [L];pairGeo102) (by pairGeo102) lower cap new
    simpa only [level] using r
  have result : Win n (2*s-1).toNat (p+s+2,s+1) (p+s-2,s) (p+s-1,y) := by
    rw [show (2*s-1).toNat=pay+L+1 by dsimp [pay,L];omega]
    exact ⟨_,_,q,ordered⟩
  have r := DeepArrival.FileMirror.rotateWin result
  convert r using 1 <;> (try simp [DeepArrival.FileMirror.rot,Prod.ext_iff]) <;> omega

#print axioms westRimToRoof102
#print axioms rightRimToRoof102
end OMA.S_oeis_a225551.SolUpper102

