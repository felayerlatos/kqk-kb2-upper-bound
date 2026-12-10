import ModerateData
import NearWestStrip

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper110
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

def selectedCross (w : P) (p : ℤ) (same : Bool) : CrossPlan :=
  let row := moderateRows.find? (fun (r : P × ℤ × Bool × CrossPlan) =>
    decide (r.1=w ∧ r.2.1=p ∧ r.2.2.1=same))
  (row.map fun r=>r.2.2.2).getD (.hold (.leaf false SolUpper111.NAxis111))

def moderateChecked : Bool :=
  ([-4,-3,-2,-1,0,1,2,3,4] : List ℤ).all fun j =>
    ([3,4] : List ℤ).all fun g =>
      ([-3,-2,-1] : List ℤ).all fun p =>
        ([false,true] : List Bool).all fun same =>
          decide (same=true ∧ p=-2) ||
            crossCheck (j,g+2+p) p same (selectedCross (j,g+2+p) p same)

theorem moderatePacked : moderateChecked=true := by native_decide

theorem moderateCrossOK {w : P} {p : ℤ} {same : Bool}
    (wx : -4≤w.1 ∧ w.1≤4) (h : 3≤w.2-2-p ∧ w.2-2-p≤4)
    (py : -3≤p ∧ p≤-1) (skip : ¬(same=true ∧ p=-2)) :
    crossCheck w p same (selectedCross w p same)=true := by
  obtain ⟨j,g⟩ := w
  have JJ : j∈([-4,-3,-2,-1,0,1,2,3,4]:List ℤ) := by simp at wx ⊢;omega
  have GG : g-2-p∈([3,4]:List ℤ) := by simp at h ⊢;omega
  have PP : p∈([-3,-2,-1]:List ℤ) := by simp;omega
  have BB : same∈([false,true]:List Bool) := by cases same <;> decide
  have chk := moderatePacked
  unfold moderateChecked at chk
  have v := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp chk j JJ) (g-2-p) GG) p PP) same BB
  have eq : g-2-p+2+p=g := by omega
  simpa only [eq,decide_eq_false_iff_not.mpr skip,Bool.false_or] using v

/-- Move along the original queen file to two ranks above Black.
The starting rank may be arbitrarily far away. -/
theorem modVerticalMove {n : ℕ} {x y j g c e : ℤ} (room : modRoom n 4 x y)
    (g0 : 3≤g) (e0 : e≤-1) (neq : e≠-2) (col : 0≤x+c ∧ x+c<n) :
    WMove n (shift110 x y (j,g)) (shift110 x y (c,e)) (shift110 x y zero110)
      (shift110 x y (j,g)) (shift110 x y (c,-2)) := by
  simp only [modRoom] at room
  right
  refine ⟨rfl,by simp [OnBoard,shift110];omega,?_,?_,?_⟩
  · intro e
    have r := congrArg Prod.snd (shiftInj110.mp e)
    dsimp at r
    omega
  · intro e
    have r := congrArg Prod.snd (shiftInj110.mp e)
    simp [zero110] at r
  · by_cases up : e < -2
    · refine ⟨(0,1),by decide,(-2-e).toNat,by omega,?_,?_⟩
      · simp [shift110,Prod.ext_iff] <;> omega
      · intro k kl kh
        simp [shift110,zero110,Prod.ext_iff]
        omega
    · refine ⟨(0,-1),by decide,(e+2).toNat,by omega,?_,?_⟩
      · simp [shift110,Prod.ext_iff] <;> omega
      · intro k kl kh
        simp [shift110,zero110,Prod.ext_iff]
        omega

/-- One exact vertical relay plus a two-direction horizontal handoff
to the existing North proof. All plans are finite after the first
long slide, but both starting queen offsets may grow arbitrarily. -/
theorem moderateRelay {n k : ℕ} {x y j g c e : ℤ}
    (room : modRoom n 4 x y)
    (jx : |j|≤3) (gy : 3≤g ∧ g≤4) (cx : 1≤c) (ey : e≤-1) (diag : c≠-e)
    (col : x+c<n) (cap : k≤n-3) (cash : 2*y+12≤(k:ℤ)) :
    Win n k (shift110 x y (j,g)) (shift110 x y (c,e)) (shift110 x y zero110) := by
  have rm := room
  simp only [modRoom] at rm
  have xg := abs_le.mp jx
  by_cases e2 : e=-2
  · subst e
    have imp : ¬(decide (c=2)=true ∧ (-2:ℤ)=-2) := by simp [decide_eq_true_eq];omega
    have check := moderateCrossOK (w:=(j,g)) (p:=-2) (by dsimp;omega)
      (by dsimp;omega) (by omega) imp
    exact crossSound (by simp [modRoom];omega) cx (by dsimp;omega) (by omega) (by omega) cap (by omega) check
  let w := shift110 x y (j,g)
  let v := shift110 x y (c,-2)
  let b := shift110 x y zero110
  have B : (x,y)=b := by simp [b,shift110,zero110]
  have bo : OnBoard n b := by simp [OnBoard,b,shift110,zero110];omega
  have vo : OnBoard n v := by simp [OnBoard,v,shift110];omega
  have left : b.1<v.1 := by simp [b,v,shift110,zero110];omega
  have vertical : v.2<b.2 := by simp [b,v,shift110,zero110]
  have notCapture : ¬KAdj b v := by simp [b,v,shift110,zero110,KAdj,abs_le]
  have closeKing : b.2+3≤w.2 := by simp [b,w,shift110,zero110];omega
  cases k with
  | zero => omega
  | succ k =>
    have step := modVerticalMove (j:=j) room gy.1 ey e2 (by omega : 0≤x+c ∧ x+c<n)
    refine ⟨w,v,step,Or.inr (stripLiveNW bo vo left vertical ?_ closeKing),?_⟩
    · simp [b,shift110,zero110];omega
    · intro f fm
      obtain ⟨no,after⟩ := stripBlackNW (w:=w) left vertical (by omega) notCapture fm
      refine ⟨no,?_⟩
      obtain ⟨d,rfl⟩ := unshift110 x y f
      have near := fm.2.1
      simp only [KAdj,abs_le,b,shift110,zero110,Prod.fst,Prod.snd] at near
      have x1 : -1≤d.1 ∧ d.1≤1 ∧ -1≤d.2 ∧ d.2≤1 := by omega
      let p := (-2:ℤ)-d.2
      let a := c-d.1
      let u := minus110 (j,g) d
      have A : 1≤a := by
        simp only [stripNW,shift110,v,Prod.snd,Prod.fst] at after
        dsimp [a];omega
      have H : -3≤p ∧ p≤-1 := by dsimp [p];omega
      have weak : -4≤u.1 ∧ u.1≤4 := by dsimp [u,minus110];omega
      have ly : 2≤u.2 := by dsimp [u,minus110];omega
      have gy' : 3≤u.2-2-p ∧ u.2-2-p≤4 := by dsimp [u,minus110,p];omega
      have exclude : ¬(decide (a=2)=true ∧ p=-2) := by
        simp only [decide_eq_true_eq]
        intro ⟨rel,QY⟩
        simp only [stripNW,shift110,v,Prod.snd,Prod.fst] at after
        dsimp [a] at rel
        dsimp [p] at QY
        omega
      have R : modRoom n 3 (x+d.1) (y+d.2) := by simp only [modRoom];omega
      have c0 := moderateCrossOK weak gy' H exclude
      have v0 := crossSound (k:=k) R A ly H (by omega) (by omega)
        (by dsimp [p];omega) c0
      have Q0 : (a,p)=minus110 (c,-2) d := rfl
      rw [Q0] at v0
      change Win n k (shift110 (x+d.1) (y+d.2) (minus110 (j,g) d))
        (shift110 (x+d.1) (y+d.2) (minus110 (c,-2) d))
        (shift110 (x+d.1) (y+d.2) zero110) at v0
      rw [linkShift110,linkShift110] at v0
      convert v0 using 1 <;> simp [w,v,shift110,zero110]

#print axioms moderatePacked
#print axioms moderateRelay
end OMA.S_oeis_a225551.NearWestTrial
