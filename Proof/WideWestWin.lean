import WideWestBook
import WestRelayWin
import ModerateShift

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper110
open EdgeBridge (atk)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
set_option maxRecDepth 16000

theorem wwHorizontal {n x : ℕ} (large : 36≤n) (hx : x<22) {y p c : ℤ} {w : P}
    (wx : -4≤w.1 ∧ w.1≤4) (g : 3≤w.2-2-p ∧ w.2-2-p≤4)
    (py : -3≤p ∧ p≤-1) (west : 0≤(x:ℤ)+w.1)
    (diag : ¬(c=2 ∧ p=-2)) (north : (x:ℤ)+10≤y) (south : y+x+7<n) :
    Win n (2*x+8) (shift110 x y w) (shift110 x y (c,p)) (shift110 x y zero110) := by
  let a := (w.1+4).toNat
  let b := (w.2-5-p).toNat
  let d := (p+3).toNat
  have wx0 : ((a:ℤ)-4)=w.1 := by dsimp [a];omega
  have wy0 : (b:ℤ)+5+p=w.2 := by dsimp [b];omega
  have W : ((a:ℤ)-4,(b:ℤ)+5+p)=w := by simp [Prod.ext_iff,wx0,wy0]
  have PV : (d:ℤ)-3=p := by dsimp [d];omega
  have wk : 2≤w.2 := by omega
  have aa : a<9 := by dsimp [a];omega
  have bb : b<2 := by dsimp [b];omega
  have dd : d<3 := by dsimp [d];omega
  by_cases same : c=2
  · have E := wwEntryOK hx aa bb dd true
    have G : ¬((x:ℤ)+w.1<0 ∨ (true=true ∧ p=-2)) := by omega
    simp [wwEntry,PV,wx0,wy0,not_lt.mpr west,(show p≠-2 by omega)] at E
    have v := wwLinkWin large (y:=y) E (by simp [zero110];omega) (by simp [zero110];omega)
    simpa only [same] using liftBudget v.2 (by omega : 2*x+7≤2*x+8)
  · have E := wwEntryOK hx aa bb dd false
    have G : ¬((x:ℤ)+w.1<0 ∨ (false=true ∧ p=-2)) := by simp;omega
    simp [wwEntry,PV,wx0,wy0,not_lt.mpr west,Bool.and_eq_true] at E
    have menu (f : P) : f∈menu110 x 1 w (2,p) zero110 ↔
        BMove n (shift110 x y w) (shift110 x y (2,p)) (shift110 x y zero110)
          (shift110 x y f) :=
      verticalMenu (by simp [zero110]) (by simp [zero110];omega)
        (by simp [zero110];omega)
    refine ⟨_,_,wrAcross (by omega) (by omega) (by omega) (by omega) wk py same,?_,?_⟩
    · have chosen := E.1

      rcases chosen with live|bad
      · exact Or.inl (attackShift110.mp live)
      · obtain ⟨z,mem⟩ := List.exists_mem_of_ne_nil _ (by simpa using bad)
        exact Or.inr ⟨shift110 x y z,(menu z).1 mem⟩
    · intro f fm
      obtain ⟨z,rfl⟩ := unshift110 x y f
      have zz := (menu z).2 fm
      have hz := fm.2.1
      simp only [KAdj,abs_le,shift110,zero110,Prod.fst,Prod.snd] at hz
      have e := E.2 z.1 z.2 (by simpa using zz)
      obtain ⟨nc,win⟩ := wwLinkWin large (y:=y) e (by omega) (by omega)
      exact ⟨fun z=>nc (shiftInj110.mp z),win⟩

/-- True-west docking after the same strip chase; the exact black
file decides the receiver, not the initial prefix. -/
theorem wideWestRelay {n : ℕ} (large : 36≤n) {x y j g c e : ℤ}
    (hx : 0≤x ∧ x≤20) (jx : |j|≤3) (gy : 3≤g ∧ g≤4)
    (cx : 1≤c) (ey : e≤-1) (diag : c≠-e) (col : x+c<n)
    (west : 0≤x+j) (north : x+12≤y) (south : y+x+9<n) :
    Win n (2*x.toNat+11) (shift110 x y (j,g)) (shift110 x y (c,e)) (shift110 x y zero110) := by
  have xg := abs_le.mp jx
  by_cases e2 : e=-2
  · subst e
    let X := x.toNat
    have XX : (X:ℤ)=x := by dsimp[X];omega
    have v := wwHorizontal (x:=X) (y:=y) (c:=c) (p:=-2) (w:=(j,g)) large (by dsimp [X];omega)
      (by dsimp;omega) (by dsimp;omega) (by omega) (by rw [XX];exact west)
      (by omega) (by omega) (by omega)
    rw [XX] at v
    refine liftBudget v ?_
    dsimp [X]
    omega
  let w := shift110 x y (j,g)
  let v := shift110 x y (c,-2)
  let b := shift110 x y zero110
  have bo : OnBoard n b := by simp [OnBoard,b,shift110,zero110];omega
  have vo : OnBoard n v := by simp [OnBoard,v,shift110];omega
  have left : b.1<v.1 := by simp [b,v,shift110,zero110];omega
  have vertical : v.2<b.2 := by simp [b,v,shift110,zero110]
  have notCapture : ¬KAdj b v := by simp [b,v,shift110,zero110,KAdj,abs_le]
  have closeKing : b.2+3≤w.2 := by simp [b,w,shift110,zero110];omega
  have step := wrDrop (y:=y) (j:=j) hx.1 (by omega) gy.1 ey e2 col cx (by omega)
  refine ⟨w,v,step,Or.inr (stripLiveNW bo vo left vertical ?_ closeKing),?_⟩
  · simp [b,shift110,zero110];omega
  · intro f fm
    obtain ⟨no,after⟩ := stripBlackNW (w:=w) left vertical (by omega) notCapture fm
    refine ⟨no,?_⟩
    obtain ⟨d,rfl⟩ := unshift110 x y f
    have on := fm.1.1
    simp only [shift110] at on
    have near := fm.2.1
    simp only [KAdj,abs_le,b,shift110,zero110,Prod.fst,Prod.snd] at near
    have x1 : -1≤d.1 ∧ d.1≤1 ∧ -1≤d.2 ∧ d.2≤1 := by omega
    let X := (x+d.1).toNat
    have XX : (X:ℤ)=x+d.1 := by dsimp [X];omega
    let p := (-2:ℤ)-d.2
    let a := c-d.1
    let u := minus110 (j,g) d
    have H : -3≤p ∧ p≤-1 := by dsimp [p];omega
    have weak : -4≤u.1 ∧ u.1≤4 := by dsimp [u,minus110];omega
    have gy' : 3≤u.2-2-p ∧ u.2-2-p≤4 := by dsimp [u,minus110,p];omega
    have exclude : ¬(a=2 ∧ p=-2) := by
      intro ⟨rel,QY⟩
      simp only [stripNW,shift110,v,Prod.snd,Prod.fst] at after
      dsimp [a] at rel
      dsimp [p] at QY
      omega
    have v0 := wwHorizontal (x:=X) (y:=y+d.2) (p:=p) (c:=a) large
      (by dsimp [X];omega) weak gy' H (by rw [XX];dsimp [u,minus110];omega)
      exclude (by omega) (by omega)
    have Q0 : (a,p)=minus110 (c,-2) d := rfl
    rw [XX,Q0] at v0
    change Win n (2*X+8) (shift110 (x+d.1) (y+d.2) (minus110 (j,g) d))
      (shift110 (x+d.1) (y+d.2) (minus110 (c,-2) d))
      (shift110 (x+d.1) (y+d.2) zero110) at v0
    rw [linkShift110,linkShift110] at v0
    have time : 2*X+8 ≤ (2*x.toNat+11)-1 := by dsimp [X];omega
    have w0 := liftBudget v0 time
    convert w0 using 1 <;> simp [w,v,shift110,zero110] <;> omega

#print axioms wwHorizontal
#print axioms wideWestRelay
end OMA.S_oeis_a225551.NearWestTrial
