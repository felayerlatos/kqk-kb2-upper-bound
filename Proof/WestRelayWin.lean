import WestRelayBook
import ModerateShift

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper110
open EdgeBridge (atk)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
set_option maxRecDepth 16000

theorem wrAcross {n : ℕ} {x y c p : ℤ} {w : P}
    (left : 0≤x) (right0 : x+2<n) (floor : 3≤y) (ceil : y+1<n)
    (wk : 2≤w.2) (below : -3≤p ∧ p≤-1) (moves : c≠2) :
    WMove n (shift110 x y w) (shift110 x y (c,p)) (shift110 x y zero110)
      (shift110 x y w) (shift110 x y (2,p)) := by
  have qb : OnBoard n (shift110 x y (2,p)) := by simp [OnBoard,shift110];omega
  right
  refine ⟨rfl,qb,?_,?_,?_⟩
  · intro e
    have t := congrArg Prod.snd (shiftInj110.mp e)
    dsimp at t
    omega
  · intro e
    have t := congrArg Prod.snd (shiftInj110.mp e)
    simp [zero110] at t
    omega
  · by_cases dir : c<2
    · refine ⟨(1,0),by decide,(2-c).toNat,by omega,?_,?_⟩
      · simp [shift110,Prod.ext_iff] <;> omega
      · intro k lo hi
        simp [shift110,Prod.ext_iff,zero110]
        omega
    · refine ⟨(-1,0),by decide,(c-2).toNat,by omega,?_,?_⟩
      · simp [shift110,Prod.ext_iff] <;> omega
      · intro k lo hi
        simp [shift110,Prod.ext_iff,zero110]
        omega

theorem wrHorizontal {n x : ℕ} (large : 25≤n) (hx : x<12) {y p c : ℤ} {w : P}
    (wx : -4≤w.1 ∧ w.1≤4) (g : 3≤w.2-2-p ∧ w.2-2-p≤4)
    (py : -3≤p ∧ p≤-1) (west : 0≤(x:ℤ)+w.1)
    (diag : ¬(c=2 ∧ p=-2)) (north : 20≤y) (south : y+18<n) :
    Win n 30 (shift110 x y w) (shift110 x y (c,p)) (shift110 x y zero110) := by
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
  · have E := wrEntryOK hx aa bb dd true
    have G : ¬((x:ℤ)+w.1<0 ∨ (true=true ∧ p=-2)) := by omega
    simp [wrEntry,PV,wx0,wy0,not_lt.mpr west,(show p≠-2 by omega)] at E
    have v := wrLinkWin large (y:=y) E (by simp [zero110];omega) (by simp [zero110];omega)
    simpa only [same] using liftBudget v.2 (by decide : 29≤30)
  · have E := wrEntryOK hx aa bb dd false
    have G : ¬((x:ℤ)+w.1<0 ∨ (false=true ∧ p=-2)) := by simp;omega
    simp [wrEntry,PV,wx0,wy0,not_lt.mpr west,Bool.and_eq_true] at E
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
      obtain ⟨nc,win⟩ := wrLinkWin large (y:=y) e (by omega) (by omega)
      exact ⟨fun z=>nc (shiftInj110.mp z),win⟩

theorem wrDrop {n : ℕ} {x y j g c e : ℤ}
    (x0 : 0≤x) (yr : 2≤y) (g0 : 3≤g) (e0 : e≤-1) (ne : e≠-2)
    (col : x+c<n) (c0 : 1≤c) (top : y<n) :
    WMove n (shift110 x y (j,g)) (shift110 x y (c,e)) (shift110 x y zero110)
      (shift110 x y (j,g)) (shift110 x y (c,-2)) := by
  right
  refine ⟨rfl,by simp [OnBoard,shift110];omega,?_,?_,?_⟩
  · intro e
    have t := congrArg Prod.snd (shiftInj110.mp e)
    dsimp at t
    omega
  · intro e
    have t := congrArg Prod.snd (shiftInj110.mp e)
    simp [zero110] at t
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

/-- True-west docking after the same strip chase; the exact black
file decides the receiver, not the initial prefix. -/
theorem westRelay {n : ℕ} (large : 25≤n) {x y j g c e : ℤ}
    (hx : 0≤x ∧ x≤10) (jx : |j|≤3) (gy : 3≤g ∧ g≤4)
    (cx : 1≤c) (ey : e≤-1) (diag : c≠-e) (col : x+c<n)
    (west : 0≤x+j) (north : 21≤y) (south : y+19<n) :
    Win n 31 (shift110 x y (j,g)) (shift110 x y (c,e)) (shift110 x y zero110) := by
  have xg := abs_le.mp jx
  by_cases e2 : e=-2
  · subst e
    let X := x.toNat
    have XX : (X:ℤ)=x := by dsimp[X];omega
    have v := wrHorizontal (x:=X) (y:=y) (c:=c) (p:=-2) (w:=(j,g)) large (by dsimp [X];omega)
      (by dsimp;omega) (by dsimp;omega) (by omega) (by rw [XX];exact west)
      (by omega) (by omega) (by omega)
    rw [XX] at v
    exact liftBudget v (by decide : 30≤31)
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
    have v0 := wrHorizontal (x:=X) (y:=y+d.2) (p:=p) (c:=a) large
      (by dsimp [X];omega) weak gy' H (by rw [XX];dsimp [u,minus110];omega)
      exclude (by omega) (by omega)
    have Q0 : (a,p)=minus110 (c,-2) d := rfl
    rw [XX,Q0] at v0
    change Win n 30 (shift110 (x+d.1) (y+d.2) (minus110 (j,g) d))
      (shift110 (x+d.1) (y+d.2) (minus110 (c,-2) d))
      (shift110 (x+d.1) (y+d.2) zero110) at v0
    rw [linkShift110,linkShift110] at v0
    convert v0 using 1 <;> simp [w,v,shift110,zero110]

#print axioms wrHorizontal
#print axioms westRelay
end OMA.S_oeis_a225551.NearWestTrial
