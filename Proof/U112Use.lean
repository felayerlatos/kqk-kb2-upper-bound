import U112Data

namespace OMA.S_oeis_a225551.SolUpper112
open KnightRun Shared SolUpper98 SolUpper100 SolUpper103 SolUpper110 SolUpper111
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000

theorem curtainBookWin112 {n k : ℕ} {x y c h j : ℤ}
    (room : room112 n x y) (lag : |j|≤1) (far : 8≤c) (roof : 1≤h)
    (col : x+c<n) (cap : k≤n-1) (nw : 2*y≤(k:ℤ)) (we : 2*x+11≤(k:ℤ)) :
    Win n k (shift110 x y (j,5)) (shift110 x y (c,h)) (shift110 x y zero110) := by
  have loc : j∈([-1,0,1]:List ℤ) := by
    simp [abs_le] at lag
    simp
    omega
  exact farCurtain112 room lag far roof col cap nw we (curtainData112 j)
    (fun _ md=>verifiedCurtain112 loc md)

/-- At the last old recut, change the queen file rather than buying
a spare turn. This is a single legal White move with six replies. -/
theorem mergeRecut112 {n k : ℕ} {x y u : ℤ}
    (room : room112 n x y) (different : u≠x-3) (cap : k≤n-3)
    (north : 2*y+7≤(k:ℤ)) (west : 2*x≤(k:ℤ)) :
    Win n k (x,y+4) (u,y+3) (x,y) := by
  let p := k-1
  have ru := room
  simp only [room112] at ru
  have kp : k=p+1 := by dsimp [p];omega
  have d : WMove n (shift110 x y (0,4)) (shift110 x y (u-x,3)) (shift110 x y zero110)
      (shift110 x y (0,4)) (shift110 x y (-3,3)) := by
    have q : shift110 x y (u-x,3)=(u,y+3) := by simp [shift110]
    simp only [shift110,zero110,Prod.fst,Prod.snd,add_zero] at q ⊢
    rw [q]
    exact slideRank103 (x:=x) (y:=y) (u:=u) (z:=x-3)
      (by simp [OnBoard];omega) (by omega) (by omega) different
  have move := checkedExternal112 (d:=0) (k:=p) (b:=zero110)
    room (by decide) (by omega) (by dsimp [p];omega) (by dsimp [p];omega)
    (by dsimp [p];omega) d verifiedRecut112
  rw [kp]
  simpa [shift110,zero110] using move

/-- Rescue even after the old recut has reached the reported deficit
seat. Two replies stay on the exact library clock, the third uses
one king step after the queen's vertical switch. -/
theorem afterOldRecut112 {n k : ℕ} {x y : ℤ}
    (room : room112 n x y) (cap : k≤n-3) (north : 2*y+8≤(k:ℤ)) (west : 2*x≤(k:ℤ)) :
    Win n k (x-1,y+5) (x+1,y+4) (x,y) := by
  have ru := room
  simp only [room112] at ru
  have a := planSound112 2 room (by omega) cap north (by simpa using west) verifiedLate112
  simpa [shift110,zero110,sub_eq_add_neg] using a

/-- In the traced even-s instance this is two turns before the
fourth-row contact, already before Black enters the third row. -/
theorem earlyActual112 {s : ℕ} (big : 36≤s) :
    Win (2*s+3) (2*s+2) ((s:ℤ)-4,(s:ℤ)+3) ((s:ℤ)+3,s) ((s:ℤ)-5,(s:ℤ)-2) := by
  have room : room112 (2*s+3) ((s:ℤ)-5) ((s:ℤ)-2) := by unfold room112;omega
  have x := curtainBookWin112 (k:=2*s+2) (c:=8) (h:=2) (j:=1)
    room (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  convert x using 1 <;> simp [shift110,zero110,Prod.ext_iff] <;> omega

theorem exampleOldRecut343112 :
    Win 343 336 (162,169) (164,168) (163,164) :=
  afterOldRecut112 (n:=343) (k:=336) (x:=163) (y:=164) (by unfold room112;decide) (by decide) (by decide) (by decide)

theorem exampleOldRecut655112 :
    Win 655 648 (318,325) (320,324) (319,320) :=
  afterOldRecut112 (n:=655) (k:=648) (x:=319) (y:=320) (by unfold room112;decide) (by decide) (by decide) (by decide)

theorem seamWin112 {n k : ℕ} {x y j c : ℤ}
    (room : room112 n x y) (fit : (j,c)∈seamPairs112) (cap : k≤n-3)
    (nBank : 2*y+8≤(k:ℤ)) (wBank : 2*x+(2*c-6)≤(k:ℤ)) :
    Win n k (shift110 x y (j,5)) (shift110 x y (c,4)) (shift110 x y zero110) := by
  obtain ⟨z,cert⟩ := verifiedSeam112 fit
  have ru := room
  simp only [room112] at ru
  exact planSound112 3 room (by omega) cap nBank wBank cert

def reachesFourth112 (t : ℕ) (i x y : ℤ) : Prop :=
  38≤t ∧ y=(t:ℤ)-6 ∧ 9≤x ∧
    (9≤(t:ℤ)+1-x ∨ (i-x,(t:ℤ)+1-x)∈seamPairs112)

theorem fourthBand112 {t : ℕ} {i x y : ℤ} (h : reachesFourth112 t i x y)
    (lag : |i-x|≤1)
    (box : sw100 (board98 t) ((t:ℤ)+1) ((t:ℤ)-2) x y) :
    Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,y) := by
  obtain ⟨big,y0,f,left⟩ := h
  have near := lag
  simp only [abs_le] at near
  have col := box.2.1
  let n := board98 t
  let c : ℤ := (t:ℤ)+1-x
  let j : ℤ := i-x
  let k : ℕ := 2*t-4
  have n0 : (n:ℤ)=2*(t:ℤ)-1 := by simp [n,board98];omega
  have room : room112 n x y := by unfold room112;omega
  have cap : k≤n-3 := by dsimp [k];omega
  have nr : 2*y+8≤(k:ℤ) := by dsimp [k];omega
  have we : 2*x+(2*c-6)≤(k:ℤ) := by dsimp [k,c];omega
  suffices Win n k (shift110 x y (j,5)) (shift110 x y (c,4)) (shift110 x y zero110) by
    have w := this
    convert w using 1 <;> simp [n,k,shift110,j,c,zero110,Prod.ext_iff] <;> omega
  rcases left with far|seam
  · exact curtainBookWin112 room lag (by dsimp [c];omega) (by decide)
      (by dsimp [c];omega) (by omega) (by omega) (by dsimp [c,k];omega)
  · exact seamWin112 room seam cap nr we

#print axioms mergeRecut112
#print axioms afterOldRecut112
#print axioms earlyActual112
#print axioms exampleOldRecut343112
#print axioms exampleOldRecut655112
#print axioms fourthBand112
end OMA.S_oeis_a225551.SolUpper112
