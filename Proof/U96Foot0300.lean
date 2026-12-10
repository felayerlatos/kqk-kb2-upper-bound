import U91HighGraph00
import U91HighGraph10
import U91HighGraph11
import U94Finish
import U95Root
import U96Foot0100
import U96Foot0200

namespace OMA.S_oeis_a225551.SolUpper96
open KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat96_136 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,4⟩) :
    Win n 3 (tr a (-1,4)) (tr a (-2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1098 fit),
    True.intro⟩

theorem seat96_43 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,3⟩) :
    Win n 3 (tr a (-2,3)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-2,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_74 fit),
    True.intro⟩

theorem seat96_732 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,3⟩) :
    Win n 3 (tr a (-2,3)) (tr a (4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-2,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_74 fit),
    True.intro⟩

theorem seat96_419 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,3⟩) :
    Win n 3 (tr a (-1,3)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_73 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1059 fit),
    True.intro⟩

theorem seat96_21 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,3⟩) :
    Win n 3 (tr a (-2,3)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-1,2)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat96_22 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat96_23 fit),
    True.intro⟩

theorem seat96_968 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 3 (tr a (-2,3)) (tr a (-1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-2,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_74 fit),
    True.intro⟩

theorem seat96_975 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,2⟩) :
    Win n 3 (tr a (-3,2)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-3,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1085 fit),
    True.intro⟩

theorem seat96_124 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,3⟩) :
    Win n 3 (tr a (-2,3)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-1,2)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,3,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1100 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat96_126 fit),
    True.intro⟩

theorem seat96_2089 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,5⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-1,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-1,5)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-2,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_2090 fit),
    True.intro⟩

theorem seat96_2092 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,5⟩) :
    Win n 3 (tr a (0,3)) (tr a (0,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(0,5)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_2093 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_2093 fit),
    True.intro⟩

#print axioms seat96_2092

end OMA.S_oeis_a225551.SolUpper96
