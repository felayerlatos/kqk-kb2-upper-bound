import U91Graph19
import U91HighGraph00
import U91HighGraph02
import U91HighGraph07
import U91HighGraph08
import U91HighGraph10
import U91HighGraph11
import U91HighGraph12
import U91HighGraph13
import U93Rows0200
import U93Rows0300
import U94Finish
import U95Root
import U96Foot0300

namespace OMA.S_oeis_a225551.SolUpper96
open KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat96_137 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 4 (tr a (-3,4)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1226 fit),
    True.intro⟩

theorem seat96_524 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 4 (tr a (-1,4)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-1,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1258 fit),
    True.intro⟩

theorem seat96_145 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 4 (tr a (-3,4)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1226 fit),
    True.intro⟩

theorem seat96_106 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,3⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_16 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat96_43 fit),
    True.intro⟩

theorem seat96_107 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,3⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_200 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_211 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_212 fit),
    True.intro⟩

theorem seat96_743 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,4,4⟩) :
    Win n 4 (tr a (-2,3)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_802 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_803 fit),
    True.intro⟩

theorem seat96_218 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 4 (tr a (-1,4)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-1,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1258 fit),
    True.intro⟩

theorem seat96_772 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 4 (tr a (-1,4)) (tr a (4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-1,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1258 fit),
    True.intro⟩

theorem seat96_71 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,4,4⟩) :
    Win n 4 (tr a (-2,4)) (tr a (-2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat96_21 fit),
    True.intro⟩

theorem seat96_72 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 4 (tr a (-4,4)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1392 fit),
    True.intro⟩

theorem seat96_77 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 4 (tr a (-4,4)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1392 fit),
    True.intro⟩

theorem seat96_972 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,3⟩) :
    Win n 4 (tr a (-4,3)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1934 fit),
    True.intro⟩

theorem seat96_974 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,3⟩) :
    Win n 4 (tr a (-3,3)) (tr a (-2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat96_975 fit),
    True.intro⟩

theorem seat96_993 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 4 (tr a (-3,4)) (tr a (-2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1226 fit),
    True.intro⟩

theorem seat96_123 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,4⟩) :
    Win n 4 (tr a (-2,4)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1101 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat96_124 fit),
    True.intro⟩

theorem seat96_152 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 4 (tr a (-4,4)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-4,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1392 fit),
    True.intro⟩

theorem seat96_618 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,4⟩) :
    Win n 4 (tr a (0,4)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_115 fit),
    True.intro⟩

theorem seat96_630 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 4 (tr a (-3,4)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1226 fit),
    True.intro⟩

theorem seat96_42 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,3⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_16 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat96_43 fit),
    True.intro⟩

theorem seat96_45 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,3⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_200 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_211 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_212 fit),
    True.intro⟩

theorem seat96_482 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,4,5⟩) :
    Win n 4 (tr a (0,4)) (tr a (2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,4)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_115 fit),
    True.intro⟩

theorem seat96_1276 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,5⟩) :
    Win n 4 (tr a (-1,4)) (tr a (2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-1,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1258 fit),
    True.intro⟩

theorem seat96_1278 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,5⟩) :
    Win n 4 (tr a (0,4)) (tr a (3,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(3,5)) (children:=[(-1,0),(0,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_35 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1027 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_31 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_32 fit),
    True.intro⟩

theorem seat96_2091 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,5⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_795 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_10 fit),
    True.intro⟩

theorem seat96_2095 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,4,5⟩) :
    Win n 4 (tr a (-1,4)) (tr a (-1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(-1,5)) (children:=[(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-2,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_190 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_188 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_189 fit),
    True.intro⟩

#print axioms seat96_2095

end OMA.S_oeis_a225551.SolUpper96
