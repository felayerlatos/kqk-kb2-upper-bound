import U91Base
import U91Graph02
import U91Graph14
import U91Graph15
import U91HighGraph00
import U91HighGraph01
import U91HighGraph12
import U91HighGraph16
import U91HighGraph24
import U92Plan00
import U92Plan05
import U93Rows0400
import U93Rows0501
import U93Rows0601
import U93Rows0701
import U93Rows0702
import U93Rows0703
import U93Rows0801
import U93Rows0802
import U93Rows0803
import U93Rows0804
import U93Rows0901
import U93Rows0902
import U93Rows0903
import U93Rows0904
import U96Foot0400
import U96Foot0500
import U96Foot0601
import U96Foot0700
import U96Foot0701
import U96Foot0801

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolUpper91 SolUpper92 SolUpper93 SolUpper96
open EdgeBridge (After tr)
set_option maxRecDepth 23000
set_option maxHeartbeats 13500000
set_option linter.unusedSimpArgs false

private theorem shore23Node106_0 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-4,5)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,4,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2463 g))

private theorem shore23Node106_1 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-4,5)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,2,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2464 g))

private theorem shore23Node106_2 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (2,3)) (tr a (-4,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=-1) (m:=true) (c:=⟨-5,3,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2456 g))

private theorem shore23Node106_3 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (2,3)) (tr a (-4,5)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=0) (m:=true) (c:=⟨-4,4,5⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1639 g))

private theorem shore23Node106_4 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (2,3)) (tr a (-4,5)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=-1) (m:=true) (c:=⟨-3,3,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2457 g))

private theorem shore23Node106_5 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=25) (u:=(2,3)) (t:=(-4,5))
    (children:=[(-1,4),(0,3),(-1,3)]) fit (by decide) (by decide)
  exact ⟨shore23Node106_4 fit, shore23Node106_3 fit, shore23Node106_2 fit, True.intro⟩

private theorem shore23Node106_6 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-4,5)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,3,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_3874 g))

private theorem shore23Node106_7 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,2)) (tr a (0,5)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=26) (u:=(1,2)) (t:=(-4,5))
    (children:=[(-1,4),(0,4),(-2,4),(-2,2)]) fit (by decide) (by decide)
  exact ⟨shore23Node106_6 fit, shore23Node106_5 fit, shore23Node106_1 fit, shore23Node106_0 fit, True.intro⟩

private theorem shore23Node106_8 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-4,5)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,4,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2463 g))

private theorem shore23Node106_9 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-4,5)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,2,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2464 g))

private theorem shore23Node106_10 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-4,5)) (tr a (-3,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,1,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2465 g))

private theorem shore23Node106_11 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,2)) (tr a (0,5)) (tr a (-3,3)) := by
  apply checkedMove91 (k:=26) (u:=(1,2)) (t:=(-4,5))
    (children:=[(-3,2),(-2,4),(-2,2)]) fit (by decide) (by decide)
  exact ⟨shore23Node106_10 fit, shore23Node106_9 fit, shore23Node106_8 fit, True.intro⟩

private theorem shore23Node106_12 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-6,5)) (tr a (-3,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,3,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_3877 g))

private theorem shore23Node106_13 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-6,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,5,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_4458 g))

private theorem shore23Node106_14 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-6,5)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,4,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_3872 g))

private theorem shore23Node106_15 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-6,5)) (tr a (-3,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-5,4,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_3906 g))

private theorem shore23Node106_16 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-6,5)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-3,5,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_4461 g))

private theorem shore23Node106_17 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,2)) (tr a (0,5)) (tr a (-2,4)) := by
  apply checkedMove91 (k:=26) (u:=(1,2)) (t:=(-6,5))
    (children:=[(-1,4),(-3,4),(-2,3),(-1,3),(-3,3)]) fit (by decide) (by decide)
  exact ⟨shore23Node106_16 fit, shore23Node106_15 fit, shore23Node106_14 fit, shore23Node106_13 fit, shore23Node106_12 fit, True.intro⟩

private theorem shore23Node106_18 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (1,2)) (tr a (-5,3)) (tr a (-4,0)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=-4) (m:=true) (c:=⟨-5,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2346 g))

private theorem shore23Node106_19 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (1,2)) (tr a (-5,3)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=-2) (m:=true) (c:=⟨-3,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2360 g))

private theorem shore23Node106_20 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (1,2)) (tr a (-5,3)) (tr a (-3,0)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=-3) (m:=true) (c:=⟨-4,2,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2334 g))

private theorem shore23Node106_21 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (1,2)) (tr a (-5,3)) (tr a (-3,2)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=-3) (m:=true) (c:=⟨-4,4,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2342 g))

private theorem shore23Node106_22 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (1,2)) (tr a (-5,3)) (tr a (-4,1)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=-4) (m:=true) (c:=⟨-5,1,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1665 g))

private theorem shore23Node106_23 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (1,2)) (tr a (-5,3)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=-2) (m:=true) (c:=⟨-4,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat91_224 g))

private theorem shore23Node106_24 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (0,3)) (tr a (-3,1)) := by
  apply checkedMove91 (k:=25) (u:=(1,2)) (t:=(-5,3))
    (children:=[(-2,1),(-4,1),(-3,2),(-3,0),(-2,2),(-4,0)]) fit (by decide) (by decide)
  exact ⟨shore23Node106_23 fit, shore23Node106_22 fit, shore23Node106_21 fit, shore23Node106_20 fit, shore23Node106_19 fit, shore23Node106_18 fit, True.intro⟩

private theorem shore23Node106_25 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (1,2)) (tr a (-2,3)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=0) (m:=true) (c:=⟨-1,2,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_21 g))

private theorem shore23Node106_26 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (1,2)) (tr a (-2,3)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=-1) (m:=true) (c:=⟨-2,1,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_22 g))

private theorem shore23Node106_27 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (0,3)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=25) (u:=(1,2)) (t:=(-2,3))
    (children:=[(-1,0),(0,0)]) fit (by decide) (by decide)
  exact ⟨shore23Node106_26 fit, shore23Node106_25 fit, True.intro⟩

private theorem shore23Node106_28 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (1,2)) (tr a (-6,3)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=-2) (m:=true) (c:=⟨-3,4,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2417 g))

private theorem shore23Node106_29 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (1,2)) (tr a (-6,3)) (tr a (-3,1)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=-3) (m:=true) (c:=⟨-4,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2419 g))

private theorem shore23Node106_30 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (1,2)) (tr a (-6,3)) (tr a (-4,2)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=-4) (m:=true) (c:=⟨-5,2,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2422 g))

private theorem shore23Node106_31 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (1,2)) (tr a (-6,3)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=-2) (m:=true) (c:=⟨-3,4,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2418 g))

private theorem shore23Node106_32 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (0,3)) (tr a (-3,2)) := by
  apply checkedMove91 (k:=25) (u:=(1,2)) (t:=(-6,3))
    (children:=[(-2,2),(-4,2),(-3,1),(-2,1)]) fit (by decide) (by decide)
  exact ⟨shore23Node106_31 fit, shore23Node106_30 fit, shore23Node106_29 fit, shore23Node106_28 fit, True.intro⟩

private theorem shore23Node106_33 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,2)) (tr a (0,5)) (tr a (-2,2)) := by
  apply checkedMove91 (k:=26) (u:=(1,2)) (t:=(0,3))
    (children:=[(-3,2),(-1,1),(-3,1)]) fit (by decide) (by decide)
  exact ⟨shore23Node106_32 fit, shore23Node106_27 fit, shore23Node106_24 fit, True.intro⟩

private theorem shore23Node106_34 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-2,5)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,1,5⟩)
      fit (by decide) (by decide) (fun _ g => seat91_1499 g))

private theorem shore23Node106_35 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-2,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,2,5⟩)
      fit (by decide) (by decide) (fun _ g => seat91_1500 g))

private theorem shore23Node106_36 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,2)) (tr a (0,5)) (tr a (-1,2)) := by
  apply checkedMove91 (k:=26) (u:=(1,2)) (t:=(-2,5))
    (children:=[(-1,3),(-1,1)]) fit (by decide) (by decide)
  exact ⟨shore23Node106_35 fit, shore23Node106_34 fit, True.intro⟩

private theorem shore23Node106_37 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-6,5)) (tr a (-4,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-4) (m:=true) (c:=⟨-5,4,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2467 g))

private theorem shore23Node106_38 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-6,5)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,4,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_3876 g))

private theorem shore23Node106_39 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,2)) (tr a (0,5)) (tr a (-3,4)) := by
  apply checkedMove91 (k:=26) (u:=(1,2)) (t:=(-6,5))
    (children:=[(-2,4),(-4,4),(-3,3),(-2,3)]) fit (by decide) (by decide)
  exact ⟨shore23Node106_38 fit, shore23Node106_37 fit, shore23Node106_12 fit, shore23Node106_14 fit, True.intro⟩

private theorem shore23Node106_40 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-2,5)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-4,1,5⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_103 g))

private theorem shore23Node106_41 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,3)) (tr a (0,5)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=26) (u:=(1,3)) (t:=(-2,5))
    (children:=[(-1,2)]) fit (by decide) (by decide)
  exact ⟨shore23Node106_40 fit, True.intro⟩

private theorem shore23Node106_42 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-5,5)) (tr a (-4,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-4) (m:=true) (c:=⟨-6,2,5⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_2439 g))

private theorem shore23Node106_43 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-5,5)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,3,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2457 g))

private theorem shore23Node106_44 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-5,5)) (tr a (-3,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-5,2,5⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_2438 g))

private theorem shore23Node106_45 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-5,5)) (tr a (-3,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,3,5⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1642 g))

private theorem shore23Node106_46 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-5,5)) (tr a (-4,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-4) (m:=true) (c:=⟨-5,1,5⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1649 g))

private theorem shore23Node106_47 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-5,5)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-5,3,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2456 g))

private theorem shore23Node106_48 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,3)) (tr a (0,5)) (tr a (-3,3)) := by
  apply checkedMove91 (k:=26) (u:=(1,3)) (t:=(-5,5))
    (children:=[(-2,3),(-4,3),(-3,4),(-3,2),(-2,4),(-4,2)]) fit (by decide) (by decide)
  exact ⟨shore23Node106_47 fit, shore23Node106_46 fit, shore23Node106_45 fit, shore23Node106_44 fit, shore23Node106_43 fit, shore23Node106_42 fit, True.intro⟩

private theorem shore23Node106_49 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-5,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-4,4,5⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1639 g))

private theorem shore23Node106_50 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-5,5)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-3,4,5⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1640 g))

private theorem shore23Node106_51 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,3)) (tr a (0,5)) (tr a (-2,4)) := by
  apply checkedMove91 (k:=26) (u:=(1,3)) (t:=(-5,5))
    (children:=[(-1,4),(-3,4),(-2,3),(-1,3)]) fit (by decide) (by decide)
  exact ⟨shore23Node106_50 fit, shore23Node106_45 fit, shore23Node106_47 fit, shore23Node106_49 fit, True.intro⟩

private theorem shore23Node106_52 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (0,5)) (tr a (-3,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-6,2,5⟩)
      fit (by decide) (by decide) (fun _ g => seat96_1299 g))

private theorem shore23Node106_53 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (0,5)) (tr a (-3,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-5,1,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7359 g))

private theorem shore23Node106_54 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (0,5)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-5,3,5⟩)
      fit (by decide) (by decide) (fun _ g => seat96_1291 g))

private theorem shore23Node106_55 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (0,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-4,1,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7358 g))

private theorem shore23Node106_56 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (0,5)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-5,4,5⟩)
      fit (by decide) (by decide) (fun _ g => seat96_1295 g))

private theorem shore23Node106_57 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (0,5)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-5,3,5⟩)
      fit (by decide) (by decide) (fun _ g => seat96_1292 g))

private theorem shore23Node106_58 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,3)) (tr a (0,5)) (tr a (-2,2)) := by
  apply checkedMove91 (k:=26) (u:=(1,4)) (t:=(0,5))
    (children:=[(-1,2),(-2,1),(-1,3),(-1,1),(-3,3),(-3,1)]) fit (by decide) (by decide)
  exact ⟨shore23Node106_57 fit, shore23Node106_56 fit, shore23Node106_55 fit, shore23Node106_54 fit, shore23Node106_53 fit, shore23Node106_52 fit, True.intro⟩

private theorem shore23Node106_59 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,4)) (tr a (0,5)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-4,4,5⟩)
      fit (by decide) (by decide) (fun _ g => seat96_2096 g))

private theorem shore23Node106_60 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,4)) (tr a (0,5)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=0) (m:=false) (c:=⟨-3,3,5⟩)
      fit (by decide) (by decide) (fun _ g => seat96_2088 g))

private theorem shore23Node106_61 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,4)) (tr a (0,5)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,4,5⟩)
      fit (by decide) (by decide) (fun _ g => seat96_2095 g))

private theorem shore23Node106_62 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,4)) (tr a (0,5)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-6,3,5⟩)
      fit (by decide) (by decide) (fun _ g => seat96_2100 g))

private theorem shore23Node106_63 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,4)) (tr a (0,5)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=0) (m:=false) (c:=⟨-3,1,5⟩)
      fit (by decide) (by decide) (fun _ g => seat96_2094 g))

private theorem shore23Node106_64 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,3)) (tr a (0,5)) (tr a (-1,2)) := by
  apply checkedMove91 (k:=26) (u:=(0,4)) (t:=(0,5))
    (children:=[(0,2),(-2,2),(-1,1),(0,1),(-2,1)]) fit (by decide) (by decide)
  exact ⟨shore23Node106_63 fit, shore23Node106_62 fit, shore23Node106_61 fit, shore23Node106_60 fit, shore23Node106_59 fit, True.intro⟩

private theorem shore23Node106_65 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,4)) (tr a (0,5)) (tr a (-4,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-4) (m:=true) (c:=⟨-5,1,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_4057 g))

private theorem shore23Node106_66 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,4)) (tr a (0,5)) (tr a (-3,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-5,3,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_4056 g))

private theorem shore23Node106_67 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,4)) (tr a (0,5)) (tr a (-4,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-4) (m:=true) (c:=⟨-6,2,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_4058 g))

private theorem shore23Node106_68 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,4)) (tr a (0,5)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,2,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_4053 g))

private theorem shore23Node106_69 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,3)) (tr a (0,5)) (tr a (-3,4)) := by
  apply checkedMove91 (k:=26) (u:=(0,4)) (t:=(0,5))
    (children:=[(-2,4),(-4,4),(-3,3),(-4,3)]) fit (by decide) (by decide)
  exact ⟨shore23Node106_68 fit, shore23Node106_67 fit, shore23Node106_66 fit, shore23Node106_65 fit, True.intro⟩

private theorem shore23Node106_70 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,4)) (tr a (0,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-1) (m:=true) (c:=⟨-4,1,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7358 g))

private theorem shore23Node106_71 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,4)) (tr a (0,5)) (tr a (-3,3)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-3) (m:=true) (c:=⟨-5,1,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7359 g))

private theorem shore23Node106_72 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (-5,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-4,4,5⟩)
      fit (by decide) (by decide) (fun _ g => seat92_543 g))

private theorem shore23Node106_73 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (-5,5)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-5,3,5⟩)
      fit (by decide) (by decide) (fun _ g => seat92_544 g))

private theorem shore23Node106_74 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (-5,5)) (tr a (-3,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,3,5⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_136 g))

private theorem shore23Node106_75 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (-5,5)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-3,4,5⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_108 g))

private theorem shore23Node106_76 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,4)) (tr a (0,5)) (tr a (-2,4)) := by
  apply checkedMove91 (k:=26) (u:=(1,4)) (t:=(-5,5))
    (children:=[(-1,4),(-3,4),(-2,3),(-1,3)]) fit (by decide) (by decide)
  exact ⟨shore23Node106_75 fit, shore23Node106_74 fit, shore23Node106_73 fit, shore23Node106_72 fit, True.intro⟩

private theorem shore23Node106_77 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (-4,5)) (tr a (-3,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-5,1,5⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1230 g))

private theorem shore23Node106_78 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (-4,5)) (tr a (-3,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-5,2,5⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1242 g))

private theorem shore23Node106_79 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (-4,5)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-5,3,5⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1215 g))

private theorem shore23Node106_80 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (-4,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-4,3,5⟩)
      fit (by decide) (by decide) (fun _ g => seat92_86 g))

private theorem shore23Node106_81 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (-4,5)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-5,3,5⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1225 g))

private theorem shore23Node106_82 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (-4,5)) (tr a (-3,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,1,5⟩)
      fit (by decide) (by decide) (fun _ g => seat96_749 g))

private theorem shore23Node106_83 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,4)) (tr a (0,5)) (tr a (-2,2)) := by
  apply checkedMove91 (k:=26) (u:=(1,4)) (t:=(-4,5))
    (children:=[(-3,2),(-2,1),(-1,3),(-1,1),(-3,3),(-3,1)]) fit (by decide) (by decide)
  exact ⟨shore23Node106_82 fit, shore23Node106_81 fit, shore23Node106_80 fit, shore23Node106_79 fit, shore23Node106_78 fit, shore23Node106_77 fit, True.intro⟩

private theorem shore23Node106_84 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,4)) (tr a (0,5)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-1) (m:=true) (c:=⟨-5,3,5⟩)
      fit (by decide) (by decide) (fun _ g => seat96_1292 g))

private theorem shore23Node106_85 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,4)) (tr a (0,5)) (tr a (-3,4)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-3) (m:=true) (c:=⟨-6,2,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7360 g))

theorem underWesternRoof106_2_3_0 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    After n 27 (tr a (1,2)) (tr a (0,5)) (tr a (-2,3)) := by
  apply checkedAfter91 (children:=[(-1,3),(-3,3),(-2,4),(-2,2),(-1,2),(-3,4)]) fit (by decide)
  exact ⟨shore23Node106_7 fit, shore23Node106_11 fit, shore23Node106_17 fit, shore23Node106_33 fit, shore23Node106_36 fit, shore23Node106_39 fit, True.intro⟩

theorem underWesternRoof106_2_3_1 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    After n 27 (tr a (1,3)) (tr a (0,5)) (tr a (-2,3)) := by
  apply checkedAfter91 (children:=[(-1,3),(-3,3),(-2,4),(-2,2),(-1,2),(-3,4)]) fit (by decide)
  exact ⟨shore23Node106_41 fit, shore23Node106_48 fit, shore23Node106_51 fit, shore23Node106_58 fit, shore23Node106_64 fit, shore23Node106_69 fit, True.intro⟩

theorem underWesternRoof106_2_3_2 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    After n 27 (tr a (1,4)) (tr a (0,5)) (tr a (-2,3)) := by
  apply checkedAfter91 (children:=[(-1,3),(-3,3),(-2,4),(-2,2),(-1,2),(-3,4)]) fit (by decide)
  exact ⟨shore23Node106_70 fit, shore23Node106_71 fit, shore23Node106_76 fit, shore23Node106_83 fit, shore23Node106_84 fit, shore23Node106_85 fit, True.intro⟩

#print axioms underWesternRoof106_2_3_0
#print axioms underWesternRoof106_2_3_1
#print axioms underWesternRoof106_2_3_2
end OMA.S_oeis_a225551.SolUpper106
