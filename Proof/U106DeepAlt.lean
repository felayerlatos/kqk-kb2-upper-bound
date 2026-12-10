import U91Base
import U91Graph01
import U91HighGraph00
import U91HighGraph01
import U91HighGraph08
import U91HighGraph10
import U91HighGraph13
import U91HighGraph15
import U91HighGraph16
import U93Rows0200
import U93Rows0300
import U93Rows0400
import U93Rows0501
import U96Foot0500
import U96Foot0601

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolUpper91 SolUpper93 SolUpper96
open EdgeBridge (After tr)
set_option maxRecDepth 23000
set_option maxHeartbeats 13500000
set_option linter.unusedSimpArgs false

private theorem deepaltNode106_0 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 13 (tr a (3,0)) (tr a (-1,3)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-3,1,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2340 g))

private theorem deepaltNode106_1 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 12 (tr a (4,1)) (tr a (-1,3)) (tr a (2,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=2) (m:=true) (c:=⟨-2,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2335 g))

private theorem deepaltNode106_2 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 12 (tr a (4,1)) (tr a (-1,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=true) (c:=⟨-3,2,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1688 g))

private theorem deepaltNode106_3 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 13 (tr a (3,0)) (tr a (-1,3)) (tr a (2,2)) := by
  apply checkedMove91 (k:=12) (u:=(4,1)) (t:=(-1,3))
    (children:=[(1,2),(2,1)]) fit (by decide) (by decide)
  exact ⟨deepaltNode106_2 fit, deepaltNode106_1 fit, True.intro⟩

private theorem deepaltNode106_4 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 13 (tr a (3,0)) (tr a (-1,3)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=true) (c:=⟨-2,4,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2338 g))

private theorem deepaltNode106_5 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 13 (tr a (3,0)) (tr a (-1,3)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=true) (c:=⟨-2,2,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2339 g))

private theorem deepaltNode106_6 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 12 (tr a (2,1)) (tr a (-1,3)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-2,1,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_114 g))

private theorem deepaltNode106_7 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 13 (tr a (3,0)) (tr a (-1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(2,1)) (t:=(-1,3))
    (children:=[(0,0)]) fit (by decide) (by decide)
  exact ⟨deepaltNode106_6 fit, True.intro⟩

private theorem deepaltNode106_8 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,0)) (tr a (2,3)) (tr a (1,1)) := by
  apply checkedMove91 (k:=13) (u:=(3,0)) (t:=(-1,3))
    (children:=[(0,1),(1,2),(1,0),(2,2),(0,0)]) fit (by decide) (by decide)
  exact ⟨deepaltNode106_7 fit, deepaltNode106_5 fit, deepaltNode106_4 fit, deepaltNode106_3 fit, deepaltNode106_0 fit, True.intro⟩

private theorem deepaltNode106_9 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 12 (tr a (3,0)) (tr a (-3,1)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=0) (m:=true) (c:=⟨-3,3,2⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2337 g))

private theorem deepaltNode106_10 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 13 (tr a (3,0)) (tr a (0,4)) (tr a (1,0)) := by
  apply checkedMove91 (k:=12) (u:=(3,0)) (t:=(-3,1))
    (children:=[(0,0)]) fit (by decide) (by decide)
  exact ⟨deepaltNode106_9 fit, True.intro⟩

private theorem deepaltNode106_11 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 12 (tr a (4,1)) (tr a (0,4)) (tr a (2,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=2) (m:=true) (c:=⟨-2,2,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_930 g))

private theorem deepaltNode106_12 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 12 (tr a (4,1)) (tr a (0,4)) (tr a (2,3)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=2) (m:=true) (c:=⟨-2,2,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2536 g))

private theorem deepaltNode106_13 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 12 (tr a (4,1)) (tr a (0,4)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=12) (d:=1) (m:=true) (c:=⟨-3,1,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2539 g))

private theorem deepaltNode106_14 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 13 (tr a (3,0)) (tr a (0,4)) (tr a (1,2)) := by
  apply checkedMove91 (k:=12) (u:=(4,1)) (t:=(0,4))
    (children:=[(1,1),(2,3),(2,1)]) fit (by decide) (by decide)
  exact ⟨deepaltNode106_13 fit, deepaltNode106_12 fit, deepaltNode106_11 fit, True.intro⟩

private theorem deepaltNode106_15 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,0)) (tr a (2,4)) (tr a (1,1)) := by
  apply checkedMove91 (k:=13) (u:=(3,0)) (t:=(0,4))
    (children:=[(1,2),(1,0)]) fit (by decide) (by decide)
  exact ⟨deepaltNode106_14 fit, deepaltNode106_10 fit, True.intro⟩

private theorem deepaltNode106_16 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 13 (tr a (3,0)) (tr a (-1,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-3,2,2⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2440 g))

private theorem deepaltNode106_17 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,0)) (tr a (2,5)) (tr a (1,1)) := by
  apply checkedMove91 (k:=13) (u:=(3,0)) (t:=(-1,2))
    (children:=[(0,0)]) fit (by decide) (by decide)
  exact ⟨deepaltNode106_16 fit, True.intro⟩

private theorem deepaltNode106_18 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 13 (tr a (3,1)) (tr a (0,3)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=true) (c:=⟨-2,1,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_114 g))

private theorem deepaltNode106_19 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,1)) (tr a (2,3)) (tr a (1,1)) := by
  apply checkedMove91 (k:=13) (u:=(3,1)) (t:=(0,3))
    (children:=[(1,0)]) fit (by decide) (by decide)
  exact ⟨deepaltNode106_18 fit, True.intro⟩

private theorem deepaltNode106_20 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 13 (tr a (3,1)) (tr a (-1,4)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-3,1,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_932 g))

private theorem deepaltNode106_21 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 13 (tr a (3,1)) (tr a (-1,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-3,1,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_933 g))

private theorem deepaltNode106_22 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 13 (tr a (3,1)) (tr a (-1,4)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=true) (c:=⟨-2,2,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_929 g))

private theorem deepaltNode106_23 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 13 (tr a (3,1)) (tr a (-1,4)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-3,1,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2539 g))

private theorem deepaltNode106_24 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,1)) (tr a (2,4)) (tr a (1,1)) := by
  apply checkedMove91 (k:=13) (u:=(3,1)) (t:=(-1,4))
    (children:=[(0,1),(1,0),(0,2),(0,0)]) fit (by decide) (by decide)
  exact ⟨deepaltNode106_23 fit, deepaltNode106_22 fit, deepaltNode106_21 fit, deepaltNode106_20 fit, True.intro⟩

private theorem deepaltNode106_25 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 13 (tr a (3,1)) (tr a (-1,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-3,1,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1520 g))

private theorem deepaltNode106_26 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,1)) (tr a (2,5)) (tr a (1,1)) := by
  apply checkedMove91 (k:=13) (u:=(3,1)) (t:=(-1,2))
    (children:=[(0,0)]) fit (by decide) (by decide)
  exact ⟨deepaltNode106_25 fit, True.intro⟩

private theorem deepaltNode106_27 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 13 (tr a (3,2)) (tr a (0,3)) (tr a (2,0)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=2) (m:=true) (c:=⟨-1,2,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_21 g))

private theorem deepaltNode106_28 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 13 (tr a (3,2)) (tr a (0,3)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=true) (c:=⟨-2,1,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_22 g))

private theorem deepaltNode106_29 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,2)) (tr a (2,3)) (tr a (1,1)) := by
  apply checkedMove91 (k:=13) (u:=(3,2)) (t:=(0,3))
    (children:=[(1,0),(2,0)]) fit (by decide) (by decide)
  exact ⟨deepaltNode106_28 fit, deepaltNode106_27 fit, True.intro⟩

private theorem deepaltNode106_30 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 13 (tr a (3,2)) (tr a (0,4)) (tr a (2,0)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=2) (m:=true) (c:=⟨-1,2,4⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_0 g))

private theorem deepaltNode106_31 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 13 (tr a (3,2)) (tr a (0,4)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=true) (c:=⟨-2,1,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_910 g))

private theorem deepaltNode106_32 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 13 (tr a (3,2)) (tr a (0,4)) (tr a (1,2)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=true) (c:=⟨-2,2,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_911 g))

private theorem deepaltNode106_33 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,2)) (tr a (2,4)) (tr a (1,1)) := by
  apply checkedMove91 (k:=13) (u:=(3,2)) (t:=(0,4))
    (children:=[(1,2),(1,0),(2,0)]) fit (by decide) (by decide)
  exact ⟨deepaltNode106_32 fit, deepaltNode106_31 fit, deepaltNode106_30 fit, True.intro⟩

private theorem deepaltNode106_34 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 13 (tr a (3,2)) (tr a (-1,2)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-3,2,2⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1086 g))

private theorem deepaltNode106_35 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 13 (tr a (3,2)) (tr a (-1,2)) (tr a (2,0)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=2) (m:=true) (c:=⟨-2,3,2⟩)
      fit (by decide) (by decide) (fun _ g => seat91_119 g))

private theorem deepaltNode106_36 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,2)) (tr a (2,5)) (tr a (1,1)) := by
  apply checkedMove91 (k:=13) (u:=(3,2)) (t:=(-1,2))
    (children:=[(2,0),(0,0)]) fit (by decide) (by decide)
  exact ⟨deepaltNode106_35 fit, deepaltNode106_34 fit, True.intro⟩

private theorem deepaltNode106_37 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 13 (tr a (3,3)) (tr a (0,3)) (tr a (2,0)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=2) (m:=true) (c:=⟨-1,2,4⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_802 g))

private theorem deepaltNode106_38 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 13 (tr a (3,3)) (tr a (0,3)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=1) (m:=true) (c:=⟨-2,1,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_803 g))

private theorem deepaltNode106_39 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,3)) (tr a (2,3)) (tr a (1,1)) := by
  apply checkedMove91 (k:=13) (u:=(3,3)) (t:=(0,3))
    (children:=[(1,0),(2,0)]) fit (by decide) (by decide)
  exact ⟨deepaltNode106_38 fit, deepaltNode106_37 fit, True.intro⟩

private theorem deepaltNode106_40 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,3)) (tr a (2,4)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=true) (c:=⟨-4,1,4⟩)
      fit (by decide) (by decide) (fun _ g => seat96_969 g))

private theorem deepaltNode106_41 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,3)) (tr a (2,5)) (tr a (1,1)) := by
  apply checkedMove91 (k:=13) (u:=(3,3)) (t:=(0,3))
    (children:=[(1,0),(2,0)]) fit (by decide) (by decide)
  exact ⟨deepaltNode106_38 fit, deepaltNode106_37 fit, True.intro⟩

private theorem deepaltNode106_42 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,4)) (tr a (2,3)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=true) (c:=⟨-5,1,4⟩)
      fit (by decide) (by decide) (fun _ g => seat96_1293 g))

private theorem deepaltNode106_43 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 13 (tr a (3,4)) (tr a (1,3)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-5,1,4⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1363 g))

private theorem deepaltNode106_44 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 13 (tr a (3,4)) (tr a (1,3)) (tr a (2,0)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=2) (m:=true) (c:=⟨-2,1,4⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1344 g))

private theorem deepaltNode106_45 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 13 (tr a (3,4)) (tr a (1,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=0) (m:=true) (c:=⟨-5,1,4⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1364 g))

private theorem deepaltNode106_46 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 13 (tr a (3,4)) (tr a (1,3)) (tr a (2,1)) := by
  simpa [place91] using
    (link91 (k:=13) (d:=2) (m:=true) (c:=⟨-2,1,4⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1345 g))

private theorem deepaltNode106_47 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,4)) (tr a (2,4)) (tr a (1,1)) := by
  apply checkedMove91 (k:=13) (u:=(3,4)) (t:=(1,3))
    (children:=[(2,1),(0,1),(2,0),(0,0)]) fit (by decide) (by decide)
  exact ⟨deepaltNode106_46 fit, deepaltNode106_45 fit, deepaltNode106_44 fit, deepaltNode106_43 fit, True.intro⟩

private theorem deepaltNode106_48 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,4)) (tr a (2,5)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=true) (c:=⟨-5,3,5⟩)
      fit (by decide) (by decide) (fun _ g => seat96_1291 g))

theorem altWest106_0_3 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,0)) (tr a (2,3)) (tr a (1,1)) :=
  deepaltNode106_8 fit

theorem altWest106_0_4 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,0)) (tr a (2,4)) (tr a (1,1)) :=
  deepaltNode106_15 fit

theorem altWest106_0_5 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,0)) (tr a (2,5)) (tr a (1,1)) :=
  deepaltNode106_17 fit

theorem altWest106_1_3 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,1)) (tr a (2,3)) (tr a (1,1)) :=
  deepaltNode106_19 fit

theorem altWest106_1_4 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,1)) (tr a (2,4)) (tr a (1,1)) :=
  deepaltNode106_24 fit

theorem altWest106_1_5 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,1)) (tr a (2,5)) (tr a (1,1)) :=
  deepaltNode106_26 fit

theorem altWest106_2_3 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,2)) (tr a (2,3)) (tr a (1,1)) :=
  deepaltNode106_29 fit

theorem altWest106_2_4 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,2)) (tr a (2,4)) (tr a (1,1)) :=
  deepaltNode106_33 fit

theorem altWest106_2_5 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,2)) (tr a (2,5)) (tr a (1,1)) :=
  deepaltNode106_36 fit

theorem altWest106_3_3 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,3)) (tr a (2,3)) (tr a (1,1)) :=
  deepaltNode106_39 fit

theorem altWest106_3_4 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,3)) (tr a (2,4)) (tr a (1,1)) :=
  deepaltNode106_40 fit

theorem altWest106_3_5 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,3)) (tr a (2,5)) (tr a (1,1)) :=
  deepaltNode106_41 fit

theorem altWest106_4_3 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,4)) (tr a (2,3)) (tr a (1,1)) :=
  deepaltNode106_42 fit

theorem altWest106_4_4 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,4)) (tr a (2,4)) (tr a (1,1)) :=
  deepaltNode106_47 fit

theorem altWest106_4_5 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-7,10,12⟩) :
    Win n 14 (tr a (3,4)) (tr a (2,5)) (tr a (1,1)) :=
  deepaltNode106_48 fit

#print axioms altWest106_0_3
#print axioms altWest106_0_4
#print axioms altWest106_0_5
#print axioms altWest106_1_3
#print axioms altWest106_1_4
#print axioms altWest106_1_5
#print axioms altWest106_2_3
#print axioms altWest106_2_4
#print axioms altWest106_2_5
#print axioms altWest106_3_3
#print axioms altWest106_3_4
#print axioms altWest106_3_5
#print axioms altWest106_4_3
#print axioms altWest106_4_4
#print axioms altWest106_4_5
end OMA.S_oeis_a225551.SolUpper106
