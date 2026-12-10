import U91Base
import U91Graph23
import U91HighGraph12
import U91HighGraph15
import U91HighGraph16
import U91HighGraph18
import U91HighGraph22
import U91HighGraph24
import U92Plan00
import U92Plan01
import U92Plan02
import U93Rows0600
import U93Rows0700
import U93Rows0702
import U93Rows0800
import U93Rows0900
import U93Rows0904
import U93Rows1000
import U93Rows1005
import U93Rows1100
import U93Rows1102
import U93Rows1105
import U94Feet0700
import U96Foot0500
import U96Foot0600
import U96Foot0800

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper96
open EdgeBridge (After tr)
set_option maxRecDepth 23000
set_option maxHeartbeats 13500000
set_option linter.unusedSimpArgs false

private theorem shore24Node106_0 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-4,6)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-5,2,6⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_2488 g))

private theorem shore24Node106_1 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-4,6)) (tr a (-2,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,2,6⟩)
      fit (by decide) (by decide) (fun _ g => seat93_629 g))

private theorem shore24Node106_2 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-4,6)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=0) (m:=true) (c:=⟨-6,5,6⟩)
      fit (by decide) (by decide) (fun _ g => seat91_2321 g))

private theorem shore24Node106_3 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-4,6)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-3,3,6⟩)
      fit (by decide) (by decide) (fun _ g => seat93_461 g))

private theorem shore24Node106_4 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,3)) (tr a (0,6)) (tr a (-1,4)) := by
  apply checkedMove91 (k:=26) (u:=(1,3)) (t:=(-4,6))
    (children:=[(-1,5),(0,5),(-2,5),(-2,3)]) fit (by decide) (by decide)
  exact ⟨shore24Node106_3 fit, shore24Node106_2 fit, shore24Node106_1 fit, shore24Node106_0 fit, True.intro⟩

private theorem shore24Node106_5 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-5,6)) (tr a (-4,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-4) (m:=true) (c:=⟨-6,2,6⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_2440 g))

private theorem shore24Node106_6 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-5,6)) (tr a (-2,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,3,6⟩)
      fit (by decide) (by decide) (fun _ g => seat92_49 g))

private theorem shore24Node106_7 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-5,6)) (tr a (-3,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-5,2,6⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_2436 g))

private theorem shore24Node106_8 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-5,6)) (tr a (-3,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,3,6⟩)
      fit (by decide) (by decide) (fun _ g => seat93_632 g))

private theorem shore24Node106_9 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-5,6)) (tr a (-4,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-4) (m:=true) (c:=⟨-6,1,6⟩)
      fit (by decide) (by decide) (fun _ g => seat92_50 g))

private theorem shore24Node106_10 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-5,6)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-4,3,6⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1651 g))

private theorem shore24Node106_11 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,3)) (tr a (0,6)) (tr a (-3,4)) := by
  apply checkedMove91 (k:=26) (u:=(1,3)) (t:=(-5,6))
    (children:=[(-2,4),(-4,4),(-3,5),(-3,3),(-2,5),(-4,3)]) fit (by decide) (by decide)
  exact ⟨shore24Node106_10 fit, shore24Node106_9 fit, shore24Node106_8 fit, shore24Node106_7 fit, shore24Node106_6 fit, shore24Node106_5 fit, True.intro⟩

private theorem shore24Node106_12 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,4)) (tr a (0,6)) (tr a (-3,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-5,3,6⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7361 g))

private theorem shore24Node106_13 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,4)) (tr a (0,6)) (tr a (-3,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,3,6⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7362 g))

private theorem shore24Node106_14 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,3)) (tr a (0,6)) (tr a (-2,5)) := by
  apply checkedMove91 (k:=26) (u:=(0,4)) (t:=(0,6))
    (children:=[(-3,5),(-3,4)]) fit (by decide) (by decide)
  exact ⟨shore24Node106_13 fit, shore24Node106_12 fit, True.intro⟩

private theorem shore24Node106_15 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (0,4)) (tr a (-3,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-5,1,4⟩)
      fit (by decide) (by decide) (fun _ g => seat96_980 g))

private theorem shore24Node106_16 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (0,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-4,1,4⟩)
      fit (by decide) (by decide) (fun _ g => seat96_970 g))

private theorem shore24Node106_17 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (1,3)) (tr a (-6,4)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=-2) (m:=true) (c:=⟨-3,4,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_913 g))

private theorem shore24Node106_18 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (1,3)) (tr a (-6,4)) (tr a (-3,2)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=-3) (m:=true) (c:=⟨-5,3,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_915 g))

private theorem shore24Node106_19 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (1,3)) (tr a (-6,4)) (tr a (-4,3)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=-4) (m:=true) (c:=⟨-5,3,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_936 g))

private theorem shore24Node106_20 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (1,3)) (tr a (-6,4)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=-2) (m:=true) (c:=⟨-5,4,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_914 g))

private theorem shore24Node106_21 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (0,4)) (tr a (-3,3)) := by
  apply checkedMove91 (k:=25) (u:=(1,3)) (t:=(-6,4))
    (children:=[(-2,3),(-4,3),(-3,2),(-2,2)]) fit (by decide) (by decide)
  exact ⟨shore24Node106_20 fit, shore24Node106_19 fit, shore24Node106_18 fit, shore24Node106_17 fit, True.intro⟩

private theorem shore24Node106_22 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,3)) (tr a (0,6)) (tr a (-2,3)) := by
  apply checkedMove91 (k:=26) (u:=(1,3)) (t:=(0,4))
    (children:=[(-3,3),(-1,2),(-3,2)]) fit (by decide) (by decide)
  exact ⟨shore24Node106_21 fit, shore24Node106_16 fit, shore24Node106_15 fit, True.intro⟩

private theorem shore24Node106_23 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (1,3)) (tr a (-4,4)) (tr a (-3,2)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=-3) (m:=true) (c:=⟨-4,1,4⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_2452 g))

private theorem shore24Node106_24 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (1,3)) (tr a (-4,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=-1) (m:=true) (c:=⟨-4,3,4⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1232 g))

private theorem shore24Node106_25 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (1,3)) (tr a (-4,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=-1) (m:=true) (c:=⟨-2,3,4⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_2449 g))

private theorem shore24Node106_26 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (0,4)) (tr a (-2,3)) := by
  apply checkedMove91 (k:=25) (u:=(1,3)) (t:=(-4,4))
    (children:=[(-1,3),(-1,2),(-3,2)]) fit (by decide) (by decide)
  exact ⟨shore24Node106_25 fit, shore24Node106_24 fit, shore24Node106_23 fit, True.intro⟩

private theorem shore24Node106_27 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,3)) (tr a (0,6)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=26) (u:=(1,3)) (t:=(0,4))
    (children:=[(-2,3),(-1,2)]) fit (by decide) (by decide)
  exact ⟨shore24Node106_26 fit, shore24Node106_16 fit, True.intro⟩

private theorem shore24Node106_28 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-6,6)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-5,4,6⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1643 g))

private theorem shore24Node106_29 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-6,6)) (tr a (-3,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-5,3,6⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1650 g))

private theorem shore24Node106_30 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-6,6)) (tr a (-4,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-4) (m:=true) (c:=⟨-5,2,6⟩)
      fit (by decide) (by decide) (fun _ g => seat93_4381 g))

private theorem shore24Node106_31 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-6,6)) (tr a (-2,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-5,4,6⟩)
      fit (by decide) (by decide) (fun _ g => seat93_4380 g))

private theorem shore24Node106_32 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,3)) (tr a (0,6)) (tr a (-3,5)) := by
  apply checkedMove91 (k:=26) (u:=(1,3)) (t:=(-6,6))
    (children:=[(-2,5),(-4,5),(-3,4),(-2,4)]) fit (by decide) (by decide)
  exact ⟨shore24Node106_31 fit, shore24Node106_30 fit, shore24Node106_29 fit, shore24Node106_28 fit, True.intro⟩

private theorem shore24Node106_33 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,4)) (tr a (0,6)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-1) (m:=true) (c:=⟨-4,1,6⟩)
      fit (by decide) (by decide) (fun _ g => seat93_6 g))

private theorem shore24Node106_34 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,4)) (tr a (0,6)) (tr a (-3,4)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-3) (m:=true) (c:=⟨-6,1,6⟩)
      fit (by decide) (by decide) (fun _ g => seat93_10 g))

private theorem shore24Node106_35 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,4)) (tr a (0,6)) (tr a (-2,5)) := by
  apply checkedMove91 (k:=26) (u:=(0,4)) (t:=(0,6))
    (children:=[(-3,5),(-3,4)]) fit (by decide) (by decide)
  exact ⟨shore24Node106_13 fit, shore24Node106_12 fit, True.intro⟩

private theorem shore24Node106_36 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (0,4)) (tr a (-3,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,1,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_4054 g))

private theorem shore24Node106_37 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (0,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-4,1,4⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_2211 g))

private theorem shore24Node106_38 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (0,4)) (tr a (-3,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-5,2,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_4055 g))

private theorem shore24Node106_39 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,4)) (tr a (0,6)) (tr a (-2,3)) := by
  apply checkedMove91 (k:=26) (u:=(1,4)) (t:=(0,4))
    (children:=[(-3,3),(-1,2),(-3,2)]) fit (by decide) (by decide)
  exact ⟨shore24Node106_38 fit, shore24Node106_37 fit, shore24Node106_36 fit, True.intro⟩

private theorem shore24Node106_40 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (-2,6)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=0) (m:=true) (c:=⟨-4,2,6⟩)
      fit (by decide) (by decide) (fun _ g => seat92_139 g))

private theorem shore24Node106_41 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (-2,6)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-4,1,6⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1263 g))

private theorem shore24Node106_42 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (-2,6)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-3,2,6⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1578 g))

private theorem shore24Node106_43 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,4)) (tr a (0,6)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=26) (u:=(1,4)) (t:=(-2,6))
    (children:=[(-1,4),(-1,2),(0,2)]) fit (by decide) (by decide)
  exact ⟨shore24Node106_42 fit, shore24Node106_41 fit, shore24Node106_40 fit, True.intro⟩

private theorem shore24Node106_44 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,4)) (tr a (0,6)) (tr a (-3,5)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-3) (m:=true) (c:=⟨-6,2,6⟩)
      fit (by decide) (by decide) (fun _ g => seat93_13 g))

private theorem shore24Node106_45 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,5)) (tr a (0,6)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-1) (m:=true) (c:=⟨-7,2,6⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7183 g))

private theorem shore24Node106_46 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,5)) (tr a (0,6)) (tr a (-3,4)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-3) (m:=true) (c:=⟨-6,1,6⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7184 g))

private theorem shore24Node106_47 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,5)) (tr a (0,6)) (tr a (-2,5)) := by
  apply checkedMove91 (k:=26) (u:=(0,4)) (t:=(0,6))
    (children:=[(-3,5),(-3,4)]) fit (by decide) (by decide)
  exact ⟨shore24Node106_13 fit, shore24Node106_12 fit, True.intro⟩

private theorem shore24Node106_48 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,5)) (tr a (0,4)) (tr a (-3,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-6,1,5⟩)
      fit (by decide) (by decide) (fun _ g => seat96_357 g))

private theorem shore24Node106_49 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,5)) (tr a (0,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-5,3,5⟩)
      fit (by decide) (by decide) (fun _ g => seat96_356 g))

private theorem shore24Node106_50 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,5)) (tr a (0,4)) (tr a (-3,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-7,2,5⟩)
      fit (by decide) (by decide) (fun _ g => seat96_370 g))

private theorem shore24Node106_51 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,5)) (tr a (0,6)) (tr a (-2,3)) := by
  apply checkedMove91 (k:=26) (u:=(1,5)) (t:=(0,4))
    (children:=[(-3,3),(-1,2),(-3,2)]) fit (by decide) (by decide)
  exact ⟨shore24Node106_50 fit, shore24Node106_49 fit, shore24Node106_48 fit, True.intro⟩

private theorem shore24Node106_52 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,5)) (tr a (-3,6)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-6,1,6⟩)
      fit (by decide) (by decide) (fun _ g => seat92_245 g))

private theorem shore24Node106_53 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,5)) (tr a (-3,6)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-4,1,6⟩)
      fit (by decide) (by decide) (fun _ g => seat93_16 g))

private theorem shore24Node106_54 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,5)) (tr a (-3,6)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=0) (m:=true) (c:=⟨-4,4,6⟩)
      fit (by decide) (by decide) (fun _ g => seat94_3 g))

private theorem shore24Node106_55 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,5)) (tr a (-3,6)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-6,2,6⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1893 g))

private theorem shore24Node106_56 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,5)) (tr a (-3,6)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-5,1,6⟩)
      fit (by decide) (by decide) (fun _ g => seat92_167 g))

private theorem shore24Node106_57 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,5)) (tr a (0,6)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=26) (u:=(1,5)) (t:=(-3,6))
    (children:=[(-2,3),(-1,2),(0,2),(-2,4),(-2,2)]) fit (by decide) (by decide)
  exact ⟨shore24Node106_56 fit, shore24Node106_55 fit, shore24Node106_54 fit, shore24Node106_53 fit, shore24Node106_52 fit, True.intro⟩

private theorem shore24Node106_58 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,5)) (tr a (0,6)) (tr a (-3,5)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-3) (m:=true) (c:=⟨-6,2,6⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7185 g))

theorem underWesternRoof106_2_4_0 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    After n 27 (tr a (1,3)) (tr a (0,6)) (tr a (-2,4)) := by
  apply checkedAfter91 (children:=[(-1,4),(-3,4),(-2,5),(-2,3),(-1,3),(-3,5)]) fit (by decide)
  exact ⟨shore24Node106_4 fit, shore24Node106_11 fit, shore24Node106_14 fit, shore24Node106_22 fit, shore24Node106_27 fit, shore24Node106_32 fit, True.intro⟩

theorem underWesternRoof106_2_4_1 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    After n 27 (tr a (1,4)) (tr a (0,6)) (tr a (-2,4)) := by
  apply checkedAfter91 (children:=[(-1,4),(-3,4),(-2,5),(-2,3),(-1,3),(-3,5)]) fit (by decide)
  exact ⟨shore24Node106_33 fit, shore24Node106_34 fit, shore24Node106_35 fit, shore24Node106_39 fit, shore24Node106_43 fit, shore24Node106_44 fit, True.intro⟩

theorem underWesternRoof106_2_4_2 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    After n 27 (tr a (1,5)) (tr a (0,6)) (tr a (-2,4)) := by
  apply checkedAfter91 (children:=[(-1,4),(-3,4),(-2,5),(-2,3),(-1,3),(-3,5)]) fit (by decide)
  exact ⟨shore24Node106_45 fit, shore24Node106_46 fit, shore24Node106_47 fit, shore24Node106_51 fit, shore24Node106_57 fit, shore24Node106_58 fit, True.intro⟩

#print axioms underWesternRoof106_2_4_0
#print axioms underWesternRoof106_2_4_1
#print axioms underWesternRoof106_2_4_2
end OMA.S_oeis_a225551.SolUpper106
