import U91Base
import U92Plan06
import U92Plan08
import U92Plan09
import U93Rows1303
import U93Rows1400
import U93Rows1402
import U93Rows1403
import U93Rows1500
import U93Rows1501
import U93Rows1502
import U93Rows1600
import U93Rows1601
import U93Rows1602
import U93Rows1700
import U93Rows1701
import U93Rows1800
import U93Rows1801
import U93Rows1900
import U93Rows1901
import U96Foot1400

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolUpper91 SolUpper92 SolUpper93 SolUpper96
open EdgeBridge (After tr)
set_option maxRecDepth 23000
set_option maxHeartbeats 13500000
set_option linter.unusedSimpArgs false

private theorem shore28Node106_0 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,7)) (tr a (1,9)) (tr a (-2,7)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-9,5,9⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7210 g))

private theorem shore28Node106_1 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,7)) (tr a (1,9)) (tr a (-2,8)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-8,5,9⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7211 g))

private theorem shore28Node106_2 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,7)) (tr a (0,10)) (tr a (-1,8)) := by
  apply checkedMove91 (k:=26) (u:=(1,7)) (t:=(1,9))
    (children:=[(-2,8),(-2,7)]) fit (by decide) (by decide)
  exact ⟨shore28Node106_1 fit, shore28Node106_0 fit, True.intro⟩

private theorem shore28Node106_3 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,7)) (tr a (-4,10)) (tr a (-2,7)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-10,5,11⟩)
      fit (by decide) (by decide) (fun _ g => seat93_6677 g))

private theorem shore28Node106_4 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,7)) (tr a (-4,10)) (tr a (-2,9)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-9,6,10⟩)
      fit (by decide) (by decide) (fun _ g => seat93_483 g))

private theorem shore28Node106_5 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,7)) (tr a (-4,10)) (tr a (-3,7)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-11,8,11⟩)
      fit (by decide) (by decide) (fun _ g => seat93_6680 g))

private theorem shore28Node106_6 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,7)) (tr a (0,10)) (tr a (-3,8)) := by
  apply checkedMove91 (k:=26) (u:=(1,7)) (t:=(-4,10))
    (children:=[(-3,7),(-2,9),(-2,7)]) fit (by decide) (by decide)
  exact ⟨shore28Node106_5 fit, shore28Node106_4 fit, shore28Node106_3 fit, True.intro⟩

private theorem shore28Node106_7 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,7)) (tr a (0,10)) (tr a (-3,8)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-10,7,11⟩)
      fit (by decide) (by decide) (fun _ g => seat93_1455 g))

private theorem shore28Node106_8 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,7)) (tr a (0,10)) (tr a (-3,9)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-9,7,10⟩)
      fit (by decide) (by decide) (fun _ g => seat93_1456 g))

private theorem shore28Node106_9 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,7)) (tr a (0,10)) (tr a (-2,9)) := by
  apply checkedMove91 (k:=26) (u:=(0,7)) (t:=(0,10))
    (children:=[(-3,9),(-3,8)]) fit (by decide) (by decide)
  exact ⟨shore28Node106_8 fit, shore28Node106_7 fit, True.intro⟩

private theorem shore28Node106_10 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,7)) (tr a (0,8)) (tr a (-3,6)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-9,4,9⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7208 g))

private theorem shore28Node106_11 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,7)) (tr a (0,8)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-8,5,8⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7207 g))

private theorem shore28Node106_12 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,7)) (tr a (0,8)) (tr a (-3,7)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-9,4,9⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7209 g))

private theorem shore28Node106_13 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,7)) (tr a (0,10)) (tr a (-2,7)) := by
  apply checkedMove91 (k:=26) (u:=(1,7)) (t:=(0,8))
    (children:=[(-3,7),(-1,6),(-3,6)]) fit (by decide) (by decide)
  exact ⟨shore28Node106_12 fit, shore28Node106_11 fit, shore28Node106_10 fit, True.intro⟩

private theorem shore28Node106_14 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,7)) (tr a (-3,10)) (tr a (-2,6)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-8,4,10⟩)
      fit (by decide) (by decide) (fun _ g => seat93_491 g))

private theorem shore28Node106_15 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,7)) (tr a (-3,10)) (tr a (-2,8)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-10,5,10⟩)
      fit (by decide) (by decide) (fun _ g => seat93_370 g))

private theorem shore28Node106_16 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,7)) (tr a (-3,10)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-8,4,10⟩)
      fit (by decide) (by decide) (fun _ g => seat92_693 g))

private theorem shore28Node106_17 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,7)) (tr a (-3,10)) (tr a (-2,7)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-9,6,10⟩)
      fit (by decide) (by decide) (fun _ g => seat92_946 g))

private theorem shore28Node106_18 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,7)) (tr a (0,10)) (tr a (-1,7)) := by
  apply checkedMove91 (k:=26) (u:=(1,7)) (t:=(-3,10))
    (children:=[(-2,7),(-1,6),(-2,8),(-2,6)]) fit (by decide) (by decide)
  exact ⟨shore28Node106_17 fit, shore28Node106_16 fit, shore28Node106_15 fit, shore28Node106_14 fit, True.intro⟩

private theorem shore28Node106_19 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,7)) (tr a (-5,10)) (tr a (-4,8)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-4) (m:=true) (c:=⟨-12,8,11⟩)
      fit (by decide) (by decide) (fun _ g => seat93_3774 g))

private theorem shore28Node106_20 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,7)) (tr a (-5,10)) (tr a (-2,8)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-8,5,10⟩)
      fit (by decide) (by decide) (fun _ g => seat93_379 g))

private theorem shore28Node106_21 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,7)) (tr a (-5,10)) (tr a (-2,9)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-8,7,10⟩)
      fit (by decide) (by decide) (fun _ g => seat93_380 g))

private theorem shore28Node106_22 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,7)) (tr a (0,10)) (tr a (-3,9)) := by
  apply checkedMove91 (k:=26) (u:=(1,7)) (t:=(-5,10))
    (children:=[(-2,9),(-2,8),(-4,8)]) fit (by decide) (by decide)
  exact ⟨shore28Node106_21 fit, shore28Node106_20 fit, shore28Node106_19 fit, True.intro⟩

private theorem shore28Node106_23 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,8)) (tr a (0,10)) (tr a (-1,8)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-1) (m:=true) (c:=⟨-10,6,10⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2794 g))

private theorem shore28Node106_24 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,8)) (tr a (0,10)) (tr a (-3,8)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-3) (m:=true) (c:=⟨-11,6,12⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2795 g))

private theorem shore28Node106_25 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,8)) (tr a (0,10)) (tr a (-2,9)) := by
  apply checkedMove91 (k:=26) (u:=(0,7)) (t:=(0,10))
    (children:=[(-3,9),(-3,8)]) fit (by decide) (by decide)
  exact ⟨shore28Node106_8 fit, shore28Node106_7 fit, True.intro⟩

private theorem shore28Node106_26 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,8)) (tr a (0,8)) (tr a (-3,6)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-11,7,12⟩)
      fit (by decide) (by decide) (fun _ g => seat93_1424 g))

private theorem shore28Node106_27 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,8)) (tr a (0,8)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-8,6,8⟩)
      fit (by decide) (by decide) (fun _ g => seat93_1351 g))

private theorem shore28Node106_28 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,8)) (tr a (0,8)) (tr a (-3,7)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-12,5,12⟩)
      fit (by decide) (by decide) (fun _ g => seat93_1428 g))

private theorem shore28Node106_29 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,8)) (tr a (0,10)) (tr a (-2,7)) := by
  apply checkedMove91 (k:=26) (u:=(1,8)) (t:=(0,8))
    (children:=[(-3,7),(-1,6),(-3,6)]) fit (by decide) (by decide)
  exact ⟨shore28Node106_28 fit, shore28Node106_27 fit, shore28Node106_26 fit, True.intro⟩

private theorem shore28Node106_30 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,8)) (tr a (-2,10)) (tr a (0,6)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=0) (m:=true) (c:=⟨-9,5,10⟩)
      fit (by decide) (by decide) (fun _ g => seat92_859 g))

private theorem shore28Node106_31 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,8)) (tr a (-2,10)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-9,5,10⟩)
      fit (by decide) (by decide) (fun _ g => seat93_500 g))

private theorem shore28Node106_32 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,8)) (tr a (-2,10)) (tr a (-1,8)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-7,5,10⟩)
      fit (by decide) (by decide) (fun _ g => seat92_861 g))

private theorem shore28Node106_33 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,8)) (tr a (0,10)) (tr a (-1,7)) := by
  apply checkedMove91 (k:=26) (u:=(1,8)) (t:=(-2,10))
    (children:=[(-1,8),(-1,6),(0,6)]) fit (by decide) (by decide)
  exact ⟨shore28Node106_32 fit, shore28Node106_31 fit, shore28Node106_30 fit, True.intro⟩

private theorem shore28Node106_34 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,8)) (tr a (0,10)) (tr a (-3,9)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-3) (m:=true) (c:=⟨-12,9,12⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2796 g))

private theorem shore28Node106_35 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,9)) (tr a (0,10)) (tr a (-1,8)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-1) (m:=true) (c:=⟨-11,7,11⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7294 g))

private theorem shore28Node106_36 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,9)) (tr a (0,10)) (tr a (-3,8)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-3) (m:=true) (c:=⟨-13,6,13⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7295 g))

private theorem shore28Node106_37 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,8)) (tr a (0,10)) (tr a (-3,8)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-11,8,12⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7264 g))

private theorem shore28Node106_38 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,8)) (tr a (0,10)) (tr a (-3,9)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-10,7,10⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7265 g))

private theorem shore28Node106_39 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,9)) (tr a (0,10)) (tr a (-2,9)) := by
  apply checkedMove91 (k:=26) (u:=(0,8)) (t:=(0,10))
    (children:=[(-3,9),(-3,8)]) fit (by decide) (by decide)
  exact ⟨shore28Node106_38 fit, shore28Node106_37 fit, True.intro⟩

private theorem shore28Node106_40 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,9)) (tr a (-3,10)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-11,8,12⟩)
      fit (by decide) (by decide) (fun _ g => seat93_4681 g))

private theorem shore28Node106_41 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,9)) (tr a (-3,10)) (tr a (-2,6)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-10,9,13⟩)
      fit (by decide) (by decide) (fun _ g => seat93_4771 g))

private theorem shore28Node106_42 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,9)) (tr a (-3,10)) (tr a (-2,8)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-10,5,10⟩)
      fit (by decide) (by decide) (fun _ g => seat93_274 g))

private theorem shore28Node106_43 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,9)) (tr a (-3,10)) (tr a (-1,7)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-9,7,10⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2233 g))

private theorem shore28Node106_44 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,9)) (tr a (0,10)) (tr a (-2,7)) := by
  apply checkedMove91 (k:=26) (u:=(1,9)) (t:=(-3,10))
    (children:=[(-1,7),(-2,8),(-2,6),(-1,6)]) fit (by decide) (by decide)
  exact ⟨shore28Node106_43 fit, shore28Node106_42 fit, shore28Node106_41 fit, shore28Node106_40 fit, True.intro⟩

private theorem shore28Node106_45 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,9)) (tr a (-3,7)) (tr a (0,6)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=0) (m:=true) (c:=⟨-10,5,9⟩)
      fit (by decide) (by decide) (fun _ g => seat96_1826 g))

private theorem shore28Node106_46 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,9)) (tr a (-3,7)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-9,7,9⟩)
      fit (by decide) (by decide) (fun _ g => seat93_3041 g))

private theorem shore28Node106_47 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (1,9)) (tr a (-3,9)) (tr a (-2,7)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=-2) (m:=true) (c:=⟨-10,6,9⟩)
      fit (by decide) (by decide) (fun _ g => seat93_4840 g))

private theorem shore28Node106_48 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (1,9)) (tr a (-3,9)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=0) (m:=true) (c:=⟨-9,7,9⟩)
      fit (by decide) (by decide) (fun _ g => seat93_4839 g))

private theorem shore28Node106_49 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,9)) (tr a (-3,7)) (tr a (-1,8)) := by
  apply checkedMove91 (k:=25) (u:=(1,9)) (t:=(-3,9))
    (children:=[(0,7),(-2,7)]) fit (by decide) (by decide)
  exact ⟨shore28Node106_48 fit, shore28Node106_47 fit, True.intro⟩

private theorem shore28Node106_50 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,9)) (tr a (0,10)) (tr a (-1,7)) := by
  apply checkedMove91 (k:=26) (u:=(1,9)) (t:=(-3,7))
    (children:=[(-1,8),(-1,6),(0,6)]) fit (by decide) (by decide)
  exact ⟨shore28Node106_49 fit, shore28Node106_46 fit, shore28Node106_45 fit, True.intro⟩

private theorem shore28Node106_51 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,9)) (tr a (0,10)) (tr a (-3,9)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-3) (m:=true) (c:=⟨-13,9,13⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7296 g))

theorem underWesternRoof106_2_8_0 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    After n 27 (tr a (1,7)) (tr a (0,10)) (tr a (-2,8)) := by
  apply checkedAfter91 (children:=[(-1,8),(-3,8),(-2,9),(-2,7),(-1,7),(-3,9)]) fit (by decide)
  exact ⟨shore28Node106_2 fit, shore28Node106_6 fit, shore28Node106_9 fit, shore28Node106_13 fit, shore28Node106_18 fit, shore28Node106_22 fit, True.intro⟩

theorem underWesternRoof106_2_8_1 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    After n 27 (tr a (1,8)) (tr a (0,10)) (tr a (-2,8)) := by
  apply checkedAfter91 (children:=[(-1,8),(-3,8),(-2,9),(-2,7),(-1,7),(-3,9)]) fit (by decide)
  exact ⟨shore28Node106_23 fit, shore28Node106_24 fit, shore28Node106_25 fit, shore28Node106_29 fit, shore28Node106_33 fit, shore28Node106_34 fit, True.intro⟩

theorem underWesternRoof106_2_8_2 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    After n 27 (tr a (1,9)) (tr a (0,10)) (tr a (-2,8)) := by
  apply checkedAfter91 (children:=[(-1,8),(-3,8),(-2,9),(-2,7),(-1,7),(-3,9)]) fit (by decide)
  exact ⟨shore28Node106_35 fit, shore28Node106_36 fit, shore28Node106_39 fit, shore28Node106_44 fit, shore28Node106_50 fit, shore28Node106_51 fit, True.intro⟩

#print axioms underWesternRoof106_2_8_0
#print axioms underWesternRoof106_2_8_1
#print axioms underWesternRoof106_2_8_2
end OMA.S_oeis_a225551.SolUpper106
