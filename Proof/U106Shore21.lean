import U91Base
import U91Graph02
import U91Graph04
import U91HighGraph00
import U91HighGraph01
import U91HighGraph13
import U91HighGraph16
import U91HighGraph17
import U93Rows0300
import U93Rows0400
import U93Rows0500
import U93Rows0501
import U93Rows0601
import U93Rows0602

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolUpper91 SolUpper93
open EdgeBridge (After tr)
set_option maxRecDepth 23000
set_option maxHeartbeats 13500000
set_option linter.unusedSimpArgs false

private theorem shore21Node106_0 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,0)) (tr a (-3,3)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,1,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2340 g))

private theorem shore21Node106_1 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (2,1)) (tr a (-3,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=0) (m:=true) (c:=⟨-2,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2335 g))

private theorem shore21Node106_2 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (2,1)) (tr a (-3,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=-1) (m:=true) (c:=⟨-3,2,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1688 g))

private theorem shore21Node106_3 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,0)) (tr a (-3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=25) (u:=(2,1)) (t:=(-3,3))
    (children:=[(-1,2),(0,1)]) fit (by decide) (by decide)
  exact ⟨shore21Node106_2 fit, shore21Node106_1 fit, True.intro⟩

private theorem shore21Node106_4 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,0)) (tr a (-3,3)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,4,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2338 g))

private theorem shore21Node106_5 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,0)) (tr a (-3,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,2,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2339 g))

private theorem shore21Node106_6 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (0,1)) (tr a (-3,3)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=-2) (m:=true) (c:=⟨-2,1,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_114 g))

private theorem shore21Node106_7 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,0)) (tr a (-3,3)) (tr a (-2,1)) := by
  apply checkedMove91 (k:=25) (u:=(0,1)) (t:=(-3,3))
    (children:=[(-2,0)]) fit (by decide) (by decide)
  exact ⟨shore21Node106_6 fit, True.intro⟩

private theorem shore21Node106_8 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,0)) (tr a (0,3)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=26) (u:=(1,0)) (t:=(-3,3))
    (children:=[(-2,1),(-1,2),(-1,0),(0,2),(-2,0)]) fit (by decide) (by decide)
  exact ⟨shore21Node106_7 fit, shore21Node106_5 fit, shore21Node106_4 fit, shore21Node106_3 fit, shore21Node106_0 fit, True.intro⟩

private theorem shore21Node106_9 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,0)) (tr a (-5,3)) (tr a (-4,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-4) (m:=true) (c:=⟨-5,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2516 g))

private theorem shore21Node106_10 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,0)) (tr a (-5,3)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2493 g))

private theorem shore21Node106_11 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,0)) (tr a (-5,3)) (tr a (-3,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,2,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2498 g))

private theorem shore21Node106_12 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,0)) (tr a (-5,3)) (tr a (-3,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,4,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2512 g))

private theorem shore21Node106_13 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,0)) (tr a (-5,3)) (tr a (-4,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-4) (m:=true) (c:=⟨-5,1,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2494 g))

private theorem shore21Node106_14 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,0)) (tr a (-5,3)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2492 g))

private theorem shore21Node106_15 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,0)) (tr a (0,3)) (tr a (-3,1)) := by
  apply checkedMove91 (k:=26) (u:=(1,0)) (t:=(-5,3))
    (children:=[(-2,1),(-4,1),(-3,2),(-3,0),(-2,2),(-4,0)]) fit (by decide) (by decide)
  exact ⟨shore21Node106_14 fit, shore21Node106_13 fit, shore21Node106_12 fit, shore21Node106_11 fit, shore21Node106_10 fit, shore21Node106_9 fit, True.intro⟩

private theorem shore21Node106_16 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,0)) (tr a (-4,3)) (tr a (-3,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2443 g))

private theorem shore21Node106_17 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,0)) (tr a (-4,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2441 g))

private theorem shore21Node106_18 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,0)) (tr a (-4,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2442 g))

private theorem shore21Node106_19 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,0)) (tr a (0,3)) (tr a (-2,2)) := by
  apply checkedMove91 (k:=26) (u:=(1,0)) (t:=(-4,3))
    (children:=[(-1,2),(-1,1),(-3,1)]) fit (by decide) (by decide)
  exact ⟨shore21Node106_18 fit, shore21Node106_17 fit, shore21Node106_16 fit, True.intro⟩

private theorem shore21Node106_20 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (1,0)) (tr a (-5,1)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=-2) (m:=true) (c:=⟨-3,3,2⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2337 g))

private theorem shore21Node106_21 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,0)) (tr a (0,1)) (tr a (-3,0)) := by
  apply checkedMove91 (k:=25) (u:=(1,0)) (t:=(-5,1))
    (children:=[(-2,0)]) fit (by decide) (by decide)
  exact ⟨shore21Node106_20 fit, True.intro⟩

private theorem shore21Node106_22 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,0)) (tr a (0,3)) (tr a (-2,0)) := by
  apply checkedMove91 (k:=26) (u:=(1,0)) (t:=(0,1))
    (children:=[(-3,0)]) fit (by decide) (by decide)
  exact ⟨shore21Node106_21 fit, True.intro⟩

private theorem shore21Node106_23 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,0)) (tr a (-2,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,1,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_921 g))

private theorem shore21Node106_24 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,0)) (tr a (0,3)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=26) (u:=(1,0)) (t:=(-2,3))
    (children:=[(-1,1)]) fit (by decide) (by decide)
  exact ⟨shore21Node106_23 fit, True.intro⟩

private theorem shore21Node106_25 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,0)) (tr a (-6,3)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,4,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_3840 g))

private theorem shore21Node106_26 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,0)) (tr a (-6,3)) (tr a (-3,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_3842 g))

private theorem shore21Node106_27 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,0)) (tr a (-6,3)) (tr a (-4,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-4) (m:=true) (c:=⟨-5,2,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_3843 g))

private theorem shore21Node106_28 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,0)) (tr a (-6,3)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,4,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_3841 g))

private theorem shore21Node106_29 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,0)) (tr a (0,3)) (tr a (-3,2)) := by
  apply checkedMove91 (k:=26) (u:=(1,0)) (t:=(-6,3))
    (children:=[(-2,2),(-4,2),(-3,1),(-2,1)]) fit (by decide) (by decide)
  exact ⟨shore21Node106_28 fit, shore21Node106_27 fit, shore21Node106_26 fit, shore21Node106_25 fit, True.intro⟩

private theorem shore21Node106_30 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-2,3)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,1,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_114 g))

private theorem shore21Node106_31 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,1)) (tr a (0,3)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=26) (u:=(1,1)) (t:=(-2,3))
    (children:=[(-1,0)]) fit (by decide) (by decide)
  exact ⟨shore21Node106_30 fit, True.intro⟩

private theorem shore21Node106_32 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-5,3)) (tr a (-4,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-4) (m:=true) (c:=⟨-5,2,3⟩)
      fit (by decide) (by decide) (fun _ g => seat91_408 g))

private theorem shore21Node106_33 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-5,3)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2421 g))

private theorem shore21Node106_34 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-5,3)) (tr a (-3,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,2,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2425 g))

private theorem shore21Node106_35 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-5,3)) (tr a (-3,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,4,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2444 g))

private theorem shore21Node106_36 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-5,3)) (tr a (-4,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-4) (m:=true) (c:=⟨-5,1,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1706 g))

private theorem shore21Node106_37 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-5,3)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2420 g))

private theorem shore21Node106_38 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,1)) (tr a (0,3)) (tr a (-3,1)) := by
  apply checkedMove91 (k:=26) (u:=(1,1)) (t:=(-5,3))
    (children:=[(-2,1),(-4,1),(-3,2),(-3,0),(-2,2),(-4,0)]) fit (by decide) (by decide)
  exact ⟨shore21Node106_37 fit, shore21Node106_36 fit, shore21Node106_35 fit, shore21Node106_34 fit, shore21Node106_33 fit, shore21Node106_32 fit, True.intro⟩

private theorem shore21Node106_39 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-5,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,4,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1686 g))

private theorem shore21Node106_40 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-5,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,4,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1689 g))

private theorem shore21Node106_41 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,1)) (tr a (0,3)) (tr a (-2,2)) := by
  apply checkedMove91 (k:=26) (u:=(1,1)) (t:=(-5,3))
    (children:=[(-1,2),(-3,2),(-2,1),(-1,1)]) fit (by decide) (by decide)
  exact ⟨shore21Node106_40 fit, shore21Node106_35 fit, shore21Node106_37 fit, shore21Node106_39 fit, True.intro⟩

private theorem shore21Node106_42 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-4,3)) (tr a (-3,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2341 g))

private theorem shore21Node106_43 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-4,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2335 g))

private theorem shore21Node106_44 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-4,3)) (tr a (-3,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,1,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1705 g))

private theorem shore21Node106_45 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,1)) (tr a (0,3)) (tr a (-2,0)) := by
  apply checkedMove91 (k:=26) (u:=(1,1)) (t:=(-4,3))
    (children:=[(-3,0),(-1,1),(-3,1)]) fit (by decide) (by decide)
  exact ⟨shore21Node106_44 fit, shore21Node106_43 fit, shore21Node106_42 fit, True.intro⟩

private theorem shore21Node106_46 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-4,3)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,2,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1704 g))

private theorem shore21Node106_47 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,1)) (tr a (0,3)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=26) (u:=(1,1)) (t:=(-4,3))
    (children:=[(-2,0),(-1,1)]) fit (by decide) (by decide)
  exact ⟨shore21Node106_46 fit, shore21Node106_43 fit, True.intro⟩

private theorem shore21Node106_48 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-6,3)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,4,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2489 g))

private theorem shore21Node106_49 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-6,3)) (tr a (-3,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2491 g))

private theorem shore21Node106_50 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-6,3)) (tr a (-4,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-4) (m:=true) (c:=⟨-5,2,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2495 g))

private theorem shore21Node106_51 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-6,3)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,4,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2490 g))

private theorem shore21Node106_52 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,1)) (tr a (0,3)) (tr a (-3,2)) := by
  apply checkedMove91 (k:=26) (u:=(1,1)) (t:=(-6,3))
    (children:=[(-2,2),(-4,2),(-3,1),(-2,1)]) fit (by decide) (by decide)
  exact ⟨shore21Node106_51 fit, shore21Node106_50 fit, shore21Node106_49 fit, shore21Node106_48 fit, True.intro⟩

private theorem shore21Node106_53 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-2,3)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=0) (m:=true) (c:=⟨-1,2,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_21 g))

private theorem shore21Node106_54 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-2,3)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,1,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_22 g))

private theorem shore21Node106_55 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,2)) (tr a (0,3)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=26) (u:=(1,2)) (t:=(-2,3))
    (children:=[(-1,0),(0,0)]) fit (by decide) (by decide)
  exact ⟨shore21Node106_54 fit, shore21Node106_53 fit, True.intro⟩

private theorem shore21Node106_56 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-5,3)) (tr a (-4,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-4) (m:=true) (c:=⟨-5,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2346 g))

private theorem shore21Node106_57 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-5,3)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2360 g))

private theorem shore21Node106_58 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-5,3)) (tr a (-3,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,2,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2334 g))

private theorem shore21Node106_59 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-5,3)) (tr a (-3,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,4,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2342 g))

private theorem shore21Node106_60 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-5,3)) (tr a (-4,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-4) (m:=true) (c:=⟨-5,1,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1665 g))

private theorem shore21Node106_61 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-5,3)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-4,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat91_224 g))

private theorem shore21Node106_62 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,2)) (tr a (0,3)) (tr a (-3,1)) := by
  apply checkedMove91 (k:=26) (u:=(1,2)) (t:=(-5,3))
    (children:=[(-2,1),(-4,1),(-3,2),(-3,0),(-2,2),(-4,0)]) fit (by decide) (by decide)
  exact ⟨shore21Node106_61 fit, shore21Node106_60 fit, shore21Node106_59 fit, shore21Node106_58 fit, shore21Node106_57 fit, shore21Node106_56 fit, True.intro⟩

private theorem shore21Node106_63 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-4,3)) (tr a (-3,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_923 g))

private theorem shore21Node106_64 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-4,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_894 g))

private theorem shore21Node106_65 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-4,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_916 g))

private theorem shore21Node106_66 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,2)) (tr a (0,3)) (tr a (-2,2)) := by
  apply checkedMove91 (k:=26) (u:=(1,2)) (t:=(-4,3))
    (children:=[(-1,2),(-1,1),(-3,1)]) fit (by decide) (by decide)
  exact ⟨shore21Node106_65 fit, shore21Node106_64 fit, shore21Node106_63 fit, True.intro⟩

private theorem shore21Node106_67 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-4,3)) (tr a (-3,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,1,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_899 g))

private theorem shore21Node106_68 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,2)) (tr a (0,3)) (tr a (-2,0)) := by
  apply checkedMove91 (k:=26) (u:=(1,2)) (t:=(-4,3))
    (children:=[(-3,0),(-1,1),(-3,1)]) fit (by decide) (by decide)
  exact ⟨shore21Node106_67 fit, shore21Node106_64 fit, shore21Node106_63 fit, True.intro⟩

private theorem shore21Node106_69 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-4,3)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,2,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_898 g))

private theorem shore21Node106_70 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-4,3)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=0) (m:=true) (c:=⟨-2,4,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1349 g))

private theorem shore21Node106_71 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,2)) (tr a (0,3)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=26) (u:=(1,2)) (t:=(-4,3))
    (children:=[(0,0),(-2,0),(-1,1)]) fit (by decide) (by decide)
  exact ⟨shore21Node106_70 fit, shore21Node106_69 fit, shore21Node106_64 fit, True.intro⟩

private theorem shore21Node106_72 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-6,3)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,4,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2417 g))

private theorem shore21Node106_73 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-6,3)) (tr a (-3,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2419 g))

private theorem shore21Node106_74 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-6,3)) (tr a (-4,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-4) (m:=true) (c:=⟨-5,2,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2422 g))

private theorem shore21Node106_75 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-6,3)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,4,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2418 g))

private theorem shore21Node106_76 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,2)) (tr a (0,3)) (tr a (-3,2)) := by
  apply checkedMove91 (k:=26) (u:=(1,2)) (t:=(-6,3))
    (children:=[(-2,2),(-4,2),(-3,1),(-2,1)]) fit (by decide) (by decide)
  exact ⟨shore21Node106_75 fit, shore21Node106_74 fit, shore21Node106_73 fit, shore21Node106_72 fit, True.intro⟩

theorem underWesternRoof106_2_1_0 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    After n 27 (tr a (1,0)) (tr a (0,3)) (tr a (-2,1)) := by
  apply checkedAfter91 (children:=[(-1,1),(-3,1),(-2,2),(-2,0),(-1,0),(-3,2)]) fit (by decide)
  exact ⟨shore21Node106_8 fit, shore21Node106_15 fit, shore21Node106_19 fit, shore21Node106_22 fit, shore21Node106_24 fit, shore21Node106_29 fit, True.intro⟩

theorem underWesternRoof106_2_1_1 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    After n 27 (tr a (1,1)) (tr a (0,3)) (tr a (-2,1)) := by
  apply checkedAfter91 (children:=[(-1,1),(-3,1),(-2,2),(-2,0),(-1,0),(-3,2)]) fit (by decide)
  exact ⟨shore21Node106_31 fit, shore21Node106_38 fit, shore21Node106_41 fit, shore21Node106_45 fit, shore21Node106_47 fit, shore21Node106_52 fit, True.intro⟩

theorem underWesternRoof106_2_1_2 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    After n 27 (tr a (1,2)) (tr a (0,3)) (tr a (-2,1)) := by
  apply checkedAfter91 (children:=[(-1,1),(-3,1),(-2,2),(-2,0),(-1,0),(-3,2)]) fit (by decide)
  exact ⟨shore21Node106_55 fit, shore21Node106_62 fit, shore21Node106_66 fit, shore21Node106_68 fit, shore21Node106_71 fit, shore21Node106_76 fit, True.intro⟩

#print axioms underWesternRoof106_2_1_0
#print axioms underWesternRoof106_2_1_1
#print axioms underWesternRoof106_2_1_2
end OMA.S_oeis_a225551.SolUpper106
