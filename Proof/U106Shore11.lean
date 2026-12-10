import U91Base
import U91HighGraph13
import U91HighGraph16
import U91HighGraph17
import U93Rows0300
import U93Rows0400
import U93Rows0500
import U93Rows0501
import U93Rows0601

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolUpper91 SolUpper93
open EdgeBridge (After tr)
set_option maxRecDepth 23000
set_option maxHeartbeats 13500000
set_option linter.unusedSimpArgs false

private theorem shore11Node106_0 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,0)) (tr a (-2,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,1,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_921 g))

private theorem shore11Node106_1 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,0)) (tr a (0,3)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=26) (u:=(1,0)) (t:=(-2,3))
    (children:=[(-1,1)]) fit (by decide) (by decide)
  exact ⟨shore11Node106_0 fit, True.intro⟩

private theorem shore11Node106_2 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,0)) (tr a (-4,3)) (tr a (-3,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2443 g))

private theorem shore11Node106_3 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,0)) (tr a (-4,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2441 g))

private theorem shore11Node106_4 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,0)) (tr a (-4,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2442 g))

private theorem shore11Node106_5 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,0)) (tr a (0,3)) (tr a (-2,2)) := by
  apply checkedMove91 (k:=26) (u:=(1,0)) (t:=(-4,3))
    (children:=[(-1,2),(-1,1),(-3,1)]) fit (by decide) (by decide)
  exact ⟨shore11Node106_4 fit, shore11Node106_3 fit, shore11Node106_2 fit, True.intro⟩

private theorem shore11Node106_6 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (1,0)) (tr a (-5,1)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=-2) (m:=true) (c:=⟨-3,3,2⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2337 g))

private theorem shore11Node106_7 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,0)) (tr a (0,1)) (tr a (-3,0)) := by
  apply checkedMove91 (k:=25) (u:=(1,0)) (t:=(-5,1))
    (children:=[(-2,0)]) fit (by decide) (by decide)
  exact ⟨shore11Node106_6 fit, True.intro⟩

private theorem shore11Node106_8 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,0)) (tr a (0,3)) (tr a (-2,0)) := by
  apply checkedMove91 (k:=26) (u:=(1,0)) (t:=(0,1))
    (children:=[(-3,0)]) fit (by decide) (by decide)
  exact ⟨shore11Node106_7 fit, True.intro⟩

private theorem shore11Node106_9 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-4,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2335 g))

private theorem shore11Node106_10 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-4,3)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,2,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1704 g))

private theorem shore11Node106_11 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,1)) (tr a (0,3)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=26) (u:=(1,1)) (t:=(-4,3))
    (children:=[(-2,0),(-1,1)]) fit (by decide) (by decide)
  exact ⟨shore11Node106_10 fit, shore11Node106_9 fit, True.intro⟩

private theorem shore11Node106_12 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-5,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,4,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1686 g))

private theorem shore11Node106_13 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-5,3)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2420 g))

private theorem shore11Node106_14 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-5,3)) (tr a (-3,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,4,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2444 g))

private theorem shore11Node106_15 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-5,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,4,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1689 g))

private theorem shore11Node106_16 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,1)) (tr a (0,3)) (tr a (-2,2)) := by
  apply checkedMove91 (k:=26) (u:=(1,1)) (t:=(-5,3))
    (children:=[(-1,2),(-3,2),(-2,1),(-1,1)]) fit (by decide) (by decide)
  exact ⟨shore11Node106_15 fit, shore11Node106_14 fit, shore11Node106_13 fit, shore11Node106_12 fit, True.intro⟩

private theorem shore11Node106_17 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-4,3)) (tr a (-3,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2341 g))

private theorem shore11Node106_18 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-4,3)) (tr a (-3,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,1,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1705 g))

private theorem shore11Node106_19 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,1)) (tr a (0,3)) (tr a (-2,0)) := by
  apply checkedMove91 (k:=26) (u:=(1,1)) (t:=(-4,3))
    (children:=[(-3,0),(-1,1),(-3,1)]) fit (by decide) (by decide)
  exact ⟨shore11Node106_18 fit, shore11Node106_9 fit, shore11Node106_17 fit, True.intro⟩

private theorem shore11Node106_20 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-4,3)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_894 g))

private theorem shore11Node106_21 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-4,3)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,2,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_898 g))

private theorem shore11Node106_22 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-4,3)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=0) (m:=true) (c:=⟨-2,4,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1349 g))

private theorem shore11Node106_23 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,2)) (tr a (0,3)) (tr a (-1,0)) := by
  apply checkedMove91 (k:=26) (u:=(1,2)) (t:=(-4,3))
    (children:=[(0,0),(-2,0),(-1,1)]) fit (by decide) (by decide)
  exact ⟨shore11Node106_22 fit, shore11Node106_21 fit, shore11Node106_20 fit, True.intro⟩

private theorem shore11Node106_24 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-4,3)) (tr a (-3,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_923 g))

private theorem shore11Node106_25 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-4,3)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,3,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_916 g))

private theorem shore11Node106_26 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,2)) (tr a (0,3)) (tr a (-2,2)) := by
  apply checkedMove91 (k:=26) (u:=(1,2)) (t:=(-4,3))
    (children:=[(-1,2),(-1,1),(-3,1)]) fit (by decide) (by decide)
  exact ⟨shore11Node106_25 fit, shore11Node106_20 fit, shore11Node106_24 fit, True.intro⟩

private theorem shore11Node106_27 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-4,3)) (tr a (-3,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,1,3⟩)
      fit (by decide) (by decide) (fun _ g => seat93_899 g))

private theorem shore11Node106_28 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,2)) (tr a (0,3)) (tr a (-2,0)) := by
  apply checkedMove91 (k:=26) (u:=(1,2)) (t:=(-4,3))
    (children:=[(-3,0),(-1,1),(-3,1)]) fit (by decide) (by decide)
  exact ⟨shore11Node106_27 fit, shore11Node106_20 fit, shore11Node106_24 fit, True.intro⟩

theorem underWesternRoof106_1_1_0 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    After n 27 (tr a (1,0)) (tr a (0,3)) (tr a (-1,1)) := by
  apply checkedAfter91 (children:=[(-1,0),(-2,2),(-2,0)]) fit (by decide)
  exact ⟨shore11Node106_1 fit, shore11Node106_5 fit, shore11Node106_8 fit, True.intro⟩

theorem underWesternRoof106_1_1_1 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    After n 27 (tr a (1,1)) (tr a (0,3)) (tr a (-1,1)) := by
  apply checkedAfter91 (children:=[(-1,0),(-2,2),(-2,0)]) fit (by decide)
  exact ⟨shore11Node106_11 fit, shore11Node106_16 fit, shore11Node106_19 fit, True.intro⟩

theorem underWesternRoof106_1_1_2 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    After n 27 (tr a (1,2)) (tr a (0,3)) (tr a (-1,1)) := by
  apply checkedAfter91 (children:=[(-1,0),(-2,2),(-2,0)]) fit (by decide)
  exact ⟨shore11Node106_23 fit, shore11Node106_26 fit, shore11Node106_28 fit, True.intro⟩

#print axioms underWesternRoof106_1_1_0
#print axioms underWesternRoof106_1_1_1
#print axioms underWesternRoof106_1_1_2
end OMA.S_oeis_a225551.SolUpper106
