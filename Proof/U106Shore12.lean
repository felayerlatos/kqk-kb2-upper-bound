import U91Base
import U91HighGraph00
import U91HighGraph01
import U91HighGraph12
import U91HighGraph17
import U91HighGraph24
import U93Rows0200
import U93Rows0300
import U93Rows0400
import U93Rows0401
import U93Rows0501
import U93Rows0600
import U93Rows0701
import U93Rows0702
import U96Foot0500

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolUpper91 SolUpper93 SolUpper96
open EdgeBridge (After tr)
set_option maxRecDepth 23000
set_option maxHeartbeats 13500000
set_option linter.unusedSimpArgs false

private theorem shore12Node106_0 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-3,4)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,1,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_932 g))

private theorem shore12Node106_1 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-3,4)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,1,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_933 g))

private theorem shore12Node106_2 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-3,4)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,2,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_929 g))

private theorem shore12Node106_3 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-3,4)) (tr a (-2,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,1,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2539 g))

private theorem shore12Node106_4 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,1)) (tr a (0,4)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=26) (u:=(1,1)) (t:=(-3,4))
    (children:=[(-2,1),(-1,0),(-2,2),(-2,0)]) fit (by decide) (by decide)
  exact ⟨shore12Node106_3 fit, shore12Node106_2 fit, shore12Node106_1 fit, shore12Node106_0 fit, True.intro⟩

private theorem shore12Node106_5 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-5,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,4,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_3953 g))

private theorem shore12Node106_6 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-5,4)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,3,4⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1708 g))

private theorem shore12Node106_7 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-5,4)) (tr a (-3,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,2,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_3956 g))

private theorem shore12Node106_8 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-5,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-3,4,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_3955 g))

private theorem shore12Node106_9 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,1)) (tr a (0,4)) (tr a (-2,3)) := by
  apply checkedMove91 (k:=26) (u:=(1,1)) (t:=(-5,4))
    (children:=[(-1,3),(-3,3),(-2,2),(-1,2)]) fit (by decide) (by decide)
  exact ⟨shore12Node106_8 fit, shore12Node106_7 fit, shore12Node106_6 fit, shore12Node106_5 fit, True.intro⟩

private theorem shore12Node106_10 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,1)) (tr a (-3,4)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,2,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_930 g))

private theorem shore12Node106_11 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,1)) (tr a (0,4)) (tr a (-2,1)) := by
  apply checkedMove91 (k:=26) (u:=(1,1)) (t:=(-3,4))
    (children:=[(-1,1),(-2,2),(-2,0),(-1,0)]) fit (by decide) (by decide)
  exact ⟨shore12Node106_10 fit, shore12Node106_1 fit, shore12Node106_0 fit, shore12Node106_2 fit, True.intro⟩

private theorem shore12Node106_12 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-2,4)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=0) (m:=true) (c:=⟨-1,2,4⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_0 g))

private theorem shore12Node106_13 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-2,4)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,1,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_910 g))

private theorem shore12Node106_14 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-2,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,2,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_911 g))

private theorem shore12Node106_15 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,2)) (tr a (0,4)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=26) (u:=(1,2)) (t:=(-2,4))
    (children:=[(-1,2),(-1,0),(0,0)]) fit (by decide) (by decide)
  exact ⟨shore12Node106_14 fit, shore12Node106_13 fit, shore12Node106_12 fit, True.intro⟩

private theorem shore12Node106_16 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-5,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,4,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_3870 g))

private theorem shore12Node106_17 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-5,4)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,4,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_924 g))

private theorem shore12Node106_18 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-5,4)) (tr a (-3,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,2,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2527 g))

private theorem shore12Node106_19 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-5,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,4,4⟩)
      fit (by decide) (by decide) (fun _ g => seat93_3871 g))

private theorem shore12Node106_20 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,2)) (tr a (0,4)) (tr a (-2,3)) := by
  apply checkedMove91 (k:=26) (u:=(1,2)) (t:=(-5,4))
    (children:=[(-1,3),(-3,3),(-2,2),(-1,2)]) fit (by decide) (by decide)
  exact ⟨shore12Node106_19 fit, shore12Node106_18 fit, shore12Node106_17 fit, shore12Node106_16 fit, True.intro⟩

private theorem shore12Node106_21 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-3,4)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,2,4⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_128 g))

private theorem shore12Node106_22 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-3,4)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,1,4⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_131 g))

private theorem shore12Node106_23 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-3,4)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,1,4⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1233 g))

private theorem shore12Node106_24 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,2)) (tr a (-3,4)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,2,4⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_129 g))

private theorem shore12Node106_25 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,2)) (tr a (0,4)) (tr a (-2,1)) := by
  apply checkedMove91 (k:=26) (u:=(1,2)) (t:=(-3,4))
    (children:=[(-1,1),(-2,2),(-2,0),(-1,0)]) fit (by decide) (by decide)
  exact ⟨shore12Node106_24 fit, shore12Node106_23 fit, shore12Node106_22 fit, shore12Node106_21 fit, True.intro⟩

private theorem shore12Node106_26 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,3)) (tr a (0,4)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-1) (m:=true) (c:=⟨-4,1,4⟩)
      fit (by decide) (by decide) (fun _ g => seat96_969 g))

private theorem shore12Node106_27 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-4,4)) (tr a (-3,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-4,1,4⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_2452 g))

private theorem shore12Node106_28 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-4,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-4,3,4⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1232 g))

private theorem shore12Node106_29 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-4,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,3,4⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_2449 g))

private theorem shore12Node106_30 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,3)) (tr a (0,4)) (tr a (-2,3)) := by
  apply checkedMove91 (k:=26) (u:=(1,3)) (t:=(-4,4))
    (children:=[(-1,3),(-1,2),(-3,2)]) fit (by decide) (by decide)
  exact ⟨shore12Node106_29 fit, shore12Node106_28 fit, shore12Node106_27 fit, True.intro⟩

private theorem shore12Node106_31 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-3,4)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-3,2,4⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1236 g))

private theorem shore12Node106_32 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-3,4)) (tr a (-2,0)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,1,4⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1238 g))

private theorem shore12Node106_33 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-3,4)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-3,1,4⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_121 g))

private theorem shore12Node106_34 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,3)) (tr a (-3,4)) (tr a (-1,1)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-2,2,4⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1237 g))

private theorem shore12Node106_35 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,3)) (tr a (0,4)) (tr a (-2,1)) := by
  apply checkedMove91 (k:=26) (u:=(1,3)) (t:=(-3,4))
    (children:=[(-1,1),(-2,2),(-2,0),(-1,0)]) fit (by decide) (by decide)
  exact ⟨shore12Node106_34 fit, shore12Node106_33 fit, shore12Node106_32 fit, shore12Node106_31 fit, True.intro⟩

theorem underWesternRoof106_1_2_0 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    After n 27 (tr a (1,1)) (tr a (0,4)) (tr a (-1,2)) := by
  apply checkedAfter91 (children:=[(-1,1),(-2,3),(-2,1)]) fit (by decide)
  exact ⟨shore12Node106_4 fit, shore12Node106_9 fit, shore12Node106_11 fit, True.intro⟩

theorem underWesternRoof106_1_2_1 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    After n 27 (tr a (1,2)) (tr a (0,4)) (tr a (-1,2)) := by
  apply checkedAfter91 (children:=[(-1,1),(-2,3),(-2,1)]) fit (by decide)
  exact ⟨shore12Node106_15 fit, shore12Node106_20 fit, shore12Node106_25 fit, True.intro⟩

theorem underWesternRoof106_1_2_2 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    After n 27 (tr a (1,3)) (tr a (0,4)) (tr a (-1,2)) := by
  apply checkedAfter91 (children:=[(-1,1),(-2,3),(-2,1)]) fit (by decide)
  exact ⟨shore12Node106_26 fit, shore12Node106_30 fit, shore12Node106_35 fit, True.intro⟩

#print axioms underWesternRoof106_1_2_0
#print axioms underWesternRoof106_1_2_1
#print axioms underWesternRoof106_1_2_2
end OMA.S_oeis_a225551.SolUpper106
