import U91Base
import U91Graph07
import U92Plan05
import U93Rows0703
import U93Rows0802
import U93Rows0804
import U93Rows0902
import U93Rows0904
import U93Rows1000
import U93Rows1105
import U93Rows1200
import U93Rows1204
import U93Rows1300
import U93Rows1303
import U96Foot0902
import U96Foot1000
import U96Foot1002
import U96Foot1102

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolUpper91 SolUpper92 SolUpper93 SolUpper96
open EdgeBridge (After tr)
set_option maxRecDepth 23000
set_option maxHeartbeats 13500000
set_option linter.unusedSimpArgs false

private theorem shore25Node106_0 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,4)) (tr a (0,7)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-1) (m:=true) (c:=⟨-6,5,7⟩)
      fit (by decide) (by decide) (fun _ g => seat93_407 g))

private theorem shore25Node106_1 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,4)) (tr a (0,7)) (tr a (-3,5)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-3) (m:=true) (c:=⟨-7,3,7⟩)
      fit (by decide) (by decide) (fun _ g => seat93_408 g))

private theorem shore25Node106_2 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,4)) (tr a (0,7)) (tr a (-3,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-5,3,7⟩)
      fit (by decide) (by decide) (fun _ g => seat93_14 g))

private theorem shore25Node106_3 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,4)) (tr a (0,7)) (tr a (-3,6)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-6,3,7⟩)
      fit (by decide) (by decide) (fun _ g => seat93_20 g))

private theorem shore25Node106_4 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,4)) (tr a (0,7)) (tr a (-2,6)) := by
  apply checkedMove91 (k:=26) (u:=(0,4)) (t:=(0,7))
    (children:=[(-3,6),(-3,5)]) fit (by decide) (by decide)
  exact ⟨shore25Node106_3 fit, shore25Node106_2 fit, True.intro⟩

private theorem shore25Node106_5 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (0,5)) (tr a (-3,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-5,1,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7359 g))

private theorem shore25Node106_6 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (0,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-4,1,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7358 g))

private theorem shore25Node106_7 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (0,5)) (tr a (-3,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-6,2,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7360 g))

private theorem shore25Node106_8 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,4)) (tr a (0,7)) (tr a (-2,4)) := by
  apply checkedMove91 (k:=26) (u:=(1,4)) (t:=(0,5))
    (children:=[(-3,4),(-1,3),(-3,3)]) fit (by decide) (by decide)
  exact ⟨shore25Node106_7 fit, shore25Node106_6 fit, shore25Node106_5 fit, True.intro⟩

private theorem shore25Node106_9 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (-5,7)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-5,4,7⟩)
      fit (by decide) (by decide) (fun _ g => seat91_790 g))

private theorem shore25Node106_10 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (-5,7)) (tr a (-2,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-4,3,7⟩)
      fit (by decide) (by decide) (fun _ g => seat93_29 g))

private theorem shore25Node106_11 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,4)) (tr a (-5,7)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-3,4,7⟩)
      fit (by decide) (by decide) (fun _ g => seat92_597 g))

private theorem shore25Node106_12 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,4)) (tr a (0,7)) (tr a (-1,4)) := by
  apply checkedMove91 (k:=26) (u:=(1,4)) (t:=(-5,7))
    (children:=[(-1,5),(-2,5),(-2,3)]) fit (by decide) (by decide)
  exact ⟨shore25Node106_11 fit, shore25Node106_10 fit, shore25Node106_9 fit, True.intro⟩

private theorem shore25Node106_13 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,4)) (tr a (0,7)) (tr a (-3,6)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-3) (m:=true) (c:=⟨-6,3,7⟩)
      fit (by decide) (by decide) (fun _ g => seat93_409 g))

private theorem shore25Node106_14 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,5)) (tr a (0,7)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-1) (m:=true) (c:=⟨-7,2,7⟩)
      fit (by decide) (by decide) (fun _ g => seat93_43 g))

private theorem shore25Node106_15 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,5)) (tr a (0,7)) (tr a (-3,5)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-3) (m:=true) (c:=⟨-7,3,7⟩)
      fit (by decide) (by decide) (fun _ g => seat93_65 g))

private theorem shore25Node106_16 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,5)) (tr a (0,7)) (tr a (-2,6)) := by
  apply checkedMove91 (k:=26) (u:=(0,4)) (t:=(0,7))
    (children:=[(-3,6),(-3,5)]) fit (by decide) (by decide)
  exact ⟨shore25Node106_3 fit, shore25Node106_2 fit, True.intro⟩

private theorem shore25Node106_17 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,5)) (tr a (0,5)) (tr a (-3,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-5,1,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_4043 g))

private theorem shore25Node106_18 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,5)) (tr a (0,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-4,2,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_4042 g))

private theorem shore25Node106_19 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,5)) (tr a (0,5)) (tr a (-3,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-6,2,5⟩)
      fit (by decide) (by decide) (fun _ g => seat93_4044 g))

private theorem shore25Node106_20 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,5)) (tr a (0,7)) (tr a (-2,4)) := by
  apply checkedMove91 (k:=26) (u:=(1,5)) (t:=(0,5))
    (children:=[(-3,4),(-1,3),(-3,3)]) fit (by decide) (by decide)
  exact ⟨shore25Node106_19 fit, shore25Node106_18 fit, shore25Node106_17 fit, True.intro⟩

private theorem shore25Node106_21 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,6)) (tr a (0,7)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-6,5,7⟩)
      fit (by decide) (by decide) (fun _ g => seat96_1939 g))

private theorem shore25Node106_22 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,6)) (tr a (0,7)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=0) (m:=false) (c:=⟨-5,5,7⟩)
      fit (by decide) (by decide) (fun _ g => seat96_1929 g))

private theorem shore25Node106_23 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,6)) (tr a (0,7)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-5,4,7⟩)
      fit (by decide) (by decide) (fun _ g => seat96_1938 g))

private theorem shore25Node106_24 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,6)) (tr a (0,7)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-7,6,7⟩)
      fit (by decide) (by decide) (fun _ g => seat96_1944 g))

private theorem shore25Node106_25 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,6)) (tr a (0,7)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=0) (m:=false) (c:=⟨-6,4,7⟩)
      fit (by decide) (by decide) (fun _ g => seat96_1937 g))

private theorem shore25Node106_26 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,5)) (tr a (0,7)) (tr a (-1,4)) := by
  apply checkedMove91 (k:=26) (u:=(0,6)) (t:=(0,7))
    (children:=[(0,4),(-2,4),(-1,3),(0,3),(-2,3)]) fit (by decide) (by decide)
  exact ⟨shore25Node106_25 fit, shore25Node106_24 fit, shore25Node106_23 fit, shore25Node106_22 fit, shore25Node106_21 fit, True.intro⟩

private theorem shore25Node106_27 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,5)) (tr a (0,7)) (tr a (-3,6)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-3) (m:=true) (c:=⟨-7,3,7⟩)
      fit (by decide) (by decide) (fun _ g => seat93_66 g))

private theorem shore25Node106_28 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,6)) (tr a (0,7)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-1) (m:=true) (c:=⟨-7,3,7⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7200 g))

private theorem shore25Node106_29 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,6)) (tr a (0,7)) (tr a (-3,5)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-3) (m:=true) (c:=⟨-9,3,10⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7201 g))

private theorem shore25Node106_30 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,5)) (tr a (0,7)) (tr a (-3,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-8,3,7⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7186 g))

private theorem shore25Node106_31 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,5)) (tr a (0,7)) (tr a (-3,6)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-7,3,7⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7187 g))

private theorem shore25Node106_32 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,6)) (tr a (0,7)) (tr a (-2,6)) := by
  apply checkedMove91 (k:=26) (u:=(0,5)) (t:=(0,7))
    (children:=[(-3,6),(-3,5)]) fit (by decide) (by decide)
  exact ⟨shore25Node106_31 fit, shore25Node106_30 fit, True.intro⟩

private theorem shore25Node106_33 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,6)) (tr a (0,5)) (tr a (-3,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-8,3,6⟩)
      fit (by decide) (by decide) (fun _ g => seat96_764 g))

private theorem shore25Node106_34 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,6)) (tr a (0,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-5,5,6⟩)
      fit (by decide) (by decide) (fun _ g => seat96_755 g))

private theorem shore25Node106_35 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,6)) (tr a (0,5)) (tr a (-3,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-8,2,6⟩)
      fit (by decide) (by decide) (fun _ g => seat96_781 g))

private theorem shore25Node106_36 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,6)) (tr a (0,7)) (tr a (-2,4)) := by
  apply checkedMove91 (k:=26) (u:=(1,6)) (t:=(0,5))
    (children:=[(-3,4),(-1,3),(-3,3)]) fit (by decide) (by decide)
  exact ⟨shore25Node106_35 fit, shore25Node106_34 fit, shore25Node106_33 fit, True.intro⟩

private theorem shore25Node106_37 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,6)) (tr a (0,7)) (tr a (-1,4)) := by
  apply checkedMove91 (k:=26) (u:=(0,6)) (t:=(0,7))
    (children:=[(0,4),(-2,4),(-1,3),(0,3),(-2,3)]) fit (by decide) (by decide)
  exact ⟨shore25Node106_25 fit, shore25Node106_24 fit, shore25Node106_23 fit, shore25Node106_22 fit, shore25Node106_21 fit, True.intro⟩

private theorem shore25Node106_38 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,6)) (tr a (0,7)) (tr a (-3,6)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-3) (m:=true) (c:=⟨-8,3,7⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7202 g))

theorem underWesternRoof106_2_5_0 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    After n 27 (tr a (1,4)) (tr a (0,7)) (tr a (-2,5)) := by
  apply checkedAfter91 (children:=[(-1,5),(-3,5),(-2,6),(-2,4),(-1,4),(-3,6)]) fit (by decide)
  exact ⟨shore25Node106_0 fit, shore25Node106_1 fit, shore25Node106_4 fit, shore25Node106_8 fit, shore25Node106_12 fit, shore25Node106_13 fit, True.intro⟩

theorem underWesternRoof106_2_5_1 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    After n 27 (tr a (1,5)) (tr a (0,7)) (tr a (-2,5)) := by
  apply checkedAfter91 (children:=[(-1,5),(-3,5),(-2,6),(-2,4),(-1,4),(-3,6)]) fit (by decide)
  exact ⟨shore25Node106_14 fit, shore25Node106_15 fit, shore25Node106_16 fit, shore25Node106_20 fit, shore25Node106_26 fit, shore25Node106_27 fit, True.intro⟩

theorem underWesternRoof106_2_5_2 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    After n 27 (tr a (1,6)) (tr a (0,7)) (tr a (-2,5)) := by
  apply checkedAfter91 (children:=[(-1,5),(-3,5),(-2,6),(-2,4),(-1,4),(-3,6)]) fit (by decide)
  exact ⟨shore25Node106_28 fit, shore25Node106_29 fit, shore25Node106_32 fit, shore25Node106_36 fit, shore25Node106_37 fit, shore25Node106_38 fit, True.intro⟩

#print axioms underWesternRoof106_2_5_0
#print axioms underWesternRoof106_2_5_1
#print axioms underWesternRoof106_2_5_2
end OMA.S_oeis_a225551.SolUpper106
