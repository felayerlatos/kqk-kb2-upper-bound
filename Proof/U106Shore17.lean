import U91Base
import U92Plan04
import U92Plan06
import U92Plan08
import U93Rows1100
import U93Rows1105
import U93Rows1200
import U93Rows1204
import U93Rows1300
import U93Rows1301
import U93Rows1303
import U93Rows1400
import U93Rows1600
import U93Rows1602
import U93Rows1700
import U96Foot1201

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolUpper91 SolUpper92 SolUpper93 SolUpper96
open EdgeBridge (After tr)
set_option maxRecDepth 23000
set_option maxHeartbeats 13500000
set_option linter.unusedSimpArgs false

private theorem shore17Node106_0 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,6)) (tr a (-3,9)) (tr a (-2,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-7,2,9⟩)
      fit (by decide) (by decide) (fun _ g => seat93_87 g))

private theorem shore17Node106_1 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,6)) (tr a (-3,9)) (tr a (-2,7)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-8,4,9⟩)
      fit (by decide) (by decide) (fun _ g => seat92_654 g))

private theorem shore17Node106_2 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,6)) (tr a (-3,9)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-7,3,9⟩)
      fit (by decide) (by decide) (fun _ g => seat93_85 g))

private theorem shore17Node106_3 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,6)) (tr a (-3,9)) (tr a (-2,6)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-7,4,9⟩)
      fit (by decide) (by decide) (fun _ g => seat93_142 g))

private theorem shore17Node106_4 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,6)) (tr a (0,9)) (tr a (-1,6)) := by
  apply checkedMove91 (k:=26) (u:=(1,6)) (t:=(-3,9))
    (children:=[(-2,6),(-1,5),(-2,7),(-2,5)]) fit (by decide) (by decide)
  exact ⟨shore17Node106_3 fit, shore17Node106_2 fit, shore17Node106_1 fit, shore17Node106_0 fit, True.intro⟩

private theorem shore17Node106_5 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,6)) (tr a (0,9)) (tr a (-3,7)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-8,8,10⟩)
      fit (by decide) (by decide) (fun _ g => seat93_980 g))

private theorem shore17Node106_6 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,6)) (tr a (0,9)) (tr a (-3,8)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-8,8,10⟩)
      fit (by decide) (by decide) (fun _ g => seat93_982 g))

private theorem shore17Node106_7 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,6)) (tr a (0,9)) (tr a (-2,8)) := by
  apply checkedMove91 (k:=26) (u:=(0,6)) (t:=(0,9))
    (children:=[(-3,8),(-3,7)]) fit (by decide) (by decide)
  exact ⟨shore17Node106_6 fit, shore17Node106_5 fit, True.intro⟩

private theorem shore17Node106_8 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,6)) (tr a (0,7)) (tr a (-3,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-9,3,10⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7201 g))

private theorem shore17Node106_9 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,6)) (tr a (0,7)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-7,3,7⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7200 g))

private theorem shore17Node106_10 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,6)) (tr a (0,7)) (tr a (-3,6)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-8,3,7⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7202 g))

private theorem shore17Node106_11 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,6)) (tr a (0,9)) (tr a (-2,6)) := by
  apply checkedMove91 (k:=26) (u:=(1,6)) (t:=(0,7))
    (children:=[(-3,6),(-1,5),(-3,5)]) fit (by decide) (by decide)
  exact ⟨shore17Node106_10 fit, shore17Node106_9 fit, shore17Node106_8 fit, True.intro⟩

private theorem shore17Node106_12 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,7)) (tr a (-2,9)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=0) (m:=true) (c:=⟨-7,4,9⟩)
      fit (by decide) (by decide) (fun _ g => seat93_571 g))

private theorem shore17Node106_13 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,7)) (tr a (-2,9)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-7,5,9⟩)
      fit (by decide) (by decide) (fun _ g => seat92_896 g))

private theorem shore17Node106_14 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,7)) (tr a (-2,9)) (tr a (-1,7)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-6,4,9⟩)
      fit (by decide) (by decide) (fun _ g => seat93_572 g))

private theorem shore17Node106_15 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,7)) (tr a (0,9)) (tr a (-1,6)) := by
  apply checkedMove91 (k:=26) (u:=(1,7)) (t:=(-2,9))
    (children:=[(-1,7),(-1,5),(0,5)]) fit (by decide) (by decide)
  exact ⟨shore17Node106_14 fit, shore17Node106_13 fit, shore17Node106_12 fit, True.intro⟩

private theorem shore17Node106_16 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,7)) (tr a (0,9)) (tr a (-2,8)) := by
  apply checkedMove91 (k:=26) (u:=(0,6)) (t:=(0,9))
    (children:=[(-3,8),(-3,7)]) fit (by decide) (by decide)
  exact ⟨shore17Node106_6 fit, shore17Node106_5 fit, True.intro⟩

private theorem shore17Node106_17 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,7)) (tr a (0,7)) (tr a (-3,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-9,4,9⟩)
      fit (by decide) (by decide) (fun _ g => seat93_672 g))

private theorem shore17Node106_18 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,7)) (tr a (0,7)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-7,5,8⟩)
      fit (by decide) (by decide) (fun _ g => seat93_668 g))

private theorem shore17Node106_19 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,7)) (tr a (0,7)) (tr a (-3,6)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-11,4,11⟩)
      fit (by decide) (by decide) (fun _ g => seat93_757 g))

private theorem shore17Node106_20 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,7)) (tr a (0,9)) (tr a (-2,6)) := by
  apply checkedMove91 (k:=26) (u:=(1,7)) (t:=(0,7))
    (children:=[(-3,6),(-1,5),(-3,5)]) fit (by decide) (by decide)
  exact ⟨shore17Node106_19 fit, shore17Node106_18 fit, shore17Node106_17 fit, True.intro⟩

private theorem shore17Node106_21 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,8)) (tr a (-3,6)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=0) (m:=true) (c:=⟨-9,4,8⟩)
      fit (by decide) (by decide) (fun _ g => seat96_1560 g))

private theorem shore17Node106_22 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,8)) (tr a (-3,6)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-8,6,8⟩)
      fit (by decide) (by decide) (fun _ g => seat93_1608 g))

private theorem shore17Node106_23 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (1,8)) (tr a (-3,8)) (tr a (-2,6)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=-2) (m:=true) (c:=⟨-8,5,8⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2835 g))

private theorem shore17Node106_24 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 25 (tr a (1,8)) (tr a (-3,8)) (tr a (0,6)) := by
  simpa [place91] using
    (link91 (k:=25) (d:=0) (m:=true) (c:=⟨-8,6,8⟩)
      fit (by decide) (by decide) (fun _ g => seat92_494 g))

private theorem shore17Node106_25 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,8)) (tr a (-3,6)) (tr a (-1,7)) := by
  apply checkedMove91 (k:=25) (u:=(1,8)) (t:=(-3,8))
    (children:=[(0,6),(-2,6)]) fit (by decide) (by decide)
  exact ⟨shore17Node106_24 fit, shore17Node106_23 fit, True.intro⟩

private theorem shore17Node106_26 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,8)) (tr a (0,9)) (tr a (-1,6)) := by
  apply checkedMove91 (k:=26) (u:=(1,8)) (t:=(-3,6))
    (children:=[(-1,7),(-1,5),(0,5)]) fit (by decide) (by decide)
  exact ⟨shore17Node106_25 fit, shore17Node106_22 fit, shore17Node106_21 fit, True.intro⟩

private theorem shore17Node106_27 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,7)) (tr a (0,9)) (tr a (-3,7)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-9,5,9⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7210 g))

private theorem shore17Node106_28 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,7)) (tr a (0,9)) (tr a (-3,8)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-8,5,9⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7211 g))

private theorem shore17Node106_29 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,8)) (tr a (0,9)) (tr a (-2,8)) := by
  apply checkedMove91 (k:=26) (u:=(0,7)) (t:=(0,9))
    (children:=[(-3,8),(-3,7)]) fit (by decide) (by decide)
  exact ⟨shore17Node106_28 fit, shore17Node106_27 fit, True.intro⟩

private theorem shore17Node106_30 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,8)) (tr a (-3,9)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-10,7,12⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2727 g))

private theorem shore17Node106_31 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,8)) (tr a (-3,9)) (tr a (-2,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-9,8,13⟩)
      fit (by decide) (by decide) (fun _ g => seat93_2782 g))

private theorem shore17Node106_32 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,8)) (tr a (-3,9)) (tr a (-2,7)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-8,4,9⟩)
      fit (by decide) (by decide) (fun _ g => seat92_663 g))

private theorem shore17Node106_33 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,8)) (tr a (-3,9)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-9,5,9⟩)
      fit (by decide) (by decide) (fun _ g => seat93_569 g))

private theorem shore17Node106_34 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,8)) (tr a (0,9)) (tr a (-2,6)) := by
  apply checkedMove91 (k:=26) (u:=(1,8)) (t:=(-3,9))
    (children:=[(-1,6),(-2,7),(-2,5),(-1,5)]) fit (by decide) (by decide)
  exact ⟨shore17Node106_33 fit, shore17Node106_32 fit, shore17Node106_31 fit, shore17Node106_30 fit, True.intro⟩

theorem underWesternRoof106_1_7_0 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    After n 27 (tr a (1,6)) (tr a (0,9)) (tr a (-1,7)) := by
  apply checkedAfter91 (children:=[(-1,6),(-2,8),(-2,6)]) fit (by decide)
  exact ⟨shore17Node106_4 fit, shore17Node106_7 fit, shore17Node106_11 fit, True.intro⟩

theorem underWesternRoof106_1_7_1 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    After n 27 (tr a (1,7)) (tr a (0,9)) (tr a (-1,7)) := by
  apply checkedAfter91 (children:=[(-1,6),(-2,8),(-2,6)]) fit (by decide)
  exact ⟨shore17Node106_15 fit, shore17Node106_16 fit, shore17Node106_20 fit, True.intro⟩

theorem underWesternRoof106_1_7_2 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    After n 27 (tr a (1,8)) (tr a (0,9)) (tr a (-1,7)) := by
  apply checkedAfter91 (children:=[(-1,6),(-2,8),(-2,6)]) fit (by decide)
  exact ⟨shore17Node106_26 fit, shore17Node106_29 fit, shore17Node106_34 fit, True.intro⟩

#print axioms underWesternRoof106_1_7_0
#print axioms underWesternRoof106_1_7_1
#print axioms underWesternRoof106_1_7_2
end OMA.S_oeis_a225551.SolUpper106
