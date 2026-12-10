import U91Base
import U91HighGraph17
import U91HighGraph18
import U91HighGraph19
import U92Plan01
import U92Plan03
import U92Plan04
import U92Plan09
import U93Rows0904
import U93Rows1000
import U93Rows1005
import U93Rows1105
import U93Rows1200
import U93Rows1303
import U93Rows1400
import U93Rows1403
import U93Rows1500
import U93Rows1502
import U96Foot1001
import U96Foot1101
import U96Foot1201

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolUpper91 SolUpper92 SolUpper93 SolUpper96
open EdgeBridge (After tr)
set_option maxRecDepth 23000
set_option maxHeartbeats 13500000
set_option linter.unusedSimpArgs false

private theorem shore26Node106_0 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,5)) (tr a (0,8)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-1) (m:=true) (c:=⟨-7,6,8⟩)
      fit (by decide) (by decide) (fun _ g => seat92_413 g))

private theorem shore26Node106_1 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,5)) (tr a (0,8)) (tr a (-3,6)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-3) (m:=true) (c:=⟨-7,3,8⟩)
      fit (by decide) (by decide) (fun _ g => seat92_414 g))

private theorem shore26Node106_2 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,5)) (tr a (0,8)) (tr a (-3,6)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-8,4,8⟩)
      fit (by decide) (by decide) (fun _ g => seat93_67 g))

private theorem shore26Node106_3 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,5)) (tr a (0,8)) (tr a (-3,7)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-7,4,8⟩)
      fit (by decide) (by decide) (fun _ g => seat93_69 g))

private theorem shore26Node106_4 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,5)) (tr a (0,8)) (tr a (-2,7)) := by
  apply checkedMove91 (k:=26) (u:=(0,5)) (t:=(0,8))
    (children:=[(-3,7),(-3,6)]) fit (by decide) (by decide)
  exact ⟨shore26Node106_3 fit, shore26Node106_2 fit, True.intro⟩

private theorem shore26Node106_5 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,5)) (tr a (0,6)) (tr a (-3,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-6,1,6⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7184 g))

private theorem shore26Node106_6 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,5)) (tr a (0,6)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-7,2,6⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7183 g))

private theorem shore26Node106_7 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,5)) (tr a (0,6)) (tr a (-3,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-6,2,6⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7185 g))

private theorem shore26Node106_8 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,5)) (tr a (0,8)) (tr a (-2,5)) := by
  apply checkedMove91 (k:=26) (u:=(1,5)) (t:=(0,6))
    (children:=[(-3,5),(-1,4),(-3,4)]) fit (by decide) (by decide)
  exact ⟨shore26Node106_7 fit, shore26Node106_6 fit, shore26Node106_5 fit, True.intro⟩

private theorem shore26Node106_9 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,5)) (tr a (-3,8)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-6,1,8⟩)
      fit (by decide) (by decide) (fun _ g => seat92_992 g))

private theorem shore26Node106_10 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,5)) (tr a (-3,8)) (tr a (-2,6)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-8,2,8⟩)
      fit (by decide) (by decide) (fun _ g => seat92_157 g))

private theorem shore26Node106_11 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,5)) (tr a (-3,8)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-5,2,8⟩)
      fit (by decide) (by decide) (fun _ g => seat92_163 g))

private theorem shore26Node106_12 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,5)) (tr a (-3,8)) (tr a (-2,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-8,4,8⟩)
      fit (by decide) (by decide) (fun _ g => seat92_406 g))

private theorem shore26Node106_13 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,5)) (tr a (0,8)) (tr a (-1,5)) := by
  apply checkedMove91 (k:=26) (u:=(1,5)) (t:=(-3,8))
    (children:=[(-2,5),(-1,4),(-2,6),(-2,4)]) fit (by decide) (by decide)
  exact ⟨shore26Node106_12 fit, shore26Node106_11 fit, shore26Node106_10 fit, shore26Node106_9 fit, True.intro⟩

private theorem shore26Node106_14 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,5)) (tr a (0,8)) (tr a (-3,7)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-3) (m:=true) (c:=⟨-9,6,8⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1762 g))

private theorem shore26Node106_15 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,6)) (tr a (0,8)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-1) (m:=true) (c:=⟨-7,3,8⟩)
      fit (by decide) (by decide) (fun _ g => seat93_765 g))

private theorem shore26Node106_16 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,6)) (tr a (0,8)) (tr a (-3,6)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-3) (m:=true) (c:=⟨-9,3,10⟩)
      fit (by decide) (by decide) (fun _ g => seat93_777 g))

private theorem shore26Node106_17 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,6)) (tr a (0,8)) (tr a (-2,7)) := by
  apply checkedMove91 (k:=26) (u:=(0,5)) (t:=(0,8))
    (children:=[(-3,7),(-3,6)]) fit (by decide) (by decide)
  exact ⟨shore26Node106_3 fit, shore26Node106_2 fit, True.intro⟩

private theorem shore26Node106_18 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,6)) (tr a (0,6)) (tr a (-3,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-7,1,6⟩)
      fit (by decide) (by decide) (fun _ g => seat93_311 g))

private theorem shore26Node106_19 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,6)) (tr a (0,6)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-6,3,6⟩)
      fit (by decide) (by decide) (fun _ g => seat96_1088 g))

private theorem shore26Node106_20 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,6)) (tr a (0,6)) (tr a (-3,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-9,2,6⟩)
      fit (by decide) (by decide) (fun _ g => seat96_1575 g))

private theorem shore26Node106_21 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,6)) (tr a (0,8)) (tr a (-2,5)) := by
  apply checkedMove91 (k:=26) (u:=(1,6)) (t:=(0,6))
    (children:=[(-3,5),(-1,4),(-3,4)]) fit (by decide) (by decide)
  exact ⟨shore26Node106_20 fit, shore26Node106_19 fit, shore26Node106_18 fit, True.intro⟩

private theorem shore26Node106_22 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,6)) (tr a (-5,8)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-7,5,8⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1900 g))

private theorem shore26Node106_23 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,6)) (tr a (-5,8)) (tr a (-2,6)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-8,5,8⟩)
      fit (by decide) (by decide) (fun _ g => seat92_384 g))

private theorem shore26Node106_24 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,6)) (tr a (-5,8)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=0) (m:=true) (c:=⟨-8,7,8⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_1875 g))

private theorem shore26Node106_25 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,6)) (tr a (-5,8)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-7,4,8⟩)
      fit (by decide) (by decide) (fun _ g => seat92_375 g))

private theorem shore26Node106_26 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,6)) (tr a (0,8)) (tr a (-1,5)) := by
  apply checkedMove91 (k:=26) (u:=(1,6)) (t:=(-5,8))
    (children:=[(-1,6),(0,4),(-2,6),(-2,4)]) fit (by decide) (by decide)
  exact ⟨shore26Node106_25 fit, shore26Node106_24 fit, shore26Node106_23 fit, shore26Node106_22 fit, True.intro⟩

private theorem shore26Node106_27 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,6)) (tr a (0,8)) (tr a (-3,7)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-3) (m:=true) (c:=⟨-9,7,10⟩)
      fit (by decide) (by decide) (fun _ g => seat93_979 g))

private theorem shore26Node106_28 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,7)) (tr a (0,8)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-1) (m:=true) (c:=⟨-8,5,8⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7207 g))

private theorem shore26Node106_29 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,7)) (tr a (0,8)) (tr a (-3,6)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-3) (m:=true) (c:=⟨-9,4,9⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7208 g))

private theorem shore26Node106_30 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,6)) (tr a (0,8)) (tr a (-3,6)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-8,4,10⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7203 g))

private theorem shore26Node106_31 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (0,6)) (tr a (0,8)) (tr a (-3,7)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-7,4,8⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7204 g))

private theorem shore26Node106_32 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,7)) (tr a (0,8)) (tr a (-2,7)) := by
  apply checkedMove91 (k:=26) (u:=(0,6)) (t:=(0,8))
    (children:=[(-3,7),(-3,6)]) fit (by decide) (by decide)
  exact ⟨shore26Node106_31 fit, shore26Node106_30 fit, True.intro⟩

private theorem shore26Node106_33 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,7)) (tr a (0,6)) (tr a (-3,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-9,2,7⟩)
      fit (by decide) (by decide) (fun _ g => seat96_1692 g))

private theorem shore26Node106_34 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,7)) (tr a (0,6)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-1) (m:=true) (c:=⟨-7,7,7⟩)
      fit (by decide) (by decide) (fun _ g => seat96_1686 g))

private theorem shore26Node106_35 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,7)) (tr a (0,6)) (tr a (-3,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-3) (m:=true) (c:=⟨-10,3,7⟩)
      fit (by decide) (by decide) (fun _ g => seat96_1693 g))

private theorem shore26Node106_36 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,7)) (tr a (0,8)) (tr a (-2,5)) := by
  apply checkedMove91 (k:=26) (u:=(1,7)) (t:=(0,6))
    (children:=[(-3,5),(-1,4),(-3,4)]) fit (by decide) (by decide)
  exact ⟨shore26Node106_35 fit, shore26Node106_34 fit, shore26Node106_33 fit, True.intro⟩

private theorem shore26Node106_37 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 26 (tr a (1,7)) (tr a (0,6)) (tr a (-2,5)) := by
  simpa [place91] using
    (link91 (k:=26) (d:=-2) (m:=true) (c:=⟨-8,3,7⟩)
      fit (by decide) (by decide) (fun _ g => seat96_1573 g))

private theorem shore26Node106_38 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,7)) (tr a (0,8)) (tr a (-1,5)) := by
  apply checkedMove91 (k:=26) (u:=(1,7)) (t:=(0,6))
    (children:=[(-2,5),(-1,4)]) fit (by decide) (by decide)
  exact ⟨shore26Node106_37 fit, shore26Node106_34 fit, True.intro⟩

private theorem shore26Node106_39 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    Win n 27 (tr a (1,7)) (tr a (0,8)) (tr a (-3,7)) := by
  simpa [place91] using
    (link91 (k:=27) (d:=-3) (m:=true) (c:=⟨-9,4,9⟩)
      fit (by decide) (by decide) (fun _ g => seat93_7209 g))

theorem underWesternRoof106_2_6_0 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    After n 27 (tr a (1,5)) (tr a (0,8)) (tr a (-2,6)) := by
  apply checkedAfter91 (children:=[(-1,6),(-3,6),(-2,7),(-2,5),(-1,5),(-3,7)]) fit (by decide)
  exact ⟨shore26Node106_0 fit, shore26Node106_1 fit, shore26Node106_4 fit, shore26Node106_8 fit, shore26Node106_13 fit, shore26Node106_14 fit, True.intro⟩

theorem underWesternRoof106_2_6_1 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    After n 27 (tr a (1,6)) (tr a (0,8)) (tr a (-2,6)) := by
  apply checkedAfter91 (children:=[(-1,6),(-3,6),(-2,7),(-2,5),(-1,5),(-3,7)]) fit (by decide)
  exact ⟨shore26Node106_15 fit, shore26Node106_16 fit, shore26Node106_17 fit, shore26Node106_21 fit, shore26Node106_26 fit, shore26Node106_27 fit, True.intro⟩

theorem underWesternRoof106_2_6_2 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-12,13,15⟩) :
    After n 27 (tr a (1,7)) (tr a (0,8)) (tr a (-2,6)) := by
  apply checkedAfter91 (children:=[(-1,6),(-3,6),(-2,7),(-2,5),(-1,5),(-3,7)]) fit (by decide)
  exact ⟨shore26Node106_28 fit, shore26Node106_29 fit, shore26Node106_32 fit, shore26Node106_36 fit, shore26Node106_38 fit, shore26Node106_39 fit, True.intro⟩

#print axioms underWesternRoof106_2_6_0
#print axioms underWesternRoof106_2_6_1
#print axioms underWesternRoof106_2_6_2
end OMA.S_oeis_a225551.SolUpper106
