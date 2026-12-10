import U104Foot0400
import U104Foot0500
import U104Foot0600
import U91HighGraph08
import U91HighGraph24
import U92Plan00
import U93Rows0500
import U93Rows0501
import U93Rows0600
import U93Rows0601
import U94Finish
import U95Root
import U96Foot0500
import U96Foot0600
import U96Zone

namespace OMA.S_oeis_a225551.SolUpper104
open SolUpper96 KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat104_1487 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,5⟩) :
    Win n 7 (tr a (-5,5)) (tr a (-6,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-5,5)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2465 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_808 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_724 fit),
    True.intro⟩

theorem seat104_1508 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 7 (tr a (-4,5)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-4,4)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_959 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1512 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat92_0 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_961 fit),
    True.intro⟩

theorem seat104_1530 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,5⟩) :
    Win n 7 (tr a (-6,5)) (tr a (1,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-6,5)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_511 fit),
    True.intro⟩

theorem seat104_1226 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 7 (tr a (-4,6)) (tr a (4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-4,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_854 fit),
    True.intro⟩

theorem seat104_651 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (-4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_537 fit),
    True.intro⟩

theorem seat104_1471 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (-1,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_782 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_734 fit),
    True.intro⟩

theorem seat104_270 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_7 fit),
    True.intro⟩

theorem seat104_271 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_317 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_117 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_530 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_148 fit),
    True.intro⟩

theorem seat104_1474 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (-2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_537 fit),
    True.intro⟩

theorem seat104_724 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 7 (tr a (-4,5)) (tr a (-3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-4,5)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_274 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_725 fit),
    True.intro⟩

theorem seat104_1207 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 7 (tr a (-4,6)) (tr a (4,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-4,6)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2071 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_850 fit),
    True.intro⟩

theorem seat104_1209 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 7 (tr a (-5,6)) (tr a (3,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-5,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1894 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1895 fit),
    True.intro⟩

theorem seat104_1210 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 7 (tr a (-6,6)) (tr a (2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-6,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_850 fit),
    True.intro⟩

theorem seat104_2281 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (-4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_108 fit),
    True.intro⟩

theorem seat104_2615 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (-6,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1017 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_419 fit),
    True.intro⟩

theorem seat104_639 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (-1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1017 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_419 fit),
    True.intro⟩

theorem seat104_640 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (-2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_537 fit),
    True.intro⟩

theorem seat104_714 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (-1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_414 fit),
    True.intro⟩

theorem seat104_420 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (-4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_108 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_421 fit),
    True.intro⟩

theorem seat104_662 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (-3,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1371 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_461 fit),
    True.intro⟩

theorem seat104_2087 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2088 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_686 fit),
    True.intro⟩

theorem seat104_2092 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-6,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_530 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_531 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_118 fit),
    True.intro⟩

theorem seat104_1668 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_782 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_734 fit),
    True.intro⟩

theorem seat104_1672 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,5⟩) :
    Win n 7 (tr a (-2,5)) (tr a (5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-3,4)) (t:=(5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_1673 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_1675 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_1676 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat104_1677 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_1678 fit),
    True.intro⟩

theorem seat104_1679 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,6⟩) :
    Win n 7 (tr a (-4,6)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-4,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_791 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_411 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_580 fit),
    True.intro⟩

theorem seat104_1686 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (5,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_782 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_734 fit),
    True.intro⟩

theorem seat104_2030 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (5,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1165 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1166 fit),
    True.intro⟩

theorem seat104_438 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_156 fit),
    True.intro⟩

theorem seat104_2254 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (4,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_800 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_31 fit),
    True.intro⟩

theorem seat104_2048 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,6⟩) :
    Win n 7 (tr a (0,6)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,6)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_399 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_156 fit),
    True.intro⟩

theorem seat104_2051 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 7 (tr a (-2,5)) (tr a (-6,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-2,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_723 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_100 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_789 fit),
    True.intro⟩

theorem seat104_2319 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (-4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1060 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_163 fit),
    True.intro⟩

theorem seat104_2321 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1066 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_476 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1068 fit),
    True.intro⟩

theorem seat104_1370 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,6⟩) :
    Win n 7 (tr a (-1,5)) (tr a (1,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(1,6)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1371 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_291 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1384 fit),
    True.intro⟩

theorem seat104_1928 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,6⟩) :
    Win n 7 (tr a (-1,5)) (tr a (3,0)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(3,0)) (children:=[(-1,1),(-1,2),(0,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1929 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat96_1203 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat96_1201 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat96_1200 fit),
    True.intro⟩

theorem seat104_1935 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,5⟩) :
    Win n 7 (tr a (-2,5)) (tr a (2,0)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-2,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_723 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_100 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_789 fit),
    True.intro⟩

theorem seat104_6 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (-4,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_7 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_20 fit),
    True.intro⟩

theorem seat104_104 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 7 (tr a (0,6)) (tr a (3,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_105 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_699 fit),
    True.intro⟩

theorem seat104_107 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_108 fit),
    True.intro⟩

theorem seat104_1566 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (3,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_615 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_994 fit),
    True.intro⟩

theorem seat104_1573 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_414 fit),
    True.intro⟩

theorem seat104_1574 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (1,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1371 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_461 fit),
    True.intro⟩

theorem seat104_1585 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (-2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_414 fit),
    True.intro⟩

theorem seat104_1587 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (-1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_108 fit),
    True.intro⟩

theorem seat104_1589 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (-1,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_615 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_994 fit),
    True.intro⟩

theorem seat104_1599 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (-3,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1371 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_461 fit),
    True.intro⟩

theorem seat104_1604 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,6⟩) :
    Win n 7 (tr a (0,6)) (tr a (2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_455 fit),
    True.intro⟩

theorem seat104_1606 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (-3,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1060 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_163 fit),
    True.intro⟩

theorem seat104_1607 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (-4,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_455 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1608 fit),
    True.intro⟩

theorem seat104_1666 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (5,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_686 fit),
    True.intro⟩

theorem seat104_1682 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 7 (tr a (-5,6)) (tr a (3,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-5,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1894 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1895 fit),
    True.intro⟩

theorem seat104_398 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,6⟩) :
    Win n 7 (tr a (0,6)) (tr a (4,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(0,6)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_399 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_156 fit),
    True.intro⟩

theorem seat104_413 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (-6,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_414 fit),
    True.intro⟩

theorem seat104_416 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,6,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (-2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(-2,2)) (children:=[(-1,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1068 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1066 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_476 fit),
    True.intro⟩

theorem seat104_417 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (-3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1017 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_419 fit),
    True.intro⟩

theorem seat104_822 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (3,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_782 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_734 fit),
    True.intro⟩

theorem seat104_830 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_537 fit),
    True.intro⟩

theorem seat104_971 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (4,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_972 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_854 fit),
    True.intro⟩

theorem seat104_975 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (3,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1165 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1166 fit),
    True.intro⟩

theorem seat104_976 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 7 (tr a (-4,6)) (tr a (2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-4,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_854 fit),
    True.intro⟩

theorem seat104_1263 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,6,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1060 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_163 fit),
    True.intro⟩

theorem seat104_1265 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (4,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2007 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_824 fit),
    True.intro⟩

theorem seat104_1267 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,6⟩) :
    Win n 7 (tr a (-4,6)) (tr a (3,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-4,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1277 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1278 fit),
    True.intro⟩

theorem seat104_1273 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 7 (tr a (-5,6)) (tr a (2,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-5,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_824 fit),
    True.intro⟩

theorem seat104_1295 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (4,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_972 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_854 fit),
    True.intro⟩

theorem seat104_1297 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,6⟩) :
    Win n 7 (tr a (-1,6)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_7 fit),
    True.intro⟩

theorem seat104_1094 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_782 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_734 fit),
    True.intro⟩

theorem seat104_1298 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (3,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_537 fit),
    True.intro⟩

theorem seat104_1300 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 7 (tr a (-4,6)) (tr a (2,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-4,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_854 fit),
    True.intro⟩

theorem seat104_1953 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,6⟩) :
    Win n 7 (tr a (-3,6)) (tr a (6,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-3,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1165 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1166 fit),
    True.intro⟩

theorem seat104_1955 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,6⟩) :
    Win n 7 (tr a (-2,6)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-2,6)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_972 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_854 fit),
    True.intro⟩

theorem seat104_1959 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,5⟩) :
    Win n 7 (tr a (-2,5)) (tr a (6,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-2,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_723 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_100 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_789 fit),
    True.intro⟩

#print axioms seat104_1959

end OMA.S_oeis_a225551.SolUpper104
