import U104Foot0700
import U104Foot0701
import U104Foot0800
import U104Foot0801
import U91Graph19
import U92Plan01
import U92Plan02
import U92Plan07
import U93Rows0600
import U93Rows0601
import U93Rows0700
import U93Rows0701
import U93Rows0702
import U93Rows0800
import U93Rows0801
import U93Rows0802
import U94Finish
import U95Root
import U96Foot0700
import U96Foot0701
import U96Foot0800
import U96Foot0801
import U96Zone

namespace OMA.S_oeis_a225551.SolUpper104
open SolUpper96 KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat104_1229 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 9 (tr a (-4,7)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-5,6)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1001 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1005 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1031 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1032 fit),
    True.intro⟩

theorem seat104_1496 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 9 (tr a (-2,7)) (tr a (-2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_920 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2763 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_705 fit),
    True.intro⟩

theorem seat104_1485 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 9 (tr a (-4,6)) (tr a (-5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-4,5)) (t:=(-5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_703 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2766 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_1486 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_1487 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_1488 fit),
    True.intro⟩

theorem seat104_1473 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 9 (tr a (-2,6)) (tr a (-1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_262 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_269 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1628 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_280 fit),
    True.intro⟩

theorem seat104_1475 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,6⟩) :
    Win n 9 (tr a (-3,6)) (tr a (-2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-3,5)) (t:=(-2,5)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_2085 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_2087 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4042 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_712 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_2103 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4043 fit),
    True.intro⟩

theorem seat104_1477 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 9 (tr a (-4,6)) (tr a (-3,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-4,6)) (t:=(-3,2)) (children:=[(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1478 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1386 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1479 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1480 fit),
    True.intro⟩

theorem seat104_1211 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 9 (tr a (-6,6)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-6,6)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2188 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_701 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2190 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_691 fit),
    True.intro⟩

theorem seat104_1212 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 9 (tr a (-6,6)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-6,6)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_701 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2114 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_702 fit),
    True.intro⟩

theorem seat104_2279 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 9 (tr a (0,7)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(1,6)) (t:=(4,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1019 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_600 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_602 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2281 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_331 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_160 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_821 fit),
    True.intro⟩

theorem seat104_2282 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 9 (tr a (0,7)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1320 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1321 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1330 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_751 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_567 fit),
    True.intro⟩

theorem seat104_2283 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,7⟩) :
    Win n 9 (tr a (-2,7)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-3,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_766 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_779 fit),
    True.intro⟩

theorem seat104_2064 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 9 (tr a (-2,6)) (tr a (-6,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_161 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_164 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_471 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_472 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_473 fit),
    True.intro⟩

theorem seat104_2303 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,6⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-3,0)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_992 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_213 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_222 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_412 fit),
    True.intro⟩

theorem seat104_2304 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 9 (tr a (-2,6)) (tr a (-4,0)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_161 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_164 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_471 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_472 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_473 fit),
    True.intro⟩

theorem seat104_2305 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 9 (tr a (-2,6)) (tr a (-4,0)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_213 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_498 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_222 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2736 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_448 fit),
    True.intro⟩

theorem seat104_1734 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 9 (tr a (-1,7)) (tr a (-2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_920 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2763 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_705 fit),
    True.intro⟩

theorem seat104_1735 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 9 (tr a (-3,7)) (tr a (-4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_213 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_498 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_456 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_412 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2735 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2736 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_448 fit),
    True.intro⟩

theorem seat104_1736 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 9 (tr a (-3,7)) (tr a (-4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_213 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_498 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_222 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2736 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_448 fit),
    True.intro⟩

theorem seat104_805 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,6⟩) :
    Win n 9 (tr a (-3,6)) (tr a (-6,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-3,6)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_537 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_538 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_542 fit),
    True.intro⟩

theorem seat104_806 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 9 (tr a (-3,6)) (tr a (-6,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-3,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_304 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_305 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_306 fit),
    True.intro⟩

theorem seat104_1285 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,7⟩) :
    Win n 9 (tr a (0,7)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(1,6)) (t:=(3,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,2),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_456 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_222 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_412 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_498 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_454 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_992 fit),
    True.intro⟩

theorem seat104_1286 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,7⟩) :
    Win n 9 (tr a (0,7)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(1,6)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_222 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_412 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_213 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_992 fit),
    True.intro⟩

theorem seat104_1076 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,7⟩) :
    Win n 9 (tr a (-2,7)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-3,6)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1058 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1075 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_933 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1754 fit),
    True.intro⟩

theorem seat104_2368 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,9⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-3,9)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1031 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1902 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_221 fit),
    True.intro⟩

theorem seat104_699 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 9 (tr a (-6,6)) (tr a (-6,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=8) (u:=(-6,6)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2188 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_701 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_702 fit),
    True.intro⟩

theorem seat104_706 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 9 (tr a (-6,6)) (tr a (-6,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-6,6)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2188 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_701 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2190 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_691 fit),
    True.intro⟩

theorem seat104_710 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 9 (tr a (-6,6)) (tr a (-6,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-6,6)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_701 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2114 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_702 fit),
    True.intro⟩

theorem seat104_638 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,7⟩) :
    Win n 9 (tr a (-1,7)) (tr a (-1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-1,3)) (children:=[(0,0),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-3,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_639 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_640 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_641 fit),
    True.intro⟩

theorem seat104_656 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 9 (tr a (-3,7)) (tr a (-3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_262 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_269 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1628 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_280 fit),
    True.intro⟩

theorem seat104_713 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 9 (tr a (-3,6)) (tr a (-4,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-3,6)) (t:=(-2,2)) (children:=[(-1,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_714 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1386 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_717 fit),
    True.intro⟩

theorem seat104_734 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 9 (tr a (-4,6)) (tr a (-5,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-4,6)) (t:=(-5,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_420 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_422 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_735 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_736 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_737 fit),
    True.intro⟩

theorem seat104_739 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,6⟩) :
    Win n 9 (tr a (-5,6)) (tr a (-6,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-5,6)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_676 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_668 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_678 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_354 fit),
    True.intro⟩

theorem seat104_740 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,6⟩) :
    Win n 9 (tr a (-5,6)) (tr a (-6,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-5,6)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_668 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_348 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_672 fit),
    True.intro⟩

theorem seat104_741 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 9 (tr a (-5,6)) (tr a (-6,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1710 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_797 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_691 fit),
    True.intro⟩

theorem seat104_2086 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,6⟩) :
    Win n 9 (tr a (-2,6)) (tr a (6,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2087 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2089 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1668 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_743 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_499 fit),
    True.intro⟩

theorem seat104_2094 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,6⟩) :
    Win n 9 (tr a (-2,6)) (tr a (6,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_259 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_101 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_260 fit),
    True.intro⟩

theorem seat104_2095 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,6⟩) :
    Win n 9 (tr a (-2,6)) (tr a (6,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_96 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_97 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_600 fit),
    True.intro⟩

theorem seat104_1667 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,6⟩) :
    Win n 9 (tr a (-3,6)) (tr a (5,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-3,6)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1668 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1669 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_743 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1679 fit),
    True.intro⟩

theorem seat104_1986 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,6⟩) :
    Win n 9 (tr a (-4,6)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-4,5)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_1693 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_1987 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_1694 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_1999 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_2000 fit),
    True.intro⟩

theorem seat104_1685 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 9 (tr a (-2,7)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-3,6)) (t:=(4,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1686 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1346 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1347 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1163 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1783 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1789 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1166 fit),
    True.intro⟩

theorem seat104_1687 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 9 (tr a (-2,7)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-3,6)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1346 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1347 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1164 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1789 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1166 fit),
    True.intro⟩

theorem seat104_1688 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 9 (tr a (-4,7)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-5,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1789 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1166 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_834 fit),
    True.intro⟩

theorem seat104_2029 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 9 (tr a (-3,7)) (tr a (4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-4,6)) (t:=(4,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2030 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1938 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1939 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1226 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1005 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1031 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1227 fit),
    True.intro⟩

theorem seat104_2031 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 9 (tr a (-3,7)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-4,6)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1938 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1939 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1001 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1031 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1227 fit),
    True.intro⟩

theorem seat104_2032 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 9 (tr a (-5,7)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-5,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1789 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1166 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_834 fit),
    True.intro⟩

theorem seat104_1701 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 9 (tr a (-5,7)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,6)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1710 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_797 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_691 fit),
    True.intro⟩

theorem seat104_2067 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 9 (tr a (-1,7)) (tr a (-4,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_213 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_498 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_456 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_412 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2735 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2736 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_448 fit),
    True.intro⟩

theorem seat104_2068 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 9 (tr a (-1,7)) (tr a (-4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_213 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_498 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_222 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2736 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_448 fit),
    True.intro⟩

theorem seat104_2069 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 9 (tr a (-1,7)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_213 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_498 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_497 fit),
    True.intro⟩

theorem seat104_2252 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,6⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-5,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(-5,1)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_1320 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_2254 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_1318 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_2258 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_2259 fit),
    True.intro⟩

theorem seat104_2310 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,6⟩) :
    Win n 9 (tr a (-1,6)) (tr a (6,0)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2048 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2049 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1423 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_561 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_562 fit),
    True.intro⟩

theorem seat104_2311 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,6⟩) :
    Win n 9 (tr a (-1,6)) (tr a (6,0)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1330 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2312 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_751 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1162 fit),
    True.intro⟩

theorem seat104_2313 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,6⟩) :
    Win n 9 (tr a (-2,6)) (tr a (5,0)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_751 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_567 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1136 fit),
    True.intro⟩

theorem seat104_2315 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,6⟩) :
    Win n 9 (tr a (-3,6)) (tr a (4,0)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-3,6)) (t:=(4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1346 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1347 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1164 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1789 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1166 fit),
    True.intro⟩

theorem seat104_2318 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 9 (tr a (0,6)) (tr a (5,0)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2319 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2320 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_112 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2321 fit),
    True.intro⟩

theorem seat104_2322 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 9 (tr a (0,6)) (tr a (5,0)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_213 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_498 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_497 fit),
    True.intro⟩

theorem seat104_2323 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 9 (tr a (0,6)) (tr a (5,0)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(0,5)) (children:=[(-1,2),(-1,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_762 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_202 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_762 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_202 fit),
    True.intro⟩

theorem seat104_2325 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 9 (tr a (-1,6)) (tr a (4,0)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(4,0)) (children:=[(-1,2),(-1,3),(0,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_1212 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2332 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat96_1211 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1928 fit),
    True.intro⟩

theorem seat104_1936 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 9 (tr a (-2,6)) (tr a (3,0)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1236 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1247 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_766 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1274 fit),
    True.intro⟩

theorem seat104_2334 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 9 (tr a (-4,6)) (tr a (3,0)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-4,6)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1164 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1783 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1789 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1790 fit),
    True.intro⟩

theorem seat104_2340 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 9 (tr a (-2,6)) (tr a (5,0)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1423 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1424 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_561 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1427 fit),
    True.intro⟩

theorem seat104_2341 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,6⟩) :
    Win n 9 (tr a (-4,6)) (tr a (3,0)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-4,6)) (t:=(0,3)) (children:=[(-1,0),(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1167 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1136 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1114 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1115 fit),
    True.intro⟩

theorem seat104_2343 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 9 (tr a (-6,6)) (tr a (1,0)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-6,6)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_701 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2114 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_702 fit),
    True.intro⟩

theorem seat104_31 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,6⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-4,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_501 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_269 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_503 fit),
    True.intro⟩

theorem seat104_159 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 9 (tr a (-1,6)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_160 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_821 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_822 fit),
    True.intro⟩

theorem seat104_1586 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,6,6⟩) :
    Win n 9 (tr a (-2,6)) (tr a (-2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-2,2)) (children:=[(-1,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1587 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_536 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_540 fit),
    True.intro⟩

theorem seat104_1588 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 9 (tr a (-2,6)) (tr a (-2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_920 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2763 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_705 fit),
    True.intro⟩

theorem seat104_1600 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,6⟩) :
    Win n 9 (tr a (-3,6)) (tr a (-3,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-3,6)) (t:=(-3,2)) (children:=[(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1601 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_536 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_548 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1602 fit),
    True.intro⟩

theorem seat104_1609 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 9 (tr a (-2,6)) (tr a (-4,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_920 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2763 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_705 fit),
    True.intro⟩

theorem seat104_1700 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 9 (tr a (-5,7)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-5,6)) (t:=(2,4)) (children:=[(-1,0),(-1,2),(0,0),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_948 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1710 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2188 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2190 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_702 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_691 fit),
    True.intro⟩

theorem seat104_1704 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 9 (tr a (-6,7)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-6,6)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2188 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_701 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2190 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_691 fit),
    True.intro⟩

theorem seat104_415 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 9 (tr a (-2,6)) (tr a (-6,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=8) (u:=(-2,6)) (t:=(-3,2)) (children:=[(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_416 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_417 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_420 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_422 fit),
    True.intro⟩

#print axioms seat104_415

end OMA.S_oeis_a225551.SolUpper104
