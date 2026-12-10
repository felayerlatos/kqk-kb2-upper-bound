import U104Foot0702
import U104Foot0802
import U104Foot0901
import U104Foot0903
import U104Foot1000
import U104Foot1001
import U104Foot1002
import U104Foot1003
import U104Foot1004
import U104Foot1100
import U104Foot1101
import U104Foot1102
import U104Foot1103
import U93Rows1000
import U93Rows1100
import U94Finish
import U95Root
import U96Foot1000
import U96Foot1001
import U96Foot1002
import U96Foot1100
import U96Foot1101
import U96Foot1102
import U96Zone

namespace OMA.S_oeis_a225551.SolUpper104
open SolUpper96 KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat104_2603 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-5,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1723 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_895 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1731 fit),
    True.intro⟩

theorem seat104_2604 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (4,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(4,1)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2241 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2048 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2049 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2250 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2251 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1315 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1325 fit),
    True.intro⟩

theorem seat104_2621 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (4,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(1,7)) (t:=(4,1)) (children:=[(-1,2),(-1,3),(0,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2622 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1519 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2599 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2623 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1510 fit),
    True.intro⟩

theorem seat104_2625 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (2,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(2,1)) (children:=[(-1,2),(-1,3),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1315 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1325 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1335 fit),
    True.intro⟩

theorem seat104_2631 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (2,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1080 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1101 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1106 fit),
    True.intro⟩

theorem seat104_2632 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (2,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1283 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1291 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1292 fit),
    True.intro⟩

theorem seat104_2635 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (5,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(1,7)) (t:=(5,1)) (children:=[(-1,2),(-1,3),(0,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2636 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2637 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2638 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2639 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2640 fit),
    True.intro⟩

theorem seat104_2641 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (5,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_612 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2465 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2466 fit),
    True.intro⟩

theorem seat104_2642 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (4,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(4,1)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2241 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2048 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2049 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2250 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2251 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1315 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1325 fit),
    True.intro⟩

theorem seat104_2643 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (3,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(3,1)) (children:=[(-1,2),(-1,3),(0,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2644 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2645 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2646 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2647 fit),
    True.intro⟩

theorem seat104_2648 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (3,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2044 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2061 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1419 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2070 fit),
    True.intro⟩

theorem seat104_2649 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-3,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_611 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_612 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_636 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_744 fit),
    True.intro⟩

theorem seat104_2652 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (4,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(4,1)) (children:=[(-1,2),(-1,3),(0,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2653 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2654 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2645 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2655 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2646 fit),
    True.intro⟩

theorem seat104_2656 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (2,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(2,1)) (children:=[(-1,2),(-1,3),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2655 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2646 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2657 fit),
    True.intro⟩

theorem seat104_2668 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 12 (tr a (-4,8)) (tr a (1,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1185 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1193 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1194 fit),
    True.intro⟩

theorem seat104_3182 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-3,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_611 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_612 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_636 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_744 fit),
    True.intro⟩

theorem seat104_3183 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (-5,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1742 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1101 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1743 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1744 fit),
    True.intro⟩

theorem seat104_2717 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (1,0)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(1,0)) (children:=[(-1,1),(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2718 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2014 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1346 fit),
    True.intro⟩

theorem seat104_2723 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (1,0)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_611 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_612 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_636 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_744 fit),
    True.intro⟩

theorem seat104_2724 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (-1,0)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(-1,0)) (children:=[(0,3),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1944 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1945 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1949 fit),
    True.intro⟩

theorem seat104_2725 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (-1,0)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2130 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2133 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1664 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2134 fit),
    True.intro⟩

theorem seat104_2727 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (-1,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2173 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2592 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2593 fit),
    True.intro⟩

theorem seat104_2728 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 12 (tr a (-4,8)) (tr a (-3,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(-3,1)) (children:=[(-1,2),(0,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2214 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2215 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2216 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2217 fit),
    True.intro⟩

theorem seat104_2729 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 12 (tr a (-4,8)) (tr a (-3,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1141 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1138 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1142 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1143 fit),
    True.intro⟩

theorem seat104_2412 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,9⟩) :
    Win n 12 (tr a (-3,9)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2413 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2178 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2417 fit),
    True.intro⟩

theorem seat104_3671 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (-3,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_877 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_895 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_944 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_957 fit),
    True.intro⟩

theorem seat104_3173 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,9⟩) :
    Win n 12 (tr a (-1,9)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_820 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_872 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3174 fit),
    True.intro⟩

theorem seat104_2882 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (4,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1419 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1441 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1442 fit),
    True.intro⟩

theorem seat104_2883 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,8⟩) :
    Win n 12 (tr a (-5,8)) (tr a (2,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2033 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2884 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2885 fit),
    True.intro⟩

theorem seat104_2888 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(1,7)) (t:=(5,5)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2182 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1854 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1855 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_451 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2176 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1837 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1227 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1228 fit),
    True.intro⟩

theorem seat104_2889 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(1,7)) (t:=(5,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1854 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1855 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_467 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1227 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1228 fit),
    True.intro⟩

theorem seat104_2890 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (2,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1419 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1441 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1442 fit),
    True.intro⟩

theorem seat104_2920 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 12 (tr a (-4,8)) (tr a (-1,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(-1,6)) (children:=[(0,1),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2921 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2929 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2930 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2946 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2955 fit),
    True.intro⟩

theorem seat104_2961 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,7⟩) :
    Win n 12 (tr a (-5,7)) (tr a (-2,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-5,7)) (t:=(-2,0)) (children:=[(-1,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2962 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2963 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2968 fit),
    True.intro⟩

theorem seat104_2970 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 12 (tr a (-6,7)) (tr a (-3,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-5,6)) (t:=(-3,6)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2971 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2972 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2973 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2974 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2975 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2979 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2980 fit),
    True.intro⟩

theorem seat104_2981 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,7⟩) :
    Win n 12 (tr a (-6,7)) (tr a (-3,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-6,7)) (t:=(1,6)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2907 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2908 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1715 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2911 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1716 fit),
    True.intro⟩

theorem seat104_2987 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 12 (tr a (-4,8)) (tr a (-1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1141 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1138 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1142 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1143 fit),
    True.intro⟩

theorem seat104_2993 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 12 (tr a (-6,7)) (tr a (-4,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=11) (u:=(-5,6)) (t:=(-4,6)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2940 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2941 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2942 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2991 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2994 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2995 fit),
    True.intro⟩

theorem seat104_2998 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,7⟩) :
    Win n 12 (tr a (-6,7)) (tr a (-4,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-6,7)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2908 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1715 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2912 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2999 fit),
    True.intro⟩

theorem seat104_2357 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,9⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-2,9)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1723 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_895 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1731 fit),
    True.intro⟩

theorem seat104_2366 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,9⟩) :
    Win n 12 (tr a (-1,7)) (tr a (1,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,3)) (children:=[(-1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_511 fit),
    True.intro⟩

theorem seat104_2373 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,9⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-3,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,6)) (t:=(-3,9)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2370 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2374 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2368 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2375 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2377 fit),
    True.intro⟩

theorem seat104_2381 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,9⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-3,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(-3,9)) (children:=[(-1,4),(-1,5),(0,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2382 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_571 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1510 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1540 fit),
    True.intro⟩

theorem seat104_2391 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(-2,5)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1584 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1642 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1643 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1598 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1603 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_915 fit),
    True.intro⟩

theorem seat104_2403 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,9⟩) :
    Win n 12 (tr a (0,8)) (tr a (1,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(1,9)) (children:=[(-1,4),(-1,5),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2404 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1548 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2406 fit),
    True.intro⟩

theorem seat104_2837 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (-3,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_877 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_895 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_944 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_957 fit),
    True.intro⟩

theorem seat104_2838 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 12 (tr a (-4,8)) (tr a (-5,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1141 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1138 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1142 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1143 fit),
    True.intro⟩

theorem seat104_3050 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (4,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(4,7)) (children:=[(-1,1),(-1,3),(0,1),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3051 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1759 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3053 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3054 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3055 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1763 fit),
    True.intro⟩

theorem seat104_3058 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (3,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(3,7)) (children:=[(-1,1),(-1,2),(0,1),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3053 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3059 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3054 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1763 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3068 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3069 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1775 fit),
    True.intro⟩

theorem seat104_3384 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (5,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1836 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_809 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2461 fit),
    True.intro⟩

theorem seat104_3399 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (3,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2130 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2133 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1664 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2134 fit),
    True.intro⟩

theorem seat104_3403 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (4,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(4,8)) (children:=[(-1,2),(-1,4),(0,2),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3404 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3405 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3406 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3407 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3408 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2137 fit),
    True.intro⟩

theorem seat104_3411 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 12 (tr a (-4,8)) (tr a (2,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1185 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1193 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1194 fit),
    True.intro⟩

theorem seat104_3412 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 12 (tr a (-4,8)) (tr a (2,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1358 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1359 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1360 fit),
    True.intro⟩

theorem seat104_3415 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (4,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2173 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2592 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2593 fit),
    True.intro⟩

theorem seat104_3430 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,8⟩) :
    Win n 12 (tr a (-4,8)) (tr a (2,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1702 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1703 fit),
    True.intro⟩

theorem seat104_3331 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (4,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(4,5)) (children:=[(-1,1),(-1,2),(-1,3),(0,3),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3332 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3337 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3338 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3339 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1206 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1174 fit),
    True.intro⟩

theorem seat104_3357 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,9⟩) :
    Win n 12 (tr a (-4,9)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1205 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1222 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1223 fit),
    True.intro⟩

theorem seat104_3093 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (3,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(3,6)) (children:=[(-1,1),(-1,3),(0,1),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2509 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2513 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2502 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2484 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2473 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_515 fit),
    True.intro⟩

theorem seat104_3215 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,9⟩) :
    Win n 12 (tr a (0,9)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1836 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_809 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2461 fit),
    True.intro⟩

theorem seat104_3635 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,8⟩) :
    Win n 12 (tr a (0,7)) (tr a (5,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(0,6)) (t:=(5,8)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3636 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3638 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3639 fit),
    True.intro⟩

theorem seat104_3640 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,8⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-6,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1214 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1753 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_841 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1755 fit),
    True.intro⟩

theorem seat104_3518 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (6,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2130 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2133 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1664 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2134 fit),
    True.intro⟩

theorem seat104_3519 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,8⟩) :
    Win n 12 (tr a (-4,8)) (tr a (5,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1702 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1703 fit),
    True.intro⟩

theorem seat104_3520 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,8⟩) :
    Win n 12 (tr a (-5,8)) (tr a (4,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(4,1)) (children:=[(-1,2),(-1,3),(0,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3521 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3522 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3523 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3524 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3525 fit),
    True.intro⟩

theorem seat104_3527 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,8⟩) :
    Win n 12 (tr a (-4,8)) (tr a (5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(5,4)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3528 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3529 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3530 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2859 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2659 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2872 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2660 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2873 fit),
    True.intro⟩

theorem seat104_3537 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,8⟩) :
    Win n 12 (tr a (-4,8)) (tr a (-1,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1702 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1703 fit),
    True.intro⟩

theorem seat104_3541 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,7⟩) :
    Win n 12 (tr a (-6,7)) (tr a (-4,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-6,7)) (t:=(1,6)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2907 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2908 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1715 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2911 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1716 fit),
    True.intro⟩

theorem seat104_3542 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,7⟩) :
    Win n 12 (tr a (-6,7)) (tr a (-4,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-6,7)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2908 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1715 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2912 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2999 fit),
    True.intro⟩

theorem seat104_3543 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,8⟩) :
    Win n 12 (tr a (-6,8)) (tr a (-3,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-6,8)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3544 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2140 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3545 fit),
    True.intro⟩

theorem seat104_3547 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 12 (tr a (-6,8)) (tr a (-1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-5,7)) (t:=(-1,5)) (children:=[(0,1),(0,3),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3435 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3441 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3442 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3458 fit),
    True.intro⟩

theorem seat104_3548 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,8⟩) :
    Win n 12 (tr a (-6,8)) (tr a (-1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-6,8)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3544 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2140 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3545 fit),
    True.intro⟩

#print axioms seat104_3548

end OMA.S_oeis_a225551.SolUpper104
