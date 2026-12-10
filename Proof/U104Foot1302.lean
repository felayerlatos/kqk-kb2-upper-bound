import U104Foot1004
import U104Foot1100
import U104Foot1101
import U104Foot1102
import U104Foot1103
import U104Foot1200
import U104Foot1201
import U104Foot1202
import U104Foot1203
import U104Foot1204
import U93Rows1200
import U94Finish
import U95Root
import U96Foot1202
import U96Zone

namespace OMA.S_oeis_a225551.SolUpper104
open SolUpper96 KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat104_2667 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,8⟩) :
    Win n 13 (tr a (-3,8)) (tr a (-5,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(2,1)) (children:=[(-1,2),(-1,3),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2643 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2648 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2668 fit),
    True.intro⟩

theorem seat104_2669 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 13 (tr a (-3,8)) (tr a (-5,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2670 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1559 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1544 fit),
    True.intro⟩

theorem seat104_3184 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 13 (tr a (-3,8)) (tr a (-5,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2670 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1559 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1544 fit),
    True.intro⟩

theorem seat104_2716 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,8⟩) :
    Win n 13 (tr a (-2,8)) (tr a (-5,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-2,8)) (t:=(0,0)) (children:=[(-1,2),(-1,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2717 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2723 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2724 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2725 fit),
    True.intro⟩

theorem seat104_2726 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,8⟩) :
    Win n 13 (tr a (-3,8)) (tr a (-6,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(-2,1)) (children:=[(-1,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2727 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2728 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2729 fit),
    True.intro⟩

theorem seat104_3187 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,9⟩) :
    Win n 13 (tr a (-2,9)) (tr a (-5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(-5,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_876 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_958 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2037 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2479 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2480 fit),
    True.intro⟩

theorem seat104_2410 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,9⟩) :
    Win n 13 (tr a (-1,9)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(3,5)) (children:=[(-1,2),(-1,3),(-1,4),(0,4),(1,2),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_4 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_610 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_745 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_809 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_820 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_872 fit),
    True.intro⟩

theorem seat104_2411 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,9⟩) :
    Win n 13 (tr a (-1,9)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_610 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_745 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1836 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_872 fit),
    True.intro⟩

theorem seat104_3039 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,9⟩) :
    Win n 13 (tr a (-3,9)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-4,8)) (t:=(2,6)) (children:=[(-1,2),(-1,4),(0,2),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3040 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2690 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2983 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2984 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1706 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2692 fit),
    True.intro⟩

theorem seat104_3042 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,9⟩) :
    Win n 13 (tr a (-4,9)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-5,8)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2983 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1663 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2984 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2692 fit),
    True.intro⟩

theorem seat104_3197 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 13 (tr a (-3,8)) (tr a (1,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2670 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1559 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1544 fit),
    True.intro⟩

theorem seat104_3672 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,8⟩) :
    Win n 13 (tr a (-4,8)) (tr a (-5,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-4,8)) (t:=(2,1)) (children:=[(-1,2),(-1,3),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2528 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2531 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2532 fit),
    True.intro⟩

theorem seat104_3673 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 13 (tr a (-4,8)) (tr a (-5,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-4,8)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1659 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1660 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1661 fit),
    True.intro⟩

theorem seat104_2841 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,9,9⟩) :
    Win n 13 (tr a (-1,9)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(-3,5)) (children:=[(-1,2),(-1,4),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_820 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_872 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_809 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_4 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_610 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_745 fit),
    True.intro⟩

theorem seat104_2842 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,9⟩) :
    Win n 13 (tr a (-1,9)) (tr a (-3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_960 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_959 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_876 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_958 fit),
    True.intro⟩

theorem seat104_2463 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 13 (tr a (0,9)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2464 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1612 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2472 fit),
    True.intro⟩

theorem seat104_3658 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (6,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3659 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3660 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2044 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1419 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1441 fit),
    True.intro⟩

theorem seat104_3661 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (6,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2186 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2628 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1283 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1045 fit),
    True.intro⟩

theorem seat104_2887 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (4,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2888 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2889 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2170 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2177 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2518 fit),
    True.intro⟩

theorem seat104_2891 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 13 (tr a (-3,8)) (tr a (2,2)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1282 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1362 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1142 fit),
    True.intro⟩

theorem seat104_3665 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,8⟩) :
    Win n 13 (tr a (-6,8)) (tr a (1,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-6,8)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2917 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3005 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2914 fit),
    True.intro⟩

theorem seat104_2956 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 13 (tr a (-4,8)) (tr a (-1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-4,8)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1659 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1660 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1661 fit),
    True.intro⟩

theorem seat104_2957 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 13 (tr a (-5,8)) (tr a (-2,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-5,7)) (t:=(-2,6)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2958 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2959 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2960 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2961 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2969 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2970 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2981 fit),
    True.intro⟩

theorem seat104_2982 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,8⟩) :
    Win n 13 (tr a (-5,8)) (tr a (-2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-5,8)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2983 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1663 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2984 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2692 fit),
    True.intro⟩

theorem seat104_2988 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 13 (tr a (-6,8)) (tr a (-3,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-5,7)) (t:=(-3,6)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2930 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2946 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2955 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2989 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2993 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2998 fit),
    True.intro⟩

theorem seat104_3004 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,8⟩) :
    Win n 13 (tr a (-6,8)) (tr a (-3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-6,8)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2917 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3005 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2914 fit),
    True.intro⟩

theorem seat104_3007 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 13 (tr a (-3,8)) (tr a (-1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2670 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1559 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1544 fit),
    True.intro⟩

theorem seat104_3008 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,8⟩) :
    Win n 13 (tr a (-5,8)) (tr a (-3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-5,8)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1663 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1705 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1706 fit),
    True.intro⟩

theorem seat104_3009 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,8⟩) :
    Win n 13 (tr a (-5,8)) (tr a (-3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-5,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1708 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1709 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1714 fit),
    True.intro⟩

theorem seat104_2358 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,8,9⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-2,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2189 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1740 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1748 fit),
    True.intro⟩

theorem seat104_2359 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,9⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-2,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(-2,9)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2360 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2366 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2367 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2373 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2381 fit),
    True.intro⟩

theorem seat104_2390 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,9⟩) :
    Win n 13 (tr a (0,8)) (tr a (1,9)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2391 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1739 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2392 fit),
    True.intro⟩

theorem seat104_2833 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,9⟩) :
    Win n 13 (tr a (-2,9)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2831 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2832 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2690 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1705 fit),
    True.intro⟩

theorem seat104_2834 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,9⟩) :
    Win n 13 (tr a (-4,9)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-5,8)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1663 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1705 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1706 fit),
    True.intro⟩

theorem seat104_2839 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 13 (tr a (-4,8)) (tr a (-5,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-4,8)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1659 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1660 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1661 fit),
    True.intro⟩

theorem seat104_2878 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,9⟩) :
    Win n 13 (tr a (-3,9)) (tr a (-5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-4,8)) (t:=(-5,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1741 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1745 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1759 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2687 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2688 fit),
    True.intro⟩

theorem seat104_3046 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,9⟩) :
    Win n 13 (tr a (-5,9)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-6,8)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2917 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3005 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2914 fit),
    True.intro⟩

theorem seat104_3071 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,8⟩) :
    Win n 13 (tr a (-3,8)) (tr a (2,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(2,1)) (children:=[(-1,2),(-1,3),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2643 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2648 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2668 fit),
    True.intro⟩

theorem seat104_3380 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (5,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(-2,1)) (children:=[(-1,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3381 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3382 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3383 fit),
    True.intro⟩

theorem seat104_3385 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,8⟩) :
    Win n 13 (tr a (-2,8)) (tr a (4,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-2,8)) (t:=(4,1)) (children:=[(-1,2),(-1,3),(0,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3386 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2233 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2240 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2528 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2531 fit),
    True.intro⟩

theorem seat104_3396 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,8⟩) :
    Win n 13 (tr a (-3,8)) (tr a (3,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(3,1)) (children:=[(-1,2),(-1,3),(0,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2234 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2240 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2531 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3397 fit),
    True.intro⟩

theorem seat104_3400 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,8⟩) :
    Win n 13 (tr a (-3,8)) (tr a (3,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3340 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3341 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1358 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1222 fit),
    True.intro⟩

theorem seat104_3410 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,8⟩) :
    Win n 13 (tr a (-4,8)) (tr a (2,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-4,8)) (t:=(2,1)) (children:=[(-1,2),(-1,3),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2528 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2531 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2532 fit),
    True.intro⟩

theorem seat104_3416 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,8⟩) :
    Win n 13 (tr a (-2,8)) (tr a (4,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-2,8)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3417 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3423 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3340 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1358 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1359 fit),
    True.intro⟩

theorem seat104_3429 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,8⟩) :
    Win n 13 (tr a (-3,8)) (tr a (3,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3340 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3341 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1358 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1222 fit),
    True.intro⟩

theorem seat104_3330 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,9⟩) :
    Win n 13 (tr a (-2,9)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(3,5)) (children:=[(-1,2),(-1,3),(-1,4),(0,4),(1,2),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3331 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3340 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3341 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1359 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1205 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1222 fit),
    True.intro⟩

theorem seat104_3356 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,9⟩) :
    Win n 13 (tr a (-2,9)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3340 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3341 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1358 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1222 fit),
    True.intro⟩

theorem seat104_3295 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,9⟩) :
    Win n 13 (tr a (-1,9)) (tr a (-2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-2,8)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2221 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1128 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1196 fit),
    True.intro⟩

theorem seat104_3297 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 13 (tr a (-3,9)) (tr a (-4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-4,8)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1128 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1196 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1140 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1204 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1231 fit),
    True.intro⟩

theorem seat104_3092 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,9⟩) :
    Win n 13 (tr a (0,9)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(2,6)) (children:=[(-1,2),(-1,4),(0,2),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3093 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2437 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3094 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3108 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2746 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2737 fit),
    True.intro⟩

theorem seat104_3320 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,9⟩) :
    Win n 13 (tr a (-1,9)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-2,8)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3094 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2744 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3108 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2737 fit),
    True.intro⟩

theorem seat104_3327 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 13 (tr a (-2,8)) (tr a (-6,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-2,8)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3094 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2744 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3108 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2737 fit),
    True.intro⟩

theorem seat104_3216 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,9⟩) :
    Win n 13 (tr a (-2,9)) (tr a (-4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1836 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_809 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_610 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1841 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1853 fit),
    True.intro⟩

theorem seat104_2730 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,9⟩) :
    Win n 13 (tr a (-1,9)) (tr a (-5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-2,8)) (t:=(-5,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_610 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_745 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1841 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2517 fit),
    True.intro⟩

theorem seat104_3626 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,9⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-4,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1836 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_809 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_610 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1841 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1853 fit),
    True.intro⟩

theorem seat104_2739 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,8,10⟩) :
    Win n 13 (tr a (-1,8)) (tr a (3,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2189 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1740 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1748 fit),
    True.intro⟩

theorem seat104_3622 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,10⟩) :
    Win n 13 (tr a (0,8)) (tr a (4,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2181 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2185 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2186 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1283 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1291 fit),
    True.intro⟩

theorem seat104_3623 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-5,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(-5,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2186 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2628 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2181 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3624 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3625 fit),
    True.intro⟩

theorem seat104_3517 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,8⟩) :
    Win n 13 (tr a (-3,8)) (tr a (6,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(-2,1)) (children:=[(-1,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2727 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2728 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2729 fit),
    True.intro⟩

theorem seat104_3526 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,8⟩) :
    Win n 13 (tr a (-5,8)) (tr a (4,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-5,8)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3527 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3531 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3532 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3533 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3534 fit),
    True.intro⟩

theorem seat104_3535 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,8⟩) :
    Win n 13 (tr a (-4,8)) (tr a (-1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-4,8)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1541 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1559 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1556 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1557 fit),
    True.intro⟩

theorem seat104_3538 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 13 (tr a (-6,8)) (tr a (-3,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-5,7)) (t:=(-3,1)) (children:=[(-1,2),(0,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3539 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3540 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3541 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3542 fit),
    True.intro⟩

theorem seat104_3546 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,8⟩) :
    Win n 13 (tr a (-5,8)) (tr a (-2,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-5,8)) (t:=(0,5)) (children:=[(-1,2),(-1,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2417 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2519 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3547 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3548 fit),
    True.intro⟩

theorem seat104_3549 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,8⟩) :
    Win n 13 (tr a (-5,8)) (tr a (-2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-5,8)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3485 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3486 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3492 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3493 fit),
    True.intro⟩

theorem seat104_3556 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,8⟩) :
    Win n 13 (tr a (-1,8)) (tr a (6,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(-2,1)) (children:=[(-1,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,9,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3381 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3382 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3383 fit),
    True.intro⟩

theorem seat104_3560 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,8⟩) :
    Win n 13 (tr a (-3,8)) (tr a (4,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3561 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3565 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1951 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2033 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2884 fit),
    True.intro⟩

theorem seat104_3567 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 13 (tr a (-2,8)) (tr a (-1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-2,8)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1739 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1740 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1741 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1745 fit),
    True.intro⟩

theorem seat104_3568 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,8⟩) :
    Win n 13 (tr a (-3,8)) (tr a (-2,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(-2,1)) (children:=[(-1,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2727 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2728 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2729 fit),
    True.intro⟩

theorem seat104_3569 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 13 (tr a (-3,8)) (tr a (-2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2670 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1559 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1544 fit),
    True.intro⟩

theorem seat104_3570 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 13 (tr a (-4,8)) (tr a (-3,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-4,7)) (t:=(-3,7)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3571 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3575 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3576 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3577 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3594 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3595 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3605 fit),
    True.intro⟩

theorem seat104_3484 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,8⟩) :
    Win n 13 (tr a (-4,8)) (tr a (2,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-4,8)) (t:=(2,1)) (children:=[(-1,2),(-1,3),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2528 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2531 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2532 fit),
    True.intro⟩

theorem seat104_3491 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,9⟩) :
    Win n 13 (tr a (-4,9)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-5,8)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3485 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3486 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3492 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3493 fit),
    True.intro⟩

#print axioms seat104_3491

end OMA.S_oeis_a225551.SolUpper104
