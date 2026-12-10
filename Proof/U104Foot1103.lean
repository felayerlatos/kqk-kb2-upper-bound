import U104Foot0702
import U104Foot0801
import U104Foot0802
import U104Foot0900
import U104Foot0901
import U104Foot0902
import U104Foot0903
import U104Foot1000
import U104Foot1001
import U104Foot1002
import U104Foot1003
import U104Foot1004
import U92Plan04
import U93Rows0900
import U93Rows0903
import U93Rows1000
import U93Rows1001
import U93Rows1005
import U94Feet1000
import U94Finish
import U95Root
import U96Foot0900
import U96Foot0902
import U96Foot1000
import U96Foot1002
import U96Zone

namespace OMA.S_oeis_a225551.SolUpper104
open SolUpper96 KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat104_2793 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (3,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2066 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2794 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_794 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1366 fit),
    True.intro⟩

theorem seat104_2795 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (2,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(2,0)) (children:=[(-1,1),(-1,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2772 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2779 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2796 fit),
    True.intro⟩

theorem seat104_2754 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (-4,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(-4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1732 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2243 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2746 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1767 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2755 fit),
    True.intro⟩

theorem seat104_3075 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (4,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(4,0)) (children:=[(-1,1),(-1,2),(0,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2800 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2801 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2802 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2803 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2808 fit),
    True.intro⟩

theorem seat104_3077 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (3,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(3,0)) (children:=[(-1,1),(-1,2),(0,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2812 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2802 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2808 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2819 fit),
    True.intro⟩

theorem seat104_3079 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,7⟩) :
    Win n 11 (tr a (-3,7)) (tr a (2,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(2,0)) (children:=[(-1,1),(-1,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2803 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2808 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2822 fit),
    True.intro⟩

theorem seat104_2606 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (4,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2607 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2608 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2278 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_664 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_670 fit),
    True.intro⟩

theorem seat104_2599 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-4,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(-4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_516 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_539 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_468 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_469 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_598 fit),
    True.intro⟩

theorem seat104_2601 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,7⟩) :
    Win n 11 (tr a (-3,7)) (tr a (-6,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_881 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_882 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1735 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1761 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1765 fit),
    True.intro⟩

theorem seat104_2602 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,7⟩) :
    Win n 11 (tr a (-3,7)) (tr a (-6,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_934 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_920 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_941 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_943 fit),
    True.intro⟩

theorem seat104_2636 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (-6,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(-4,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_453 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1838 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_457 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2183 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2184 fit),
    True.intro⟩

theorem seat104_2637 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (-6,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2228 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_637 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1157 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_685 fit),
    True.intro⟩

theorem seat104_2638 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-5,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_329 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_637 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_657 fit),
    True.intro⟩

theorem seat104_2640 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 11 (tr a (0,7)) (tr a (4,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2062 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2065 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2066 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_794 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_798 fit),
    True.intro⟩

theorem seat104_2645 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (4,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2054 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2057 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1430 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_879 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_880 fit),
    True.intro⟩

theorem seat104_2646 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,7⟩) :
    Win n 11 (tr a (-3,7)) (tr a (3,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1430 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1431 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_879 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1394 fit),
    True.intro⟩

theorem seat104_2657 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,7⟩) :
    Win n 11 (tr a (-5,7)) (tr a (1,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-5,7)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2658 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2659 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2660 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2665 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2666 fit),
    True.intro⟩

theorem seat104_3040 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 11 (tr a (-3,8)) (tr a (3,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(3,6)) (children:=[(-1,1),(-1,3),(0,1),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2895 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2905 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2906 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2907 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2908 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1715 fit),
    True.intro⟩

theorem seat104_2921 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 11 (tr a (-3,7)) (tr a (-1,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-4,6)) (t:=(-1,6)) (children:=[(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2922 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2923 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2924 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2925 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2926 fit),
    True.intro⟩

theorem seat104_2929 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,7⟩) :
    Win n 11 (tr a (-3,7)) (tr a (-1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_934 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_920 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_941 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_943 fit),
    True.intro⟩

theorem seat104_2930 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,7⟩) :
    Win n 11 (tr a (-4,7)) (tr a (-2,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-3,6)) (t:=(-2,6)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2931 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2932 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1569 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2938 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1570 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2940 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2941 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2942 fit),
    True.intro⟩

theorem seat104_2946 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,7⟩) :
    Win n 11 (tr a (-4,7)) (tr a (-2,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2947 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2948 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2954 fit),
    True.intro⟩

theorem seat104_2955 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 11 (tr a (-4,7)) (tr a (-2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1112 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1118 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1119 fit),
    True.intro⟩

theorem seat104_2958 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 11 (tr a (-4,7)) (tr a (-1,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-4,6)) (t:=(-1,6)) (children:=[(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2922 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2923 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2924 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2925 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2926 fit),
    True.intro⟩

theorem seat104_2960 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 11 (tr a (-4,7)) (tr a (-1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1099 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_999 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1104 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1105 fit),
    True.intro⟩

theorem seat104_2963 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 11 (tr a (-6,7)) (tr a (-3,0)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-5,6)) (t:=(-3,0)) (children:=[(-1,1),(0,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1351 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2965 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2966 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2967 fit),
    True.intro⟩

theorem seat104_2969 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,7⟩) :
    Win n 11 (tr a (-5,7)) (tr a (-2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-5,7)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1280 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1134 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1354 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1445 fit),
    True.intro⟩

theorem seat104_2975 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,6⟩) :
    Win n 11 (tr a (-5,6)) (tr a (-3,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-5,6)) (t:=(-3,0)) (children:=[(-1,1),(-1,3),(0,1),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1351 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1352 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2977 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2966 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2967 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2978 fit),
    True.intro⟩

theorem seat104_2989 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 11 (tr a (-5,7)) (tr a (-3,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-4,6)) (t:=(-3,6)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2938 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2990 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1570 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2940 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2942 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2991 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2992 fit),
    True.intro⟩

theorem seat104_2995 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,6⟩) :
    Win n 11 (tr a (-6,6)) (tr a (-5,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-6,6)) (t:=(1,0)) (children:=[(-1,1),(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2335 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2996 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2997 fit),
    True.intro⟩

theorem seat104_2999 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 11 (tr a (-6,7)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-5,6)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1145 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_7411 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_2134 fit),
    True.intro⟩

theorem seat104_2360 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,9⟩) :
    Win n 11 (tr a (-1,7)) (tr a (1,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(1,9)) (children:=[(-1,3),(-1,4),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2361 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1551 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1552 fit),
    True.intro⟩

theorem seat104_2367 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,7,9⟩) :
    Win n 11 (tr a (0,7)) (tr a (2,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(2,9)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2368 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1494 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2370 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1507 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1508 fit),
    True.intro⟩

theorem seat104_2377 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,9⟩) :
    Win n 11 (tr a (-2,6)) (tr a (-4,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat94_34 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat94_35 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1845 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1946 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1947 fit),
    True.intro⟩

theorem seat104_2392 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 11 (tr a (0,8)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2393 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2190 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2401 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1080 fit),
    True.intro⟩

theorem seat104_2404 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,9⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-2,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(-2,9)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1507 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1508 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2370 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2368 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1494 fit),
    True.intro⟩

theorem seat104_2406 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,9⟩) :
    Win n 11 (tr a (0,7)) (tr a (1,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,6)) (t:=(1,9)) (children:=[(-1,3),(-1,4),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2361 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1551 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1552 fit),
    True.intro⟩

theorem seat104_3051 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (5,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(-2,0)) (children:=[(-1,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1214 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2301 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2306 fit),
    True.intro⟩

theorem seat104_3053 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (4,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(4,0)) (children:=[(-1,1),(-1,2),(0,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2309 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2316 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2317 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2333 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2336 fit),
    True.intro⟩

theorem seat104_3054 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,7⟩) :
    Win n 11 (tr a (-3,7)) (tr a (3,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(3,0)) (children:=[(-1,1),(-1,2),(0,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2339 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2317 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2336 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2342 fit),
    True.intro⟩

theorem seat104_3068 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,7⟩) :
    Win n 11 (tr a (-4,7)) (tr a (2,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(2,0)) (children:=[(-1,1),(-1,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2333 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2336 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2350 fit),
    True.intro⟩

theorem seat104_3405 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 11 (tr a (-1,7)) (tr a (5,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_555 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_793 fit),
    True.intro⟩

theorem seat104_3406 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 11 (tr a (-2,7)) (tr a (4,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(0,4)) (children:=[(-1,1),(-1,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1730 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1130 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1112 fit),
    True.intro⟩

theorem seat104_3408 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 11 (tr a (-3,7)) (tr a (3,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1430 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1431 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_879 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1394 fit),
    True.intro⟩

theorem seat104_3094 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 11 (tr a (-1,8)) (tr a (2,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(2,6)) (children:=[(-1,1),(-1,2),(0,1),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3095 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3101 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3102 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2441 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3106 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2748 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3107 fit),
    True.intro⟩

theorem seat104_3108 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 11 (tr a (-2,8)) (tr a (1,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(1,6)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3102 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2747 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2441 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3106 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3107 fit),
    True.intro⟩

theorem seat104_3638 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 11 (tr a (-1,6)) (tr a (-6,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,6)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4731 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat94_34 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1845 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat94_57 fit),
    True.intro⟩

theorem seat104_3523 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,7⟩) :
    Win n 11 (tr a (-4,7)) (tr a (4,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1969 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1979 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2028 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1984 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1985 fit),
    True.intro⟩

theorem seat104_3525 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,7⟩) :
    Win n 11 (tr a (-5,7)) (tr a (3,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-5,7)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2028 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1983 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1984 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2035 fit),
    True.intro⟩

theorem seat104_3528 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,7⟩) :
    Win n 11 (tr a (-3,7)) (tr a (6,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(2,0)) (children:=[(-1,1),(-1,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2803 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2808 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2822 fit),
    True.intro⟩

theorem seat104_3531 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 11 (tr a (-4,8)) (tr a (5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3529 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3530 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2658 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2660 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2873 fit),
    True.intro⟩

theorem seat104_3532 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 11 (tr a (-5,8)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-5,7)) (t:=(4,4)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2859 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2658 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2659 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2872 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2873 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2665 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2666 fit),
    True.intro⟩

theorem seat104_3533 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 11 (tr a (-6,8)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-5,7)) (t:=(3,4)) (children:=[(-1,1),(-1,2),(-1,3),(0,3),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1980 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2028 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1983 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1985 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2034 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2035 fit),
    True.intro⟩

theorem seat104_3534 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 11 (tr a (-6,8)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-5,7)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2028 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1983 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1984 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2035 fit),
    True.intro⟩

theorem seat104_3540 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,7⟩) :
    Win n 11 (tr a (-5,7)) (tr a (-3,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-5,7)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1161 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_826 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1172 fit),
    True.intro⟩

theorem seat104_3544 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 11 (tr a (-5,8)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-5,7)) (t:=(2,5)) (children:=[(-1,1),(-1,3),(0,1),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1206 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1174 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1213 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1219 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1221 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1176 fit),
    True.intro⟩

theorem seat104_3545 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 11 (tr a (-6,8)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-6,7)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1213 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1224 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1219 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1176 fit),
    True.intro⟩

theorem seat104_3562 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,7⟩) :
    Win n 11 (tr a (-2,7)) (tr a (6,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-2,7)) (t:=(2,0)) (children:=[(-1,1),(-1,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2772 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2779 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2796 fit),
    True.intro⟩

theorem seat104_3565 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 11 (tr a (-2,8)) (tr a (5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3563 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3564 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1969 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2028 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1983 fit),
    True.intro⟩

theorem seat104_3573 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 11 (tr a (-4,7)) (tr a (-3,0)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-5,6)) (t:=(-3,0)) (children:=[(-1,1),(0,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1351 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2965 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2966 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2967 fit),
    True.intro⟩

theorem seat104_3576 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 11 (tr a (-3,7)) (tr a (-2,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-3,7)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1146 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_999 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1000 fit),
    True.intro⟩

theorem seat104_3580 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,7⟩) :
    Win n 11 (tr a (-5,7)) (tr a (-4,0)) (tr a (0,1)) := by
  apply checkedMove91 (k:=10) (u:=(-5,7)) (t:=(2,0)) (children:=[(-1,1),(-1,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3581 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3589 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3590 fit),
    True.intro⟩

theorem seat104_3591 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,7⟩) :
    Win n 11 (tr a (-5,7)) (tr a (-4,0)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-5,7)) (t:=(0,4)) (children:=[(-1,1),(-1,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1772 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_671 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3592 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3593 fit),
    True.intro⟩

theorem seat104_3594 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 11 (tr a (-4,7)) (tr a (-3,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1099 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_999 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1104 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1105 fit),
    True.intro⟩

theorem seat104_3600 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,7⟩) :
    Win n 11 (tr a (-4,7)) (tr a (4,0)) (tr a (0,2)) := by
  apply checkedMove91 (k:=10) (u:=(-4,7)) (t:=(0,4)) (children:=[(-1,1),(-1,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_793 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1146 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3601 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3602 fit),
    True.intro⟩

theorem seat104_3211 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,7⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,6)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4731 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat94_34 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1845 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat94_57 fit),
    True.intro⟩

theorem seat104_3629 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,9⟩) :
    Win n 11 (tr a (0,7)) (tr a (3,9)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_468 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2071 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1032 fit),
    True.intro⟩

theorem seat104_3630 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,9⟩) :
    Win n 11 (tr a (0,7)) (tr a (3,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(0,6)) (children:=[(-1,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_463 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_463 fit),
    True.intro⟩

theorem seat104_3628 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,9⟩) :
    Win n 11 (tr a (-1,7)) (tr a (-4,9)) (tr a (0,3)) := by
  apply checkedMove91 (k:=10) (u:=(-1,7)) (t:=(-4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_516 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_539 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_468 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_469 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_598 fit),
    True.intro⟩

#print axioms seat104_3628

end OMA.S_oeis_a225551.SolUpper104
