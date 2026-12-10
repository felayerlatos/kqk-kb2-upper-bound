import U104Foot1100
import U104Foot1200
import U104Foot1201
import U104Foot1202
import U104Foot1203
import U104Foot1300
import U104Foot1301
import U104Foot1302
import U92Plan04
import U93Rows1300
import U93Rows1301
import U94Finish
import U95Root
import U96Foot1200
import U96Foot1300
import U96Foot1301
import U96Zone

namespace OMA.S_oeis_a225551.SolUpper104
open SolUpper96 KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat104_3647 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3219 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3488 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3375 fit),
    True.intro⟩

theorem seat104_2736 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_875 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_968 fit),
    True.intro⟩

theorem seat104_2581 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,9⟩) :
    Win n 14 (tr a (0,9)) (tr a (3,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(1,8)) (t:=(3,2)) (children:=[(-1,3),(-1,4),(0,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2582 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2583 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2584 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2585 fit),
    True.intro⟩

theorem seat104_2586 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 14 (tr a (0,9)) (tr a (3,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,8)) (t:=(3,2)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1635 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1835 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1856 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1827 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1632 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1873 fit),
    True.intro⟩

theorem seat104_2588 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (2,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_875 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_968 fit),
    True.intro⟩

theorem seat104_2589 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2590 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2563 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2594 fit),
    True.intro⟩

theorem seat104_2595 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,9⟩) :
    Win n 14 (tr a (0,9)) (tr a (3,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(3,8)) (children:=[(-1,2),(-1,3),(0,2),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2596 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2611 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2620 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2627 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2629 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2631 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2632 fit),
    True.intro⟩

theorem seat104_2633 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (-4,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(-4,8)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(1,2),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2634 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2649 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2650 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2651 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2667 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2669 fit),
    True.intro⟩

theorem seat104_3179 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,9⟩) :
    Win n 14 (tr a (0,9)) (tr a (3,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,8)) (t:=(3,8)) (children:=[(-1,3),(-1,5),(0,3),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2444 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2454 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2458 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2459 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2460 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_249 fit),
    True.intro⟩

theorem seat104_3181 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (-4,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(-4,2)) (children:=[(-1,3),(-1,4),(0,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3182 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2584 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2583 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3183 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3184 fit),
    True.intro⟩

theorem seat104_3186 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (-5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(-5,5)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_4 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_610 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_745 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2716 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1853 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2726 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2517 fit),
    True.intro⟩

theorem seat104_3188 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (-5,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1444 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1543 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1558 fit),
    True.intro⟩

theorem seat104_3190 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (-1,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2410 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2411 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2412 fit),
    True.intro⟩

theorem seat104_3191 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 14 (tr a (-4,9)) (tr a (-3,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-3,8)) (t:=(-3,2)) (children:=[(-1,3),(0,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1079 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1108 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1184 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1195 fit),
    True.intro⟩

theorem seat104_3192 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,9⟩) :
    Win n 14 (tr a (-4,9)) (tr a (-3,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-4,9)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3039 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3041 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3042 fit),
    True.intro⟩

theorem seat104_3194 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (1,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1444 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1543 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1558 fit),
    True.intro⟩

theorem seat104_3195 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-3,8)) (t:=(1,8)) (children:=[(-1,4),(-1,5),(0,4),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2632 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1726 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3197 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2835 fit),
    True.intro⟩

theorem seat104_3670 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,9⟩) :
    Win n 14 (tr a (-4,9)) (tr a (-4,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-3,8)) (t:=(-4,8)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(1,2),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3612 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3671 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3613 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3614 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3672 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3673 fit),
    True.intro⟩

theorem seat104_2985 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,9⟩) :
    Win n 14 (tr a (-3,9)) (tr a (-1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1614 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1644 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1645 fit),
    True.intro⟩

theorem seat104_3010 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,9⟩) :
    Win n 14 (tr a (-5,9)) (tr a (-3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-5,9)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2893 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2915 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2916 fit),
    True.intro⟩

theorem seat104_3011 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,9⟩) :
    Win n 14 (tr a (-5,9)) (tr a (-3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-5,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3012 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3013 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3014 fit),
    True.intro⟩

theorem seat104_3651 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,10,9⟩) :
    Win n 14 (tr a (0,9)) (tr a (1,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3173 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2841 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2842 fit),
    True.intro⟩

theorem seat104_3652 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (-3,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-3,8)) (t:=(-3,2)) (children:=[(-1,3),(0,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1079 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1108 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1184 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1195 fit),
    True.intro⟩

theorem seat104_3653 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (-3,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2569 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2576 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3171 fit),
    True.intro⟩

theorem seat104_3654 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (-2,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1562 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1582 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1612 fit),
    True.intro⟩

theorem seat104_3657 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (5,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(5,2)) (children:=[(-1,3),(-1,4),(0,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3658 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3661 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2071 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2882 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2072 fit),
    True.intro⟩

theorem seat104_2881 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,9⟩) :
    Win n 14 (tr a (-3,9)) (tr a (3,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-4,8)) (t:=(3,2)) (children:=[(-1,3),(-1,4),(0,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2882 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2072 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2136 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2883 fit),
    True.intro⟩

theorem seat104_2886 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,9⟩) :
    Win n 14 (tr a (-3,9)) (tr a (3,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(3,2)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2166 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2887 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2167 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2168 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2890 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2891 fit),
    True.intro⟩

theorem seat104_3664 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,9⟩) :
    Win n 14 (tr a (-4,9)) (tr a (2,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-5,8)) (t:=(2,2)) (children:=[(-1,3),(-1,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2135 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2136 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3665 fit),
    True.intro⟩

theorem seat104_2919 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,9⟩) :
    Win n 14 (tr a (-3,9)) (tr a (-1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-4,8)) (t:=(-1,6)) (children:=[(0,2),(0,4),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2920 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2956 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2957 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2982 fit),
    True.intro⟩

theorem seat104_2986 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,9⟩) :
    Win n 14 (tr a (-4,9)) (tr a (-2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-5,8)) (t:=(-2,6)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(1,2),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2920 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2987 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2956 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2957 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2988 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3004 fit),
    True.intro⟩

theorem seat104_3006 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,9⟩) :
    Win n 14 (tr a (-4,9)) (tr a (-2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-4,8)) (t:=(-2,6)) (children:=[(-1,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3007 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3008 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3009 fit),
    True.intro⟩

theorem seat104_2408 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,9⟩) :
    Win n 14 (tr a (-3,9)) (tr a (-4,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1614 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1644 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1645 fit),
    True.intro⟩

theorem seat104_2356 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 14 (tr a (0,9)) (tr a (1,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,8)) (t:=(1,9)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2357 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2358 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2359 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2390 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2403 fit),
    True.intro⟩

theorem seat104_3675 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (-3,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,8)) (t:=(-3,8)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2459 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2460 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_249 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2458 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2444 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2454 fit),
    True.intro⟩

theorem seat104_3679 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,9⟩) :
    Win n 14 (tr a (-3,9)) (tr a (-5,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1614 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1644 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1645 fit),
    True.intro⟩

theorem seat104_2558 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (-4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(-4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2437 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_465 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1908 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2561 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2562 fit),
    True.intro⟩

theorem seat104_2750 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (-3,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(0,8)) (t:=(-3,7)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(1,2),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2751 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2760 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2761 fit),
    link91 (d:=0) (m:=true) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2762 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2798 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2824 fit),
    True.intro⟩

theorem seat104_2827 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,9⟩) :
    Win n 14 (tr a (-3,9)) (tr a (-6,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1259 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1361 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1417 fit),
    True.intro⟩

theorem seat104_2828 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,9⟩) :
    Win n 14 (tr a (-3,9)) (tr a (-6,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2829 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2833 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2834 fit),
    True.intro⟩

theorem seat104_2836 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (-4,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-3,8)) (t:=(-4,2)) (children:=[(-1,3),(-1,4),(0,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2837 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1738 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1747 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2838 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2839 fit),
    True.intro⟩

theorem seat104_2843 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (-4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-3,8)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,2),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1740 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1748 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2844 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1745 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2851 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1759 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1794 fit),
    True.intro⟩

theorem seat104_2877 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,9⟩) :
    Win n 14 (tr a (-3,9)) (tr a (-5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(-5,5)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_4 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_610 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_745 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2716 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1853 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2726 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2517 fit),
    True.intro⟩

theorem seat104_2879 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,9⟩) :
    Win n 14 (tr a (-3,9)) (tr a (-5,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1614 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1644 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1645 fit),
    True.intro⟩

theorem seat104_2892 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,9⟩) :
    Win n 14 (tr a (-5,9)) (tr a (1,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-5,9)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2893 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2915 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2916 fit),
    True.intro⟩

theorem seat104_3038 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,9⟩) :
    Win n 14 (tr a (-4,9)) (tr a (-6,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-4,9)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3039 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3041 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3042 fit),
    True.intro⟩

theorem seat104_3043 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,9⟩) :
    Win n 14 (tr a (-4,9)) (tr a (-6,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-4,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3044 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3045 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3046 fit),
    True.intro⟩

theorem seat104_3049 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (3,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(3,7)) (children:=[(-1,2),(-1,4),(0,2),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3050 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1758 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3058 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3071 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2697 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2698 fit),
    True.intro⟩

theorem seat104_3072 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2590 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2563 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2594 fit),
    True.intro⟩

theorem seat104_3088 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,9⟩) :
    Win n 14 (tr a (-3,9)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2829 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2833 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2834 fit),
    True.intro⟩

theorem seat104_3379 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (4,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(4,8)) (children:=[(-1,2),(-1,4),(0,2),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3380 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3384 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3385 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3396 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3399 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3400 fit),
    True.intro⟩

theorem seat104_3401 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (4,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2590 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2563 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2594 fit),
    True.intro⟩

theorem seat104_3402 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (3,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-3,8)) (t:=(3,8)) (children:=[(-1,2),(-1,3),(0,2),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3385 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3403 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3396 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3400 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3410 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3411 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3412 fit),
    True.intro⟩

theorem seat104_3414 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (3,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-3,8)) (t:=(3,2)) (children:=[(-1,3),(-1,4),(0,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3415 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3416 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3429 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3430 fit),
    True.intro⟩

theorem seat104_3431 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (3,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(3,2)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2166 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2887 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2167 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2168 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2890 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2891 fit),
    True.intro⟩

theorem seat104_3432 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,9⟩) :
    Win n 14 (tr a (-4,9)) (tr a (1,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-4,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3433 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3461 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3462 fit),
    True.intro⟩

theorem seat104_3463 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,9⟩) :
    Win n 14 (tr a (-3,9)) (tr a (2,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3330 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3356 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3357 fit),
    True.intro⟩

theorem seat104_3464 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,9⟩) :
    Win n 14 (tr a (-3,9)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2829 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2833 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2834 fit),
    True.intro⟩

theorem seat104_3296 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 14 (tr a (-3,9)) (tr a (-4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-3,8)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,2),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1740 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1748 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2844 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1745 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2851 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1759 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1794 fit),
    True.intro⟩

theorem seat104_3319 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,10⟩) :
    Win n 14 (tr a (0,10)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3092 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3109 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3320 fit),
    True.intro⟩

theorem seat104_3326 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,9⟩) :
    Win n 14 (tr a (0,9)) (tr a (5,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(1,8)) (t:=(5,6)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(0,5),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3327 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2694 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2695 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2548 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2550 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2543 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2564 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2544 fit),
    True.intro⟩

theorem seat104_3328 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,9⟩) :
    Win n 14 (tr a (0,9)) (tr a (5,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(1,8)) (t:=(5,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2694 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2695 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2549 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2564 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2544 fit),
    True.intro⟩

theorem seat104_3329 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,9⟩) :
    Win n 14 (tr a (-3,9)) (tr a (2,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3330 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3356 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3357 fit),
    True.intro⟩

theorem seat104_3667 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 14 (tr a (0,9)) (tr a (5,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2841 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2842 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3173 fit),
    True.intro⟩

theorem seat104_3257 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,9⟩) :
    Win n 14 (tr a (-3,9)) (tr a (-4,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1614 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1644 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1645 fit),
    True.intro⟩

theorem seat104_3641 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (-5,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1562 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1582 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1612 fit),
    True.intro⟩

theorem seat104_2715 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (-5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(-5,5)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_4 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_610 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_745 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2716 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1853 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2726 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2517 fit),
    True.intro⟩

theorem seat104_2731 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,9⟩) :
    Win n 14 (tr a (0,9)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(1,8)) (t:=(4,5)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2716 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1841 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1853 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_4 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_745 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1836 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_809 fit),
    True.intro⟩

theorem seat104_3501 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (-6,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1444 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1543 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1558 fit),
    True.intro⟩

theorem seat104_3110 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (3,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(3,9)) (children:=[(-1,3),(-1,4),(0,3),(0,5),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3111 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3112 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3113 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3114 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3115 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3116 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3117 fit),
    True.intro⟩

theorem seat104_3620 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,10,10⟩) :
    Win n 14 (tr a (0,9)) (tr a (3,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3173 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2841 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2842 fit),
    True.intro⟩

theorem seat104_3621 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 14 (tr a (-1,9)) (tr a (2,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_875 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_968 fit),
    True.intro⟩

#print axioms seat104_3621

end OMA.S_oeis_a225551.SolUpper104
