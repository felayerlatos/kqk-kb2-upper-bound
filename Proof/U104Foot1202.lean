import U104Foot0902
import U104Foot1000
import U104Foot1001
import U104Foot1002
import U104Foot1003
import U104Foot1004
import U104Foot1100
import U104Foot1101
import U104Foot1102
import U104Foot1103
import U91Graph07
import U92Plan02
import U92Plan03
import U92Plan04
import U93Rows1000
import U93Rows1001
import U93Rows1100
import U94Finish
import U95Root
import U96Foot0901
import U96Foot1000
import U96Foot1001
import U96Foot1002
import U96Foot1100
import U96Foot1101
import U96Zone

namespace OMA.S_oeis_a225551.SolUpper104
open SolUpper96 KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat104_2483 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,8,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-3,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(-3,6)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2484 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2473 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_515 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2502 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2509 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2513 fit),
    True.intro⟩

theorem seat104_2521 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (-4,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(-4,1)) (children:=[(-1,2),(-1,3),(0,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2522 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1464 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2230 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2523 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2524 fit),
    True.intro⟩

theorem seat104_2526 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (-5,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1129 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1138 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1139 fit),
    True.intro⟩

theorem seat104_2532 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,8⟩) :
    Win n 12 (tr a (-5,8)) (tr a (1,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-5,8)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1205 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1222 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1223 fit),
    True.intro⟩

theorem seat104_2533 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 12 (tr a (-4,8)) (tr a (-6,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1141 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1138 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1142 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1143 fit),
    True.intro⟩

theorem seat104_2534 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (-5,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1742 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1101 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1743 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1744 fit),
    True.intro⟩

theorem seat104_2479 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 12 (tr a (-4,8)) (tr a (-6,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2413 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2178 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2417 fit),
    True.intro⟩

theorem seat104_2480 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 12 (tr a (-4,8)) (tr a (-6,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1358 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1359 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1360 fit),
    True.intro⟩

theorem seat104_2673 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (-4,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1080 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1101 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1106 fit),
    True.intro⟩

theorem seat104_3023 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (-4,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1129 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1138 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1139 fit),
    True.intro⟩

theorem seat104_3030 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 12 (tr a (-4,8)) (tr a (-5,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1141 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1138 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1142 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1143 fit),
    True.intro⟩

theorem seat104_2543 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (4,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_612 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2465 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2466 fit),
    True.intro⟩

theorem seat104_2564 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(4,6)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2565 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1034 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1035 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1559 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1229 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_951 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_750 fit),
    True.intro⟩

theorem seat104_2544 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1034 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1035 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1226 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_951 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_750 fit),
    True.intro⟩

theorem seat104_2591 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2173 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2592 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2593 fit),
    True.intro⟩

theorem seat104_2567 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_951 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_750 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_953 fit),
    True.intro⟩

theorem seat104_3659 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(5,4)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2616 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2617 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2618 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2614 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2608 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2613 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2278 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2284 fit),
    True.intro⟩

theorem seat104_2464 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_612 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2465 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2466 fit),
    True.intro⟩

theorem seat104_2437 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(3,6)) (children:=[(-1,3),(-1,4),(-1,5),(0,5),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2438 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_464 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_712 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2441 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1155 fit),
    True.intro⟩

theorem seat104_2737 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1283 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1291 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1292 fit),
    True.intro⟩

theorem seat104_3702 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (5,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2044 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2061 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1419 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2070 fit),
    True.intro⟩

theorem seat104_3706 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,7⟩) :
    Win n 12 (tr a (-1,7)) (tr a (5,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(0,6)) (t:=(5,6)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_3707 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_3708 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_3709 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_3724 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_223 fit),
    True.intro⟩

theorem seat104_3725 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (4,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1419 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1441 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1442 fit),
    True.intro⟩

theorem seat104_3340 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2044 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2061 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1419 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2070 fit),
    True.intro⟩

theorem seat104_3341 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3338 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3342 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3339 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1174 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1175 fit),
    True.intro⟩

theorem seat104_3728 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,7⟩) :
    Win n 12 (tr a (-3,7)) (tr a (5,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3338 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3342 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3339 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1174 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1175 fit),
    True.intro⟩

theorem seat104_3729 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 12 (tr a (-3,7)) (tr a (5,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,6)) (t:=(5,6)) (children:=[(-1,4),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_3730 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_3731 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_3732 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_773 fit),
    True.intro⟩

theorem seat104_3741 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,7⟩) :
    Win n 12 (tr a (-4,7)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3339 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3422 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1174 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2102 fit),
    True.intro⟩

theorem seat104_3743 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,7⟩) :
    Win n 12 (tr a (-5,7)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,6)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_3732 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_773 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_774 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_775 fit),
    True.intro⟩

theorem seat104_2628 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(1,7)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_778 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_801 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_595 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_555 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    True.intro⟩

theorem seat104_3624 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (-6,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_820 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_872 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3174 fit),
    True.intro⟩

theorem seat104_3625 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (-6,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1283 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1291 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1292 fit),
    True.intro⟩

theorem seat104_3221 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(4,6)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2565 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1034 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1035 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1559 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1229 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_951 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_750 fit),
    True.intro⟩

theorem seat104_3222 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1034 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1035 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1226 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_951 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_750 fit),
    True.intro⟩

theorem seat104_3417 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(5,5)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3418 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3419 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3420 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3337 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3342 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3421 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3339 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3422 fit),
    True.intro⟩

theorem seat104_3423 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(5,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3424 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3427 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3428 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1124 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1125 fit),
    True.intro⟩

theorem seat104_3308 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (4,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1283 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1291 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1292 fit),
    True.intro⟩

theorem seat104_3228 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 12 (tr a (0,7)) (tr a (5,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(0,6)) (t:=(5,3)) (children:=[(-1,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_3229 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_3230 fit),
    True.intro⟩

theorem seat104_3310 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 12 (tr a (0,7)) (tr a (5,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(3,5)) (children:=[(-1,4),(0,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2553 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_498 fit),
    True.intro⟩

theorem seat104_3314 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 12 (tr a (-4,8)) (tr a (2,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-4,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1358 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1359 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1360 fit),
    True.intro⟩

theorem seat104_2744 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1798 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1799 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1800 fit),
    True.intro⟩

theorem seat104_3231 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,7⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-6,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_555 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_595 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_801 fit),
    True.intro⟩

theorem seat104_3283 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-6,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(1,3)) (children:=[(-1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_511 fit),
    True.intro⟩

theorem seat104_3232 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,7⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-5,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(-5,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1227 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1228 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_467 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1854 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1855 fit),
    True.intro⟩

theorem seat104_3235 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 12 (tr a (0,7)) (tr a (4,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(0,6)) (t:=(4,3)) (children:=[(-1,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_3236 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1404 fit),
    True.intro⟩

theorem seat104_2548 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-5,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_611 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_612 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_636 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_744 fit),
    True.intro⟩

theorem seat104_2552 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,7⟩) :
    Win n 12 (tr a (-2,7)) (tr a (-6,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(-5,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_595 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2553 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2554 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2555 fit),
    True.intro⟩

theorem seat104_2556 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 12 (tr a (-2,7)) (tr a (-6,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_314 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_303 fit),
    True.intro⟩

theorem seat104_3022 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,7⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_555 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_497 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_595 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_801 fit),
    True.intro⟩

theorem seat104_2679 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,7⟩) :
    Win n 12 (tr a (-2,7)) (tr a (-4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(-5,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_595 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2553 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2554 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2555 fit),
    True.intro⟩

theorem seat104_2683 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 12 (tr a (-4,7)) (tr a (-6,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(-5,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_923 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1774 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_924 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1792 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1793 fit),
    True.intro⟩

theorem seat104_2684 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,7⟩) :
    Win n 12 (tr a (-4,7)) (tr a (-6,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1028 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1444 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1445 fit),
    True.intro⟩

theorem seat104_3275 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (2,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1836 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_809 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2461 fit),
    True.intro⟩

theorem seat104_2798 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-4,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(-4,7)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2799 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2809 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2810 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2811 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2821 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_961 fit),
    True.intro⟩

theorem seat104_2762 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (3,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(3,7)) (children:=[(-1,1),(-1,2),(0,1),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2763 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2780 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2786 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2793 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2795 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2797 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1138 fit),
    True.intro⟩

theorem seat104_2752 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (3,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(1,7)) (t:=(3,1)) (children:=[(-1,2),(-1,3),(0,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2753 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2754 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1264 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2757 fit),
    True.intro⟩

theorem seat104_2758 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (3,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1828 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1832 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1798 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1833 fit),
    True.intro⟩

theorem seat104_2760 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (2,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1798 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1799 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1800 fit),
    True.intro⟩

theorem seat104_2761 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1836 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_809 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2461 fit),
    True.intro⟩

theorem seat104_2578 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1283 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1291 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1292 fit),
    True.intro⟩

theorem seat104_3074 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (3,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(3,7)) (children:=[(-1,1),(-1,2),(0,1),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3075 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3076 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3077 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1095 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3079 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_3080 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1108 fit),
    True.intro⟩

theorem seat104_3082 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (3,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2171 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2172 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2173 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2076 fit),
    True.intro⟩

theorem seat104_2605 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (3,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(3,1)) (children:=[(-1,2),(-1,3),(0,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2250 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2606 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1325 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2609 fit),
    True.intro⟩

theorem seat104_2610 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (3,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2171 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2172 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2173 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_2076 fit),
    True.intro⟩

theorem seat104_2630 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (1,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1129 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1138 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1139 fit),
    True.intro⟩

theorem seat104_3085 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (1,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-3,8)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1129 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1138 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1139 fit),
    True.intro⟩

theorem seat104_3087 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (2,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2173 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2592 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2593 fit),
    True.intro⟩

theorem seat104_3220 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (4,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-1,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1798 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1799 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1800 fit),
    True.intro⟩

theorem seat104_3223 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 12 (tr a (-3,8)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1028 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1444 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1445 fit),
    True.intro⟩

theorem seat104_2582 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 12 (tr a (-2,8)) (tr a (-4,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(-2,8)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1080 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1101 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1106 fit),
    True.intro⟩

theorem seat104_2585 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (2,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_612 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2465 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2466 fit),
    True.intro⟩

theorem seat104_2597 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (-5,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(-5,1)) (children:=[(-1,2),(-1,3),(0,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2598 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2599 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1519 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2601 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2602 fit),
    True.intro⟩

#print axioms seat104_2597

end OMA.S_oeis_a225551.SolUpper104
