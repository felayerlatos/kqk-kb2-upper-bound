import U104Foot1200
import U104Foot1201
import U104Foot1202
import U104Foot1203
import U104Foot1204
import U104Foot1300
import U104Foot1301
import U104Foot1302
import U104Foot1400
import U104Foot1401
import U104Foot1402
import U93Rows1400
import U94Finish
import U95Root
import U96Foot1200
import U96Foot1201
import U96Foot1300
import U96Foot1400
import U96Zone

namespace OMA.S_oeis_a225551.SolUpper104
open SolUpper96 KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat104_2210 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,10,9⟩) :
    Win n 15 (tr a (0,9)) (tr a (1,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(1,8)) (t:=(1,7)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2211 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2219 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2220 fit),
    link91 (d:=0) (m:=true) (c:=⟨-10,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2222 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2147 fit),
    True.intro⟩

theorem seat104_2297 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-2,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(-2,7)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2222 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2286 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2147 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2211 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2220 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2298 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2345 fit),
    True.intro⟩

theorem seat104_2353 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,9⟩) :
    Win n 15 (tr a (-2,9)) (tr a (-3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(-2,6)) (children:=[(-1,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1561 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1613 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1646 fit),
    True.intro⟩

theorem seat104_1 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,9⟩) :
    Win n 15 (tr a (-2,9)) (tr a (-2,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(-2,2)) (children:=[(-1,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1078 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1258 fit),
    True.intro⟩

theorem seat104_1560 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,9⟩) :
    Win n 15 (tr a (-2,9)) (tr a (-2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(-2,6)) (children:=[(-1,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1561 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1613 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1646 fit),
    True.intro⟩

theorem seat104_1719 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,10,9⟩) :
    Win n 15 (tr a (0,9)) (tr a (6,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(0,9)) (t:=(-2,2)) (children:=[(-1,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1872 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1721 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1796 fit),
    True.intro⟩

theorem seat104_1917 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,9⟩) :
    Win n 15 (tr a (0,9)) (tr a (6,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(0,9)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1918 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2039 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2040 fit),
    True.intro⟩

theorem seat104_3616 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,9⟩) :
    Win n 15 (tr a (-3,9)) (tr a (-3,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-3,9)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3016 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1543 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3017 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3018 fit),
    True.intro⟩

theorem seat104_3797 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-1,3)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(0,8)) (t:=(-1,3)) (children:=[(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1749 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3799 fit),
    True.intro⟩

theorem seat104_3803 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,9⟩) :
    Win n 15 (tr a (-3,9)) (tr a (-3,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-3,9)) (t:=(-3,6)) (children:=[(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3804 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1613 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3366 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3807 fit),
    True.intro⟩

theorem seat104_3809 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,9⟩) :
    Win n 15 (tr a (-4,9)) (tr a (-4,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-4,9)) (t:=(-4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1613 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1646 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3366 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3367 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3368 fit),
    True.intro⟩

theorem seat104_3361 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,10⟩) :
    Win n 15 (tr a (-1,10)) (tr a (-2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(-2,6)) (children:=[(-1,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1561 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1613 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1646 fit),
    True.intro⟩

theorem seat104_3161 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,9⟩) :
    Win n 15 (tr a (-3,9)) (tr a (-4,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(-4,6)) (children:=[(-1,2),(-1,4),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2483 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2514 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2515 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2520 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2534 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2535 fit),
    True.intro⟩

theorem seat104_3363 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,9⟩) :
    Win n 15 (tr a (-4,9)) (tr a (-5,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-3,8)) (t:=(-5,6)) (children:=[(-1,3),(-1,4),(0,2),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2673 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2515 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2520 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2535 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3364 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2686 fit),
    True.intro⟩

theorem seat104_3365 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,10⟩) :
    Win n 15 (tr a (-3,10)) (tr a (-4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-4,9)) (t:=(-4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1613 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1646 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3366 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3367 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3368 fit),
    True.intro⟩

theorem seat104_3697 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,9⟩) :
    Win n 15 (tr a (-2,9)) (tr a (4,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3698 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3757 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3761 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3044 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3045 fit),
    True.intro⟩

theorem seat104_3764 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,9⟩) :
    Win n 15 (tr a (-3,9)) (tr a (3,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-3,9)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3761 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3765 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3044 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2915 fit),
    True.intro⟩

theorem seat104_2740 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,9⟩) :
    Win n 15 (tr a (0,9)) (tr a (5,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(0,9)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1918 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2039 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2040 fit),
    True.intro⟩

theorem seat104_3301 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,9⟩) :
    Win n 15 (tr a (0,9)) (tr a (5,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(0,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2741 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3091 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2743 fit),
    True.intro⟩

theorem seat104_3302 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,9⟩) :
    Win n 15 (tr a (0,9)) (tr a (5,3)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(0,9)) (t:=(0,8)) (children:=[(-1,5),(-1,6),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2179 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2827 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2179 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2827 fit),
    True.intro⟩

theorem seat104_3306 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (4,3)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(0,8)) (t:=(4,3)) (children:=[(-1,5),(-1,6),(0,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3281 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1593 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3280 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1590 fit),
    True.intro⟩

theorem seat104_3315 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 15 (tr a (-2,9)) (tr a (3,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3316 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3317 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2829 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3041 fit),
    True.intro⟩

theorem seat104_3768 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,10⟩) :
    Win n 15 (tr a (-1,10)) (tr a (-3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(-3,6)) (children:=[(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3109 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2741 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3020 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3033 fit),
    True.intro⟩

theorem seat104_3772 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,9⟩) :
    Win n 15 (tr a (-2,9)) (tr a (-4,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(-4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2741 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3091 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3020 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3034 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3773 fit),
    True.intro⟩

theorem seat104_3499 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-3,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(-3,6)) (children:=[(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3109 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2741 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3020 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3033 fit),
    True.intro⟩

theorem seat104_3277 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-4,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(-4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2590 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2563 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2536 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2672 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2693 fit),
    True.intro⟩

theorem seat104_3278 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-4,3)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(0,8)) (t:=(-4,3)) (children:=[(-1,5),(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1590 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3280 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3281 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1593 fit),
    True.intro⟩

theorem seat104_3263 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (2,3)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(0,8)) (t:=(2,3)) (children:=[(-1,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1153 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1154 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3268 fit),
    True.intro⟩

theorem seat104_3289 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,9⟩) :
    Win n 15 (tr a (-2,9)) (tr a (1,3)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-1,8)) (t:=(1,3)) (children:=[(-1,6),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3290 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1154 fit),
    True.intro⟩

theorem seat104_3780 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,10⟩) :
    Win n 15 (tr a (-2,10)) (tr a (-4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(-4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2590 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2563 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2536 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2672 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2693 fit),
    True.intro⟩

theorem seat104_3645 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (2,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(2,7)) (children:=[(-1,2),(-1,3),(0,2),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3074 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3082 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3083 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2578 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3084 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3085 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1137 fit),
    True.intro⟩

theorem seat104_3646 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,9⟩) :
    Win n 15 (tr a (-2,9)) (tr a (1,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-3,8)) (t:=(1,7)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3083 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3087 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2578 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3084 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1137 fit),
    True.intro⟩

theorem seat104_2580 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (2,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(2,2)) (children:=[(-1,3),(-1,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2581 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2586 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_2108 fit),
    True.intro⟩

theorem seat104_2671 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-4,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(-4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2590 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2563 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2536 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2672 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2693 fit),
    True.intro⟩

theorem seat104_3185 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,10,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-4,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_875 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1918 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3186 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3187 fit),
    True.intro⟩

theorem seat104_3189 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,9⟩) :
    Win n 15 (tr a (-3,9)) (tr a (-6,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-3,9)) (t:=(-2,2)) (children:=[(-1,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3190 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3191 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3192 fit),
    True.intro⟩

theorem seat104_3193 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,9⟩) :
    Win n 15 (tr a (-3,9)) (tr a (-6,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-3,9)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3016 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1543 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3017 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3018 fit),
    True.intro⟩

theorem seat104_3674 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,9⟩) :
    Win n 15 (tr a (-4,9)) (tr a (-4,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-4,9)) (t:=(-2,6)) (children:=[(-1,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2985 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3010 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3011 fit),
    True.intro⟩

theorem seat104_3650 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-2,9)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(-2,2)) (children:=[(-1,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,10,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3651 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3652 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3653 fit),
    True.intro⟩

theorem seat104_3655 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-2,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(-2,6)) (children:=[(-1,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2463 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2476 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3160 fit),
    True.intro⟩

theorem seat104_3656 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,9⟩) :
    Win n 15 (tr a (-2,9)) (tr a (-3,9)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(4,2)) (children:=[(-1,3),(-1,4),(0,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3657 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2041 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2141 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2881 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2886 fit),
    True.intro⟩

theorem seat104_3662 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,9⟩) :
    Win n 15 (tr a (-2,9)) (tr a (-3,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(-3,6)) (children:=[(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3149 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2476 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3162 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3168 fit),
    True.intro⟩

theorem seat104_3663 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,9⟩) :
    Win n 15 (tr a (-3,9)) (tr a (-4,9)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-3,9)) (t:=(3,2)) (children:=[(-1,3),(-1,4),(0,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2042 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2141 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2886 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3664 fit),
    True.intro⟩

theorem seat104_3666 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,9⟩) :
    Win n 15 (tr a (-3,9)) (tr a (-4,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-3,9)) (t:=(-1,6)) (children:=[(0,3),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2919 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2986 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3006 fit),
    True.intro⟩

theorem seat104_2482 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-4,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(-4,6)) (children:=[(-1,2),(-1,4),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2483 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2514 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2515 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2520 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2534 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2535 fit),
    True.intro⟩

theorem seat104_2825 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(-4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2590 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2563 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2536 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2672 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2693 fit),
    True.intro⟩

theorem seat104_2826 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,9⟩) :
    Win n 15 (tr a (-2,9)) (tr a (-4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(-5,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2536 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2558 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2672 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2827 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2828 fit),
    True.intro⟩

theorem seat104_2840 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,10,9⟩) :
    Win n 15 (tr a (-2,9)) (tr a (-4,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2841 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2842 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2843 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2877 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2878 fit),
    True.intro⟩

theorem seat104_2880 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,9⟩) :
    Win n 15 (tr a (-4,9)) (tr a (-6,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-4,9)) (t:=(2,2)) (children:=[(-1,3),(-1,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2881 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2886 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2892 fit),
    True.intro⟩

theorem seat104_2918 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,9⟩) :
    Win n 15 (tr a (-4,9)) (tr a (-6,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-4,9)) (t:=(-2,6)) (children:=[(-1,3),(-1,4),(0,3),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2919 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2985 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2986 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3006 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3010 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3011 fit),
    True.intro⟩

theorem seat104_3015 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,9⟩) :
    Win n 15 (tr a (-3,9)) (tr a (-5,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-3,9)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3016 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1543 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3017 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3018 fit),
    True.intro⟩

theorem seat104_3019 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,9⟩) :
    Win n 15 (tr a (-3,9)) (tr a (-5,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-3,9)) (t:=(-5,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3020 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3033 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3034 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3038 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3043 fit),
    True.intro⟩

theorem seat104_3073 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,9⟩) :
    Win n 15 (tr a (-2,9)) (tr a (2,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(2,7)) (children:=[(-1,2),(-1,3),(0,2),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3074 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3082 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3083 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2578 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3084 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3085 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1137 fit),
    True.intro⟩

theorem seat104_3086 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,9⟩) :
    Win n 15 (tr a (-3,9)) (tr a (1,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-3,8)) (t:=(1,7)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3083 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3087 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2578 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3084 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1137 fit),
    True.intro⟩

theorem seat104_3413 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,9⟩) :
    Win n 15 (tr a (-3,9)) (tr a (2,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-3,9)) (t:=(2,2)) (children:=[(-1,3),(-1,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3414 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3431 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3432 fit),
    True.intro⟩

theorem seat104_3294 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,9⟩) :
    Win n 15 (tr a (-2,9)) (tr a (-5,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3295 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1582 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3296 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3297 fit),
    True.intro⟩

theorem seat104_3298 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,9⟩) :
    Win n 15 (tr a (-2,9)) (tr a (-5,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(-2,6)) (children:=[(-1,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1561 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1613 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1646 fit),
    True.intro⟩

theorem seat104_3322 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,10⟩) :
    Win n 15 (tr a (-2,10)) (tr a (-3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(-3,6)) (children:=[(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3109 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2741 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3020 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3033 fit),
    True.intro⟩

theorem seat104_3325 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (4,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3326 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3328 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3316 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2829 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2833 fit),
    True.intro⟩

theorem seat104_3214 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-5,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3215 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2841 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2843 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3216 fit),
    True.intro⟩

theorem seat104_3668 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-6,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3215 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2841 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2843 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3216 fit),
    True.intro⟩

theorem seat104_3256 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,9⟩) :
    Win n 15 (tr a (-2,9)) (tr a (-3,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(-3,6)) (children:=[(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3149 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2476 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3162 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3168 fit),
    True.intro⟩

theorem seat104_3258 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,9⟩) :
    Win n 15 (tr a (-3,9)) (tr a (-4,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-3,9)) (t:=(-4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2476 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3160 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3162 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3259 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3260 fit),
    True.intro⟩

theorem seat104_2714 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,9⟩) :
    Win n 15 (tr a (0,9)) (tr a (4,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(0,9)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2715 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2730 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2731 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2410 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2411 fit),
    True.intro⟩

theorem seat104_3619 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,10,10⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-4,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_875 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1918 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3186 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3187 fit),
    True.intro⟩

theorem seat104_3515 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,9⟩) :
    Win n 15 (tr a (-3,9)) (tr a (-1,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-4,8)) (t:=(-1,7)) (children:=[(0,2),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3516 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3535 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3536 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3546 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3549 fit),
    True.intro⟩

theorem seat104_3550 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,9⟩) :
    Win n 15 (tr a (-3,9)) (tr a (-1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-3,9)) (t:=(-2,6)) (children:=[(-1,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3551 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3552 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3553 fit),
    True.intro⟩

theorem seat104_3554 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,9⟩) :
    Win n 15 (tr a (-4,9)) (tr a (-2,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-3,8)) (t:=(-2,7)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3555 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3566 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3567 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3568 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3569 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3570 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3606 fit),
    True.intro⟩

theorem seat104_3090 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,9⟩) :
    Win n 15 (tr a (-2,9)) (tr a (-4,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(-4,6)) (children:=[(-1,2),(-1,4),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2483 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2514 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2515 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2520 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2534 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2535 fit),
    True.intro⟩

theorem seat104_3467 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,9⟩) :
    Win n 15 (tr a (-2,9)) (tr a (-5,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3295 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1582 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3296 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3297 fit),
    True.intro⟩

theorem seat104_3468 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,9⟩) :
    Win n 15 (tr a (-2,9)) (tr a (-5,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(-5,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2536 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2558 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2672 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2827 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2828 fit),
    True.intro⟩

theorem seat104_3469 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-4,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(-4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2590 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2563 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2536 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2672 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2693 fit),
    True.intro⟩

#print axioms seat104_3469

end OMA.S_oeis_a225551.SolUpper104
