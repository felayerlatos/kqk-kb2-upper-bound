import U104Foot1300
import U104Foot1301
import U104Foot1302
import U104Foot1400
import U104Foot1401
import U104Foot1402
import U104Foot1500
import U104Foot1501
import U94Finish
import U95Root
import U96Foot1400
import U96Foot1500
import U96Zone

namespace OMA.S_oeis_a225551.SolUpper104
open SolUpper96 KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat104_2407 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,10⟩) :
    Win n 16 (tr a (-1,10)) (tr a (-1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(0,9)) (t:=(-1,7)) (children:=[(0,3),(0,5),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-9,10,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2210 fit),
    link91 (d:=0) (m:=true) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2287 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2297 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2355 fit),
    True.intro⟩

theorem seat104_2742 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,10⟩) :
    Win n 16 (tr a (-2,10)) (tr a (-2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(-2,7)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,10,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2210 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2285 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2287 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2297 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2346 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2353 fit),
    True.intro⟩

theorem seat104_1718 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,9⟩) :
    Win n 16 (tr a (-1,9)) (tr a (-1,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(5,2)) (children:=[(-1,3),(-1,4),(0,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,10,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1719 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1917 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2041 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2042 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2141 fit),
    True.intro⟩

theorem seat104_3782 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,10,10⟩) :
    Win n 16 (tr a (0,10)) (tr a (1,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(1,9)) (t:=(1,3)) (children:=[(-1,4),(-1,6),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3783 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1756 fit),
    link91 (d:=0) (m:=true) (c:=⟨-9,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3797 fit),
    True.intro⟩

theorem seat104_3802 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,10⟩) :
    Win n 16 (tr a (-2,10)) (tr a (-3,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-3,9)) (t:=(-3,3)) (children:=[(-1,4),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3783 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3803 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3808 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3809 fit),
    True.intro⟩

theorem seat104_3321 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,10⟩) :
    Win n 16 (tr a (-2,10)) (tr a (-3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(-3,6)) (children:=[(-1,3),(-1,5),(0,5),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3119 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3149 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3160 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3161 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3162 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3168 fit),
    True.intro⟩

theorem seat104_3362 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,10⟩) :
    Win n 16 (tr a (-3,10)) (tr a (-4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-3,9)) (t:=(-4,6)) (children:=[(-1,4),(-1,5),(0,3),(0,5),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2476 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3160 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3161 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3168 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3363 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3259 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3260 fit),
    True.intro⟩

theorem seat104_3694 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,10⟩) :
    Win n 16 (tr a (-1,10)) (tr a (4,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(4,3)) (children:=[(-1,4),(-1,5),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3695 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3696 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3697 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3763 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3764 fit),
    True.intro⟩

theorem seat104_3766 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,10⟩) :
    Win n 16 (tr a (-1,10)) (tr a (4,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(4,3)) (children:=[(-1,4),(-1,5),(-1,6),(0,4),(0,6),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2740 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3301 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3302 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3305 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3306 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3307 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3315 fit),
    True.intro⟩

theorem seat104_3118 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,10⟩) :
    Win n 16 (tr a (-1,10)) (tr a (-3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(-3,6)) (children:=[(-1,3),(-1,5),(0,5),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3119 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3149 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3160 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3161 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3162 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3168 fit),
    True.intro⟩

theorem seat104_3770 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,10⟩) :
    Win n 16 (tr a (0,10)) (tr a (3,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(1,9)) (t:=(3,3)) (children:=[(-1,4),(-1,5),(0,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3771 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3772 fit),
    link91 (d:=0) (m:=true) (c:=⟨-9,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3499 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1148 fit),
    True.intro⟩

theorem seat104_3775 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,10⟩) :
    Win n 16 (tr a (0,10)) (tr a (3,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(0,9)) (t:=(3,3)) (children:=[(-1,4),(-1,5),(-1,6),(0,4),(1,4),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3276 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3277 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3278 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3271 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1526 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3263 fit),
    True.intro⟩

theorem seat104_3776 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 16 (tr a (-2,10)) (tr a (1,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(1,3)) (children:=[(-1,4),(-1,6),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1526 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3263 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3289 fit),
    True.intro⟩

theorem seat104_3779 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,10⟩) :
    Win n 16 (tr a (-2,10)) (tr a (-4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-3,9)) (t:=(-4,6)) (children:=[(-1,4),(-1,5),(0,3),(0,5),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2476 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3160 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3161 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3168 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3363 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3259 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3260 fit),
    True.intro⟩

theorem seat104_3644 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,10⟩) :
    Win n 16 (tr a (0,10)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(2,7)) (children:=[(-1,3),(-1,5),(0,3),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3470 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3471 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3645 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3646 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3212 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3647 fit),
    True.intro⟩

theorem seat104_3648 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,10⟩) :
    Win n 16 (tr a (-1,10)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3645 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2736 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3646 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3647 fit),
    True.intro⟩

theorem seat104_2579 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,10⟩) :
    Win n 16 (tr a (-1,10)) (tr a (-3,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(0,9)) (t:=(-3,8)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2580 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2588 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2589 fit),
    link91 (d:=0) (m:=true) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2595 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2633 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2671 fit),
    True.intro⟩

theorem seat104_3180 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,9⟩) :
    Win n 16 (tr a (-2,9)) (tr a (1,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(-5,2)) (children:=[(-1,3),(-1,4),(0,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3181 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,10,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3185 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3188 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3189 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3193 fit),
    True.intro⟩

theorem seat104_2209 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,10⟩) :
    Win n 16 (tr a (-1,10)) (tr a (-2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(-2,7)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,10,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2210 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2285 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2287 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2297 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2346 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2353 fit),
    True.intro⟩

theorem seat104_2354 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,10⟩) :
    Win n 16 (tr a (0,10)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(0,9)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2297 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2355 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,10,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2210 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2287 fit),
    True.intro⟩

theorem seat104_3669 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,10⟩) :
    Win n 16 (tr a (-2,10)) (tr a (-3,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-3,9)) (t:=(-3,8)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1443 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1560 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3609 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3670 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3674 fit),
    True.intro⟩

theorem seat104_3811 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,10⟩) :
    Win n 16 (tr a (-2,10)) (tr a (-3,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(-3,9)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(0,5),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3650 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3654 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3655 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3656 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3662 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3663 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3666 fit),
    True.intro⟩

theorem seat104_2481 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,10⟩) :
    Win n 16 (tr a (-1,10)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(0,9)) (t:=(3,6)) (children:=[(-1,3),(-1,4),(-1,5),(0,5),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2482 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2536 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2558 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2563 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2569 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2576 fit),
    True.intro⟩

theorem seat104_2835 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,9⟩) :
    Win n 16 (tr a (-3,9)) (tr a (-5,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=15) (u:=(-3,9)) (t:=(-5,2)) (children:=[(-1,3),(-1,4),(0,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2836 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,10,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2840 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2879 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2880 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2918 fit),
    True.intro⟩

theorem seat104_3048 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,10⟩) :
    Win n 16 (tr a (-1,10)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(2,7)) (children:=[(-1,3),(-1,5),(0,3),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3049 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3072 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3073 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3086 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2696 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3088 fit),
    True.intro⟩

theorem seat104_3378 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,10⟩) :
    Win n 16 (tr a (-1,10)) (tr a (3,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(3,8)) (children:=[(-1,3),(-1,5),(0,3),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3379 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3401 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3402 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3413 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3463 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3464 fit),
    True.intro⟩

theorem seat104_3293 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,10,10⟩) :
    Win n 16 (tr a (0,10)) (tr a (4,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(1,9)) (t:=(4,3)) (children:=[(-1,4),(-1,5),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3294 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3298 fit),
    link91 (d:=0) (m:=true) (c:=⟨-10,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3277 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3271 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1420 fit),
    True.intro⟩

theorem seat104_3300 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,10⟩) :
    Win n 16 (tr a (0,10)) (tr a (4,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(4,3)) (children:=[(-1,4),(-1,5),(-1,6),(0,4),(0,6),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2740 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3301 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3302 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3305 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3306 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3307 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3315 fit),
    True.intro⟩

theorem seat104_3324 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,10⟩) :
    Win n 16 (tr a (-1,10)) (tr a (3,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(3,3)) (children:=[(-1,4),(-1,5),(0,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3305 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3325 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3315 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3329 fit),
    True.intro⟩

theorem seat104_3358 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,10⟩) :
    Win n 16 (tr a (-1,10)) (tr a (3,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(0,9)) (t:=(3,3)) (children:=[(-1,4),(-1,5),(-1,6),(0,4),(1,4),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3276 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3277 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3278 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3271 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1526 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3263 fit),
    True.intro⟩

theorem seat104_3359 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 16 (tr a (-3,10)) (tr a (1,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(1,3)) (children:=[(-1,4),(-1,6),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1526 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3263 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3289 fit),
    True.intro⟩

theorem seat104_3649 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,10⟩) :
    Win n 16 (tr a (-1,10)) (tr a (-3,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(-3,9)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(0,5),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3650 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3654 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3655 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3656 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3662 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3663 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3666 fit),
    True.intro⟩

theorem seat104_3254 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,10⟩) :
    Win n 16 (tr a (-1,10)) (tr a (-3,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(-3,3)) (children:=[(-1,4),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1960 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3256 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3257 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3258 fit),
    True.intro⟩

theorem seat104_3261 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,10,10⟩) :
    Win n 16 (tr a (-1,10)) (tr a (-3,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(0,9)) (t:=(-3,3)) (children:=[(-1,4),(-1,6),(0,4),(1,4),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1526 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3263 fit),
    link91 (d:=0) (m:=true) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3271 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3276 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3277 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3278 fit),
    True.intro⟩

theorem seat104_3288 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 16 (tr a (-1,10)) (tr a (1,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(1,3)) (children:=[(-1,4),(-1,6),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1526 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3263 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3289 fit),
    True.intro⟩

theorem seat104_3514 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,10⟩) :
    Win n 16 (tr a (-2,10)) (tr a (-1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-3,9)) (t:=(-1,7)) (children:=[(0,3),(0,5),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3515 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3550 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3554 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3607 fit),
    True.intro⟩

theorem seat104_3089 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,10⟩) :
    Win n 16 (tr a (0,10)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(1,9)) (t:=(3,6)) (children:=[(-1,3),(-1,4),(-1,5),(0,5),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3090 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3020 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3033 fit),
    link91 (d:=0) (m:=true) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3091 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3092 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3109 fit),
    True.intro⟩

theorem seat104_3466 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,9⟩) :
    Win n 16 (tr a (-2,9)) (tr a (-5,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(-5,2)) (children:=[(-1,3),(-1,4),(0,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3181 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,10,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3185 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3188 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3189 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3193 fit),
    True.intro⟩

theorem seat104_3479 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,10⟩) :
    Win n 16 (tr a (-2,10)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-3,9)) (t:=(2,7)) (children:=[(-1,3),(-1,5),(0,3),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3480 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3487 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3489 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3490 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3491 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3494 fit),
    True.intro⟩

theorem seat104_3370 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,10⟩) :
    Win n 16 (tr a (-2,10)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-3,9)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3073 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2409 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3086 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3088 fit),
    True.intro⟩

theorem seat104_3497 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,10⟩) :
    Win n 16 (tr a (-1,10)) (tr a (2,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(0,9)) (t:=(2,3)) (children:=[(-1,4),(-1,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3498 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3499 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3500 fit),
    True.intro⟩

theorem seat104_3676 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,10⟩) :
    Win n 16 (tr a (-2,10)) (tr a (2,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-3,9)) (t:=(2,3)) (children:=[(-1,4),(-1,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3307 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3315 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3677 fit),
    True.intro⟩

#print axioms seat104_3676

end OMA.S_oeis_a225551.SolUpper104
