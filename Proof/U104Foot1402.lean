import U104Foot1200
import U104Foot1202
import U104Foot1203
import U104Foot1204
import U104Foot1300
import U104Foot1301
import U104Foot1302
import U104Foot1303
import U93Rows1200
import U94Finish
import U95Root
import U96Foot1201
import U96Foot1300
import U96Zone

namespace OMA.S_oeis_a225551.SolUpper104
open SolUpper96 KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat104_3516 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,8⟩) :
    Win n 14 (tr a (-4,8)) (tr a (-1,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-4,8)) (t:=(5,1)) (children:=[(-1,2),(-1,3),(0,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3517 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3518 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3519 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3520 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3526 fit),
    True.intro⟩

theorem seat104_3536 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,8⟩) :
    Win n 14 (tr a (-5,8)) (tr a (-2,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-5,8)) (t:=(-2,1)) (children:=[(-1,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3537 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3538 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3543 fit),
    True.intro⟩

theorem seat104_3551 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (-1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1444 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1543 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1558 fit),
    True.intro⟩

theorem seat104_3552 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,9⟩) :
    Win n 14 (tr a (-4,9)) (tr a (-3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-4,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3433 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3461 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3462 fit),
    True.intro⟩

theorem seat104_3553 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,9⟩) :
    Win n 14 (tr a (-4,9)) (tr a (-3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-4,8)) (t:=(-3,6)) (children:=[(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1647 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1658 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1662 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_1707 fit),
    True.intro⟩

theorem seat104_3555 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,8⟩) :
    Win n 14 (tr a (-2,8)) (tr a (-1,7)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(5,1)) (children:=[(-1,2),(-1,3),(0,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3556 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3557 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3558 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3559 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3560 fit),
    True.intro⟩

theorem seat104_3607 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,9⟩) :
    Win n 14 (tr a (-4,9)) (tr a (-2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-4,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3433 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3461 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3462 fit),
    True.intro⟩

theorem seat104_3511 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (-4,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1444 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1543 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1558 fit),
    True.intro⟩

theorem seat104_3510 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (-5,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1444 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1543 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1558 fit),
    True.intro⟩

theorem seat104_3496 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (2,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1444 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1543 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1558 fit),
    True.intro⟩

theorem seat104_3480 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (3,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-3,8)) (t:=(3,7)) (children:=[(-1,2),(-1,4),(0,2),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3481 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3482 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3483 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3484 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3485 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3486 fit),
    True.intro⟩

theorem seat104_3487 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3219 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3488 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3375 fit),
    True.intro⟩

theorem seat104_3494 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,9⟩) :
    Win n 14 (tr a (-4,9)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-4,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3044 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3045 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3046 fit),
    True.intro⟩

theorem seat104_3172 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 14 (tr a (0,9)) (tr a (4,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2841 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2842 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3173 fit),
    True.intro⟩

theorem seat104_3245 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (3,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(3,3)) (children:=[(-1,4),(-1,5),(0,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3246 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3247 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3250 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3251 fit),
    True.intro⟩

theorem seat104_3252 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (2,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2410 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2411 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2412 fit),
    True.intro⟩

theorem seat104_3204 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (1,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,8)) (t:=(1,9)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3205 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3206 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3207 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3208 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3209 fit),
    True.intro⟩

theorem seat104_2409 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2410 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2411 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2412 fit),
    True.intro⟩

theorem seat104_3218 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 14 (tr a (0,9)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,8)) (t:=(4,6)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2548 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2549 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2550 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2543 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2544 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1558 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1560 fit),
    True.intro⟩

theorem seat104_3498 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,9,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (-3,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,8)) (t:=(-3,3)) (children:=[(-1,4),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3275 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1418 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3272 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3273 fit),
    True.intro⟩

theorem seat104_3617 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (-1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(-1,7)) (children:=[(0,3),(0,5),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2286 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1545 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2219 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2220 fit),
    True.intro⟩

theorem seat104_3618 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 14 (tr a (-2,9)) (tr a (-2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1444 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1543 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1558 fit),
    True.intro⟩

theorem seat104_3642 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,10⟩) :
    Win n 14 (tr a (-2,9)) (tr a (1,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2569 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2576 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3171 fit),
    True.intro⟩

theorem seat104_3680 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 14 (tr a (0,9)) (tr a (2,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2841 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2842 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3173 fit),
    True.intro⟩

theorem seat104_3681 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (1,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1562 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1582 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1612 fit),
    True.intro⟩

theorem seat104_3203 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (2,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1562 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1582 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1612 fit),
    True.intro⟩

#print axioms seat104_3203

end OMA.S_oeis_a225551.SolUpper104
