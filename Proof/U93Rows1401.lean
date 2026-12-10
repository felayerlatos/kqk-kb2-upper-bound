import U92Receivers
import U93Rows1100
import U93Rows1101
import U93Rows1102
import U93Rows1200
import U93Rows1201
import U93Rows1202
import U93Rows1300
import U93Rows1301
import U93Rows1302

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_3120 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 14 (tr a (-1,9)) (tr a (4,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3101 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3102 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3103 fit),
    True.intro⟩

theorem seat93_3139 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,13⟩) :
    Win n 14 (tr a (-3,9)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3129 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3135 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3138 fit),
    True.intro⟩

theorem seat93_3153 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 14 (tr a (0,9)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2997 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3044 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3048 fit),
    True.intro⟩

theorem seat93_3154 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 14 (tr a (0,9)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3038 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3039 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3040 fit),
    True.intro⟩

theorem seat93_3181 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,13⟩) :
    Win n 14 (tr a (-2,9)) (tr a (4,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3077 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3078 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3084 fit),
    True.intro⟩

theorem seat93_3202 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 14 (tr a (-4,9)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-4,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3194 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3198 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3201 fit),
    True.intro⟩

theorem seat93_3265 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 14 (tr a (-4,9)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-4,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1709 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1710 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1758 fit),
    True.intro⟩

theorem seat93_3333 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,13⟩) :
    Win n 14 (tr a (-4,9)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-4,9)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3328 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3331 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1884 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3332 fit),
    True.intro⟩

theorem seat93_3334 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 14 (tr a (-4,9)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-4,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1709 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1710 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1758 fit),
    True.intro⟩

theorem seat93_3394 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,13⟩) :
    Win n 14 (tr a (-3,10)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-3,10)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3367 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3377 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3393 fit),
    True.intro⟩

theorem seat93_3416 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,13⟩) :
    Win n 14 (tr a (-3,10)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3395 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3414 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3129 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3415 fit),
    True.intro⟩

theorem seat93_3426 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,13⟩) :
    Win n 14 (tr a (-2,9)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3395 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3414 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3129 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3415 fit),
    True.intro⟩

theorem seat93_3427 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-2,9)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1674 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1675 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1690 fit),
    True.intro⟩

theorem seat93_3444 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 14 (tr a (-6,10)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-5,9)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3430 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3428 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3443 fit),
    True.intro⟩

theorem seat93_3447 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 14 (tr a (-5,9)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-5,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1884 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1888 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1900 fit),
    True.intro⟩

theorem seat93_3448 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 14 (tr a (-5,9)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,8)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1207 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1332 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1333 fit),
    True.intro⟩

theorem seat93_3470 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 14 (tr a (-5,9)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-5,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1919 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1920 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1937 fit),
    True.intro⟩

theorem seat93_3509 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,13⟩) :
    Win n 14 (tr a (-5,9)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-5,9)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3495 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3504 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3507 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3508 fit),
    True.intro⟩

theorem seat93_3510 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 14 (tr a (-5,9)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-5,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1919 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1920 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1937 fit),
    True.intro⟩

theorem seat93_3520 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 14 (tr a (-6,9)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-6,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3507 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3513 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3519 fit),
    True.intro⟩

theorem seat93_3540 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 14 (tr a (-5,10)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-5,10)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3525 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3526 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3539 fit),
    True.intro⟩

theorem seat93_3541 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,13⟩) :
    Win n 14 (tr a (-5,10)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-4,9)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3328 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3331 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1884 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3332 fit),
    True.intro⟩

theorem seat93_3555 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,13⟩) :
    Win n 14 (tr a (-8,10)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-7,9)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3550 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3335 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3554 fit),
    True.intro⟩

theorem seat93_3585 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,5,13⟩) :
    Win n 14 (tr a (-7,10)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-7,10)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3561 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3562 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3584 fit),
    True.intro⟩

theorem seat93_3591 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,6,13⟩) :
    Win n 14 (tr a (-7,10)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-6,9)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3586 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3589 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2067 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3590 fit),
    True.intro⟩

theorem seat93_3601 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,4,13⟩) :
    Win n 14 (tr a (-9,10)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-9,10)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3592 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3593 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3600 fit),
    True.intro⟩

theorem seat93_3603 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,6,13⟩) :
    Win n 14 (tr a (-6,9)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-6,9)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3586 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3589 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2067 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3590 fit),
    True.intro⟩

theorem seat93_3606 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,13⟩) :
    Win n 14 (tr a (-6,9)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-5,8)) (t:=(4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3604 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3605 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2090 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2109 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2640 fit),
    True.intro⟩

theorem seat93_3607 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,12⟩) :
    Win n 14 (tr a (-8,9)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-7,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2109 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2640 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2667 fit),
    True.intro⟩

theorem seat93_3633 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,13⟩) :
    Win n 14 (tr a (-9,9)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-9,9)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3619 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3620 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3621 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3632 fit),
    True.intro⟩

theorem seat93_3702 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 14 (tr a (-5,6)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-5,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_778 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_779 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_977 fit),
    True.intro⟩

theorem seat93_3719 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,10⟩) :
    Win n 14 (tr a (-7,6)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-7,6)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3703 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3704 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3718 fit),
    True.intro⟩

theorem seat93_3733 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,11⟩) :
    Win n 14 (tr a (-5,7)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-5,7)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1446 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3731 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3732 fit),
    True.intro⟩

theorem seat93_3739 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,11⟩) :
    Win n 14 (tr a (-5,7)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-5,7)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1446 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3731 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3732 fit),
    True.intro⟩

theorem seat93_3755 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,11⟩) :
    Win n 14 (tr a (-7,7)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-7,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3740 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3741 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3754 fit),
    True.intro⟩

theorem seat93_3761 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,11⟩) :
    Win n 14 (tr a (-7,7)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-7,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3740 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3741 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3754 fit),
    True.intro⟩

theorem seat93_3770 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,11⟩) :
    Win n 14 (tr a (-9,7)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3762 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3763 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3769 fit),
    True.intro⟩

theorem seat93_3796 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 14 (tr a (-4,6)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_38 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_176 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_180 fit),
    True.intro⟩

theorem seat93_3803 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,9⟩) :
    Win n 14 (tr a (-7,5)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-7,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2409 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2410 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2473 fit),
    True.intro⟩

theorem seat93_3887 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,6⟩) :
    Win n 14 (tr a (-8,4)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-7,3)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3822 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3828 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3886 fit),
    True.intro⟩

theorem seat93_3916 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 14 (tr a (-5,3)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,4)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_626 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_627 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_452 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_612 fit),
    True.intro⟩

theorem seat93_3917 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,7⟩) :
    Win n 14 (tr a (-7,3)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-7,3)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3822 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3828 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3886 fit),
    True.intro⟩

theorem seat93_3920 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,6⟩) :
    Win n 14 (tr a (-7,3)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-7,3)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3822 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3828 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3886 fit),
    True.intro⟩

theorem seat93_3993 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,6⟩) :
    Win n 14 (tr a (-9,3)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3921 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3922 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3992 fit),
    True.intro⟩

theorem seat93_4017 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,5⟩) :
    Win n 14 (tr a (-10,4)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3921 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3922 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3992 fit),
    True.intro⟩

theorem seat93_4036 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,9⟩) :
    Win n 14 (tr a (-2,5)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,5)) (t:=(1,8)) (children:=[(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_539 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_152 fit),
    True.intro⟩

theorem seat93_4051 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,8⟩) :
    Win n 14 (tr a (0,4)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(0,4)) (t:=(2,7)) (children:=[(-1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4050 fit),
    True.intro⟩

theorem seat93_4077 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,9⟩) :
    Win n 14 (tr a (-2,7)) (tr a (7,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(1,9)) (children:=[(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_643 fit),
    True.intro⟩

theorem seat93_4081 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 14 (tr a (-2,7)) (tr a (-9,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(1,9)) (children:=[(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_643 fit),
    True.intro⟩

theorem seat93_4088 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 14 (tr a (-2,7)) (tr a (5,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(1,9)) (children:=[(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_643 fit),
    True.intro⟩

theorem seat93_4091 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 14 (tr a (-4,7)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_38 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_176 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_180 fit),
    True.intro⟩

theorem seat93_4128 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 14 (tr a (-2,7)) (tr a (-5,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,7)) (t:=(1,9)) (children:=[(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_643 fit),
    True.intro⟩

theorem seat93_4131 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 14 (tr a (-3,7)) (tr a (-5,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,7)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_507 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_508 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_699 fit),
    True.intro⟩

theorem seat93_4132 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 14 (tr a (-4,7)) (tr a (-6,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,7)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_911 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_912 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_915 fit),
    True.intro⟩

theorem seat93_4154 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,10⟩) :
    Win n 14 (tr a (-4,6)) (tr a (-5,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,6)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_414 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_114 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_776 fit),
    True.intro⟩

theorem seat93_4267 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 14 (tr a (-5,6)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-5,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_778 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_779 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_977 fit),
    True.intro⟩

theorem seat93_4272 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,10⟩) :
    Win n 14 (tr a (-7,6)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-7,6)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3703 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3704 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3718 fit),
    True.intro⟩

theorem seat93_4281 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,10⟩) :
    Win n 14 (tr a (-9,6)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4273 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4274 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4280 fit),
    True.intro⟩

theorem seat93_4288 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,10⟩) :
    Win n 14 (tr a (-7,6)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-7,6)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3703 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3704 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3718 fit),
    True.intro⟩

theorem seat93_4297 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 14 (tr a (-8,5)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-7,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4293 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4295 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4296 fit),
    True.intro⟩

theorem seat93_4312 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,10⟩) :
    Win n 14 (tr a (-4,5)) (tr a (1,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,5)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_116 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_117 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_123 fit),
    True.intro⟩

theorem seat93_4324 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 14 (tr a (-7,4)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-7,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4293 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4295 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4296 fit),
    True.intro⟩

theorem seat93_4340 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 14 (tr a (-5,4)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-5,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_452 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_456 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_892 fit),
    True.intro⟩

theorem seat93_4346 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 14 (tr a (-7,4)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-7,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4293 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4295 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4296 fit),
    True.intro⟩

theorem seat93_4368 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,8⟩) :
    Win n 14 (tr a (-9,4)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4347 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4348 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4367 fit),
    True.intro⟩

theorem seat93_4372 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 14 (tr a (-7,4)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-7,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4293 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4295 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4296 fit),
    True.intro⟩

theorem seat93_4391 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,6⟩) :
    Win n 14 (tr a (-8,3)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-7,2)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4377 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4384 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4390 fit),
    True.intro⟩

theorem seat93_4411 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,11⟩) :
    Win n 14 (tr a (-4,8)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-3,7)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1330 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1450 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1451 fit),
    True.intro⟩

theorem seat93_4439 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 14 (tr a (-4,3)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,4)) (t:=(4,7)) (children:=[(-1,5),(-1,6),(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4437 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4438 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_626 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_452 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_456 fit),
    True.intro⟩

theorem seat93_4440 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,7⟩) :
    Win n 14 (tr a (-6,3)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-5,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_452 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_456 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_892 fit),
    True.intro⟩

theorem seat93_4443 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,6⟩) :
    Win n 14 (tr a (-7,2)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-7,2)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4377 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4384 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4390 fit),
    True.intro⟩

theorem seat93_4477 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,6⟩) :
    Win n 14 (tr a (-9,2)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4444 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4445 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4476 fit),
    True.intro⟩

theorem seat93_4501 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,5⟩) :
    Win n 14 (tr a (-10,3)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4444 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4445 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4476 fit),
    True.intro⟩

theorem seat93_4511 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 14 (tr a (-4,4)) (tr a (4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-4,4)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_626 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_627 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_452 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_612 fit),
    True.intro⟩

theorem seat93_4517 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,7⟩) :
    Win n 14 (tr a (-7,3)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-7,3)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3822 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3828 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3886 fit),
    True.intro⟩

theorem seat93_4537 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,6⟩) :
    Win n 14 (tr a (-8,2)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-7,1)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4522 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4530 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4536 fit),
    True.intro⟩

theorem seat93_4551 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,6⟩) :
    Win n 14 (tr a (-8,3)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-8,3)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4548 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4549 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3921 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4550 fit),
    True.intro⟩

theorem seat93_4553 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,6⟩) :
    Win n 14 (tr a (-9,3)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3921 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3922 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3992 fit),
    True.intro⟩

theorem seat93_4557 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,6⟩) :
    Win n 14 (tr a (-8,1)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-7,1)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4522 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4530 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4536 fit),
    True.intro⟩

theorem seat93_4590 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 14 (tr a (-6,9)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-5,8)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4587 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4588 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2619 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4589 fit),
    True.intro⟩

theorem seat93_4618 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,13⟩) :
    Win n 14 (tr a (-8,9)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-8,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4605 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4606 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4617 fit),
    True.intro⟩

theorem seat93_4621 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,13⟩) :
    Win n 14 (tr a (-8,9)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-8,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4605 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4606 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4617 fit),
    True.intro⟩

theorem seat93_4643 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,13⟩) :
    Win n 14 (tr a (-9,9)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-9,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2180 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2195 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2209 fit),
    True.intro⟩

theorem seat93_4665 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,3,12⟩) :
    Win n 14 (tr a (-11,9)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-10,8)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4653 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4654 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,2,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4664 fit),
    True.intro⟩

theorem seat93_4704 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,13⟩) :
    Win n 14 (tr a (-1,9)) (tr a (-1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4682 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4700 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4703 fit),
    True.intro⟩

theorem seat93_4741 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,13⟩) :
    Win n 14 (tr a (-3,9)) (tr a (-3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4705 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4729 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4740 fit),
    True.intro⟩

theorem seat93_4742 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-3,9)) (tr a (-3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1641 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1642 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1644 fit),
    True.intro⟩

theorem seat93_4744 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,13⟩) :
    Win n 14 (tr a (-3,9)) (tr a (-1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4705 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4729 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4740 fit),
    True.intro⟩

theorem seat93_4767 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,13⟩) :
    Win n 14 (tr a (-5,9)) (tr a (-3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-5,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4745 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4759 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4766 fit),
    True.intro⟩

theorem seat93_4768 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 14 (tr a (-5,9)) (tr a (-3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-5,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1919 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1920 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1937 fit),
    True.intro⟩

theorem seat93_4793 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,13⟩) :
    Win n 14 (tr a (-1,9)) (tr a (-3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4682 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4700 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4703 fit),
    True.intro⟩

theorem seat93_4794 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-1,9)) (tr a (-3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1609 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1610 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1637 fit),
    True.intro⟩

theorem seat93_4823 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,13⟩) :
    Win n 14 (tr a (-2,9)) (tr a (-3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4798 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4815 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4822 fit),
    True.intro⟩

theorem seat93_4824 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-2,9)) (tr a (-3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1674 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1675 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1690 fit),
    True.intro⟩

theorem seat93_4828 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 14 (tr a (0,9)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(1,9)) (children:=[(-1,5),(-1,6),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1546 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1559 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1554 fit),
    True.intro⟩

theorem seat93_4833 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-2,9)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1674 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1675 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1690 fit),
    True.intro⟩

theorem seat93_4838 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 14 (tr a (-1,9)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(1,9)) (children:=[(-1,5),(-1,6),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1546 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1559 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1554 fit),
    True.intro⟩

theorem seat93_4930 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,11⟩) :
    Win n 14 (tr a (-1,8)) (tr a (1,11)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(1,4)) (children:=[(-1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1556 fit),
    True.intro⟩

theorem seat93_4935 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,11⟩) :
    Win n 14 (tr a (-1,8)) (tr a (3,11)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(1,9)) (children:=[(-1,5),(-1,6),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1546 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1559 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1554 fit),
    True.intro⟩

theorem seat93_4999 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,11⟩) :
    Win n 14 (tr a (-1,8)) (tr a (-2,11)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_492 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2840 fit),
    True.intro⟩

theorem seat93_5062 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,13⟩) :
    Win n 14 (tr a (-2,10)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-2,10)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5050 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5060 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5061 fit),
    True.intro⟩

theorem seat93_5063 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,9,13⟩) :
    Win n 14 (tr a (-2,10)) (tr a (-3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2981 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2997 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3018 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3021 fit),
    True.intro⟩

theorem seat93_5069 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 14 (tr a (-1,10)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5066 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5067 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5068 fit),
    True.intro⟩

theorem seat93_5087 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,13⟩) :
    Win n 14 (tr a (0,10)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(0,10)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5073 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5077 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5086 fit),
    True.intro⟩

theorem seat93_5098 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 14 (tr a (0,10)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,9)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5095 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5096 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3101 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5097 fit),
    True.intro⟩

theorem seat93_5107 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,13⟩) :
    Win n 14 (tr a (-3,10)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5102 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3029 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5106 fit),
    True.intro⟩

theorem seat93_5130 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,10,13⟩) :
    Win n 14 (tr a (-1,10)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5120 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5128 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5129 fit),
    True.intro⟩

theorem seat93_5131 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,10,13⟩) :
    Win n 14 (tr a (-1,10)) (tr a (-3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,9)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5097 fit),
    link91 (d:=0) (m:=true) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3101 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5095 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5096 fit),
    True.intro⟩

theorem seat93_5135 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 14 (tr a (-2,10)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5066 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5067 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5068 fit),
    True.intro⟩

theorem seat93_5137 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 14 (tr a (-1,9)) (tr a (2,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3101 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3102 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3103 fit),
    True.intro⟩

theorem seat93_5138 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-1,9)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1609 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1610 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1637 fit),
    True.intro⟩

theorem seat93_5139 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,13⟩) :
    Win n 14 (tr a (-2,9)) (tr a (1,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4798 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4815 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4822 fit),
    True.intro⟩

theorem seat93_5156 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,13⟩) :
    Win n 14 (tr a (-1,10)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5145 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5146 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5155 fit),
    True.intro⟩

theorem seat93_5157 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 14 (tr a (-1,10)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,9)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5095 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5096 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3101 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5097 fit),
    True.intro⟩

theorem seat93_5163 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 14 (tr a (0,9)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,9)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5095 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5096 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3101 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5097 fit),
    True.intro⟩

theorem seat93_5166 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,13⟩) :
    Win n 14 (tr a (0,9)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(0,8)) (t:=(4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5164 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5165 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1585 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1225 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1226 fit),
    True.intro⟩

theorem seat93_5171 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,13⟩) :
    Win n 14 (tr a (-4,10)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5169 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5167 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5170 fit),
    True.intro⟩

theorem seat93_5175 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,13⟩) :
    Win n 14 (tr a (-2,9)) (tr a (2,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-2,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3077 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3078 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3084 fit),
    True.intro⟩

theorem seat93_5176 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,13⟩) :
    Win n 14 (tr a (-3,9)) (tr a (1,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4705 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4729 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4740 fit),
    True.intro⟩

theorem seat93_5314 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,15⟩) :
    Win n 14 (tr a (-2,10)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-2,10)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5288 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5311 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5312 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5313 fit),
    True.intro⟩

theorem seat93_5336 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 14 (tr a (-2,10)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5315 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5335 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3395 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3129 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3135 fit),
    True.intro⟩

theorem seat93_5337 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,13⟩) :
    Win n 14 (tr a (-4,10)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-3,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3129 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3135 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3138 fit),
    True.intro⟩

theorem seat93_5339 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 14 (tr a (-1,9)) (tr a (5,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5315 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5335 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3395 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3129 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3135 fit),
    True.intro⟩

theorem seat93_5340 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 14 (tr a (-1,9)) (tr a (5,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-1,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1609 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1610 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1637 fit),
    True.intro⟩

theorem seat93_5342 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 14 (tr a (-5,10)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(-4,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1709 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1710 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1758 fit),
    True.intro⟩

theorem seat93_5386 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,15⟩) :
    Win n 14 (tr a (-1,11)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-1,11)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5372 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5378 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5385 fit),
    True.intro⟩

theorem seat93_5396 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,13⟩) :
    Win n 14 (tr a (-1,11)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(0,10)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5393 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5394 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5145 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5395 fit),
    True.intro⟩

theorem seat93_5410 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,15⟩) :
    Win n 14 (tr a (-3,11)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-3,11)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5397 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5398 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5409 fit),
    True.intro⟩

theorem seat93_5412 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,13⟩) :
    Win n 14 (tr a (0,10)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(0,10)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5393 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5394 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5145 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5395 fit),
    True.intro⟩

theorem seat93_5422 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,13⟩) :
    Win n 14 (tr a (0,10)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,9)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5419 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5420 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5421 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3077 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3078 fit),
    True.intro⟩

#print axioms seat93_5422

end OMA.S_oeis_a225551.SolUpper93
