import U92Receivers
import U93Rows1500
import U93Rows1502
import U93Rows1600
import U93Rows1601
import U93Rows1602
import U93Rows1700
import U93Rows1701
import U93Rows1800
import U93Rows1801

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_6060 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,7,13⟩) :
    Win n 19 (tr a (-5,11)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-4,10)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3259 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3260 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3261 fit),
    True.intro⟩

theorem seat93_6087 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,11⟩) :
    Win n 19 (tr a (-4,7)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-4,7)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_379 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3728 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3774 fit),
    True.intro⟩

theorem seat93_6095 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,11⟩) :
    Win n 19 (tr a (-4,7)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-4,7)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_379 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3728 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3774 fit),
    True.intro⟩

theorem seat93_6152 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,11⟩) :
    Win n 19 (tr a (-6,7)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-6,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6096 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6097 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6151 fit),
    True.intro⟩

theorem seat93_6155 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,11⟩) :
    Win n 19 (tr a (-6,7)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-6,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6096 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6097 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6151 fit),
    True.intro⟩

theorem seat93_6254 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,7,11⟩) :
    Win n 19 (tr a (-8,7)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=18) (u:=(-8,7)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6156 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6157 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6253 fit),
    True.intro⟩

theorem seat93_6282 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,12⟩) :
    Win n 19 (tr a (-2,8)) (tr a (5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,8)) (t:=(4,10)) (children:=[(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3695 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2614 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2615 fit),
    True.intro⟩

theorem seat93_6285 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 19 (tr a (-3,8)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-3,8)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3695 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6283 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2614 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6284 fit),
    True.intro⟩

theorem seat93_6294 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,10⟩) :
    Win n 19 (tr a (-6,5)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-6,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_449 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3800 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3892 fit),
    True.intro⟩

theorem seat93_6303 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,9⟩) :
    Win n 19 (tr a (-8,5)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=18) (u:=(-8,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3894 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3895 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4020 fit),
    True.intro⟩

theorem seat93_6487 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,9⟩) :
    Win n 19 (tr a (-10,5)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=18) (u:=(-10,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6304 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6305 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6486 fit),
    True.intro⟩

theorem seat93_6491 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,9⟩) :
    Win n 19 (tr a (-8,5)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=18) (u:=(-8,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3894 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3895 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4020 fit),
    True.intro⟩

theorem seat93_6496 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,9⟩) :
    Win n 19 (tr a (-10,5)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=18) (u:=(-10,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6304 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6305 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6486 fit),
    True.intro⟩

theorem seat93_6603 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,5,9⟩) :
    Win n 19 (tr a (-12,5)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=18) (u:=(-12,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6497 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6498 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6602 fit),
    True.intro⟩

theorem seat93_6621 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 19 (tr a (-4,4)) (tr a (4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-3,5)) (t:=(4,9)) (children:=[(-1,7),(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6612 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6620 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4335 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2310 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2315 fit),
    True.intro⟩

theorem seat93_6622 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,9⟩) :
    Win n 19 (tr a (-6,4)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-5,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2310 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2315 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2594 fit),
    True.intro⟩

theorem seat93_6624 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 19 (tr a (-3,5)) (tr a (5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-3,5)) (t:=(4,9)) (children:=[(-1,7),(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6612 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6620 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4335 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2310 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2315 fit),
    True.intro⟩

theorem seat93_6625 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,10,11⟩) :
    Win n 19 (tr a (-1,6)) (tr a (6,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-1,6)) (t:=(0,10)) (children:=[(-1,8),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_764 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_367 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_983 fit),
    True.intro⟩

theorem seat93_6629 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,10⟩) :
    Win n 19 (tr a (-1,7)) (tr a (-7,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,8)) (t:=(-7,10)) (children:=[(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6626 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6627 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6628 fit),
    True.intro⟩

theorem seat93_6663 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,10⟩) :
    Win n 19 (tr a (-1,4)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(0,5)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4127 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4137 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_652 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4035 fit),
    True.intro⟩

theorem seat93_6676 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 19 (tr a (-2,7)) (tr a (-4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,7)) (t:=(2,10)) (children:=[(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_665 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_666 fit),
    True.intro⟩

theorem seat93_6682 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,11⟩) :
    Win n 19 (tr a (-4,7)) (tr a (-6,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-4,7)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_379 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3728 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3774 fit),
    True.intro⟩

theorem seat93_6751 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,12⟩) :
    Win n 19 (tr a (-2,8)) (tr a (-4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,8)) (t:=(-3,10)) (children:=[(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1349 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1432 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1433 fit),
    True.intro⟩

theorem seat93_6754 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,12⟩) :
    Win n 19 (tr a (-4,8)) (tr a (-5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-4,8)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2614 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2615 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2714 fit),
    True.intro⟩

theorem seat93_6759 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,11⟩) :
    Win n 19 (tr a (-2,9)) (tr a (-4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=18) (u:=(-2,9)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1659 fit),
    True.intro⟩

theorem seat93_6776 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,12⟩) :
    Win n 19 (tr a (-4,8)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-4,8)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2614 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2615 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2714 fit),
    True.intro⟩

theorem seat93_6800 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,8,12⟩) :
    Win n 19 (tr a (-6,8)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-6,8)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6777 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6799 fit),
    True.intro⟩

theorem seat93_6813 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,10⟩) :
    Win n 19 (tr a (-6,6)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-6,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4265 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4285 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4302 fit),
    True.intro⟩

theorem seat93_6814 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,11⟩) :
    Win n 19 (tr a (-5,7)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-4,7)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_379 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3728 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3774 fit),
    True.intro⟩

theorem seat93_6817 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,10⟩) :
    Win n 19 (tr a (-6,6)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-6,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4265 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4285 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4302 fit),
    True.intro⟩

theorem seat93_6836 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,10⟩) :
    Win n 19 (tr a (-8,6)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=18) (u:=(-8,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6818 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6819 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6835 fit),
    True.intro⟩

theorem seat93_6842 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,10⟩) :
    Win n 19 (tr a (-8,6)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=18) (u:=(-8,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6818 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6819 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6835 fit),
    True.intro⟩

theorem seat93_6919 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,10⟩) :
    Win n 19 (tr a (-10,6)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=18) (u:=(-10,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6843 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6844 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6918 fit),
    True.intro⟩

theorem seat93_6943 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,10⟩) :
    Win n 19 (tr a (-5,5)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-5,5)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4425 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4427 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_449 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4428 fit),
    True.intro⟩

theorem seat93_6949 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,9⟩) :
    Win n 19 (tr a (-8,4)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=18) (u:=(-8,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4430 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4431 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4504 fit),
    True.intro⟩

theorem seat93_6996 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,9⟩) :
    Win n 19 (tr a (-9,3)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=18) (u:=(-9,3)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6958 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6959 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6960 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6995 fit),
    True.intro⟩

theorem seat93_7053 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,8⟩) :
    Win n 19 (tr a (-10,4)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=18) (u:=(-10,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7034 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7035 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7052 fit),
    True.intro⟩

theorem seat93_7121 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,5,8⟩) :
    Win n 19 (tr a (-12,4)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=18) (u:=(-12,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7054 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7055 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7120 fit),
    True.intro⟩

theorem seat93_7125 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,8⟩) :
    Win n 19 (tr a (-10,4)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=18) (u:=(-10,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7034 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7035 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7052 fit),
    True.intro⟩

theorem seat93_7130 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,5,8⟩) :
    Win n 19 (tr a (-12,4)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=18) (u:=(-12,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7054 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7055 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7120 fit),
    True.intro⟩

theorem seat93_7175 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,4,6⟩) :
    Win n 19 (tr a (-14,4)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=18) (u:=(-13,3)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_7131 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_7173 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_7174 fit),
    True.intro⟩

theorem seat93_7192 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,10⟩) :
    Win n 19 (tr a (0,5)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(0,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7189 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7190 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7191 fit),
    True.intro⟩

theorem seat93_7197 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,10⟩) :
    Win n 19 (tr a (-2,5)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-2,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7194 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7195 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7196 fit),
    True.intro⟩

theorem seat93_7231 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,10⟩) :
    Win n 19 (tr a (-2,5)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-2,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7194 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7195 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7196 fit),
    True.intro⟩

theorem seat93_7233 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 19 (tr a (-2,6)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,7)) (t:=(2,10)) (children:=[(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_665 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_666 fit),
    True.intro⟩

theorem seat93_7236 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,10⟩) :
    Win n 19 (tr a (-4,5)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-4,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_446 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7235 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_161 fit),
    True.intro⟩

theorem seat93_7247 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,11⟩) :
    Win n 19 (tr a (-3,7)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-3,7)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_676 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_677 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_535 fit),
    True.intro⟩

theorem seat93_7266 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,12⟩) :
    Win n 19 (tr a (-1,7)) (tr a (-2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,8)) (t:=(-2,10)) (children:=[(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7264 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7265 fit),
    True.intro⟩

theorem seat93_7271 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 19 (tr a (-3,7)) (tr a (-4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-3,7)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_676 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_677 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_535 fit),
    True.intro⟩

theorem seat93_7276 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,11⟩) :
    Win n 19 (tr a (-4,7)) (tr a (-5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-4,7)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_379 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3728 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3774 fit),
    True.intro⟩

theorem seat93_7284 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,12⟩) :
    Win n 19 (tr a (-2,8)) (tr a (-3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-2,8)) (t:=(-2,10)) (children:=[(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7264 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7265 fit),
    True.intro⟩

theorem seat93_7296 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 19 (tr a (-4,9)) (tr a (-3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-4,9)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1764 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1765 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2214 fit),
    True.intro⟩

theorem seat93_7302 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,12⟩) :
    Win n 19 (tr a (-4,8)) (tr a (-4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=18) (u:=(-4,8)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2614 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2615 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2714 fit),
    True.intro⟩

theorem seat93_7307 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,11⟩) :
    Win n 19 (tr a (-2,9)) (tr a (-3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=18) (u:=(-2,9)) (t:=(2,11)) (children:=[(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1659 fit),
    True.intro⟩

theorem seat93_7367 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,10⟩) :
    Win n 19 (tr a (0,4)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(0,5)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4127 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4137 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_652 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4035 fit),
    True.intro⟩

theorem seat93_7380 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,10,11⟩) :
    Win n 19 (tr a (-1,5)) (tr a (-4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-1,5)) (t:=(-3,9)) (children:=[(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7371 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7189 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7378 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7379 fit),
    True.intro⟩

theorem seat93_7388 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,10⟩) :
    Win n 19 (tr a (-2,4)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-1,5)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7385 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7386 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7194 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7387 fit),
    True.intro⟩

theorem seat93_7397 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,10⟩) :
    Win n 19 (tr a (-1,5)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-1,5)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7385 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7386 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7194 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7387 fit),
    True.intro⟩

theorem seat93_7402 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,9⟩) :
    Win n 19 (tr a (-4,4)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-3,5)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_147 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7401 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_446 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_649 fit),
    True.intro⟩

theorem seat93_7435 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,10⟩) :
    Win n 19 (tr a (-3,5)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-3,5)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_147 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7401 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_446 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_649 fit),
    True.intro⟩

theorem seat93_7436 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,10,11⟩) :
    Win n 19 (tr a (-1,6)) (tr a (5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-1,6)) (t:=(0,10)) (children:=[(-1,8),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_764 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_367 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_983 fit),
    True.intro⟩

theorem seat93_7440 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,10⟩) :
    Win n 19 (tr a (-4,5)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-4,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_446 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7235 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_161 fit),
    True.intro⟩

#print axioms seat93_7440

end OMA.S_oeis_a225551.SolUpper93
