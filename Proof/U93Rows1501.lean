import U92Receivers
import U93Rows0900
import U93Rows0902
import U93Rows1100
import U93Rows1102
import U93Rows1200
import U93Rows1201
import U93Rows1202
import U93Rows1300
import U93Rows1301
import U93Rows1302
import U93Rows1400
import U93Rows1401
import U93Rows1402

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_3602 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,5,13⟩) :
    Win n 15 (tr a (-8,10)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-8,10)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3585 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3591 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3601 fit),
    True.intro⟩

theorem seat93_3608 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,13⟩) :
    Win n 15 (tr a (-8,10)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-7,9)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3603 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3606 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2089 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3607 fit),
    True.intro⟩

theorem seat93_3634 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,4,13⟩) :
    Win n 15 (tr a (-10,10)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-9,9)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3609 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3607 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3633 fit),
    True.intro⟩

theorem seat93_3700 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 15 (tr a (-4,6)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-4,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_137 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_138 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_978 fit),
    True.intro⟩

theorem seat93_3720 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,10⟩) :
    Win n 15 (tr a (-6,6)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-6,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3701 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3702 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3719 fit),
    True.intro⟩

theorem seat93_3729 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 15 (tr a (-4,7)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-4,7)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_89 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_90 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_346 fit),
    True.intro⟩

theorem seat93_3735 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 15 (tr a (-4,7)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-4,7)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_89 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_90 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_346 fit),
    True.intro⟩

theorem seat93_3756 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,11⟩) :
    Win n 15 (tr a (-6,7)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-6,7)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3738 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3739 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3755 fit),
    True.intro⟩

theorem seat93_3759 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,11⟩) :
    Win n 15 (tr a (-6,7)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-6,7)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3738 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3739 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3755 fit),
    True.intro⟩

theorem seat93_3771 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,11⟩) :
    Win n 15 (tr a (-8,7)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-8,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3760 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3761 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3770 fit),
    True.intro⟩

theorem seat93_3797 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 15 (tr a (-3,6)) (tr a (4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-3,6)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_375 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3795 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_137 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3796 fit),
    True.intro⟩

theorem seat93_3798 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 15 (tr a (-4,6)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-4,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_137 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_138 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_978 fit),
    True.intro⟩

theorem seat93_3801 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,9⟩) :
    Win n 15 (tr a (-6,5)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-6,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2407 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2408 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2474 fit),
    True.intro⟩

theorem seat93_3806 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,9⟩) :
    Win n 15 (tr a (-8,5)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-8,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2476 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2477 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2591 fit),
    True.intro⟩

theorem seat93_3889 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,8⟩) :
    Win n 15 (tr a (-10,5)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-9,4)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3821 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3887 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3888 fit),
    True.intro⟩

theorem seat93_3896 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,9⟩) :
    Win n 15 (tr a (-8,5)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-8,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2476 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2477 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2591 fit),
    True.intro⟩

theorem seat93_3918 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,7⟩) :
    Win n 15 (tr a (-6,3)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-6,3)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3915 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3916 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3917 fit),
    True.intro⟩

theorem seat93_3994 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,7⟩) :
    Win n 15 (tr a (-8,3)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-8,3)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3919 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3920 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3993 fit),
    True.intro⟩

theorem seat93_4018 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,8⟩) :
    Win n 15 (tr a (-9,4)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-9,4)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4004 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4005 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4016 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4017 fit),
    True.intro⟩

theorem seat93_4027 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,9⟩) :
    Win n 15 (tr a (0,4)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(0,4)) (t:=(0,8)) (children:=[(-1,6),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4 fit),
    True.intro⟩

theorem seat93_4029 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 15 (tr a (-2,4)) (tr a (-3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-2,4)) (t:=(0,8)) (children:=[(-1,6),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_540 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_406 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_410 fit),
    True.intro⟩

theorem seat93_4033 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 15 (tr a (-2,4)) (tr a (-1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-2,4)) (t:=(0,8)) (children:=[(-1,6),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_540 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_406 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_410 fit),
    True.intro⟩

theorem seat93_4039 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 15 (tr a (-2,4)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-2,4)) (t:=(3,7)) (children:=[(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_30 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_15 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_31 fit),
    True.intro⟩

theorem seat93_4062 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,8⟩) :
    Win n 15 (tr a (-1,4)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-1,4)) (t:=(0,8)) (children:=[(-1,6),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4051 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4061 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_21 fit),
    True.intro⟩

theorem seat93_4067 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 15 (tr a (-5,4)) (tr a (-1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-5,4)) (t:=(1,8)) (children:=[(-1,4),(-1,5),(0,4),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4065 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_452 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4066 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_588 fit),
    True.intro⟩

theorem seat93_4092 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,9⟩) :
    Win n 15 (tr a (-3,7)) (tr a (4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-3,7)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4089 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4090 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_89 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4091 fit),
    True.intro⟩

theorem seat93_4133 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 15 (tr a (-4,7)) (tr a (-6,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-4,7)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_89 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_90 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_346 fit),
    True.intro⟩

theorem seat93_4141 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 15 (tr a (-2,8)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(1,9)) (children:=[(-1,6),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_467 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_487 fit),
    True.intro⟩

theorem seat93_4152 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,10⟩) :
    Win n 15 (tr a (-2,6)) (tr a (-4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,6)) (t:=(-3,8)) (children:=[(0,6),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_300 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_365 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_366 fit),
    True.intro⟩

theorem seat93_4155 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 15 (tr a (-4,6)) (tr a (-5,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-4,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_137 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_138 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_978 fit),
    True.intro⟩

theorem seat93_4160 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 15 (tr a (-2,7)) (tr a (-4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=14) (u:=(-2,7)) (t:=(2,9)) (children:=[(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_644 fit),
    True.intro⟩

theorem seat93_4190 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 15 (tr a (-2,8)) (tr a (4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(2,9)) (children:=[(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_663 fit),
    True.intro⟩

theorem seat93_4270 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,10⟩) :
    Win n 15 (tr a (-6,6)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-6,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3701 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3702 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3719 fit),
    True.intro⟩

theorem seat93_4282 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,10⟩) :
    Win n 15 (tr a (-8,6)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-8,6)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4271 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4272 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4281 fit),
    True.intro⟩

theorem seat93_4286 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,10⟩) :
    Win n 15 (tr a (-6,6)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-6,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3701 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3702 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3719 fit),
    True.intro⟩

theorem seat93_4291 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,10⟩) :
    Win n 15 (tr a (-8,6)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-8,6)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4271 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4272 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4281 fit),
    True.intro⟩

theorem seat93_4299 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 15 (tr a (-10,6)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-9,5)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4292 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4297 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4298 fit),
    True.intro⟩

theorem seat93_4308 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,10⟩) :
    Win n 15 (tr a (-4,5)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-4,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_358 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_159 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_124 fit),
    True.intro⟩

theorem seat93_4311 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,10⟩) :
    Win n 15 (tr a (-3,5)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-3,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_189 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_68 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_193 fit),
    True.intro⟩

theorem seat93_4325 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 15 (tr a (-6,4)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-6,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_455 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_457 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4324 fit),
    True.intro⟩

theorem seat93_4339 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 15 (tr a (-6,4)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-6,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_455 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_457 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4324 fit),
    True.intro⟩

theorem seat93_4342 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 15 (tr a (-5,5)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-4,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_358 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_159 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_124 fit),
    True.intro⟩

theorem seat93_4344 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 15 (tr a (-6,4)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-6,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_455 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_457 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4324 fit),
    True.intro⟩

theorem seat93_4369 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 15 (tr a (-8,4)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-8,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4345 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4346 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4368 fit),
    True.intro⟩

theorem seat93_4375 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 15 (tr a (-8,4)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-8,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4345 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4346 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4368 fit),
    True.intro⟩

theorem seat93_4393 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,6⟩) :
    Win n 15 (tr a (-10,4)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-9,3)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4376 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4391 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4392 fit),
    True.intro⟩

theorem seat93_4408 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 15 (tr a (-2,8)) (tr a (5,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(1,9)) (children:=[(-1,6),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_467 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_487 fit),
    True.intro⟩

theorem seat93_4409 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 15 (tr a (-2,8)) (tr a (5,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(2,9)) (children:=[(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_663 fit),
    True.intro⟩

theorem seat93_4410 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 15 (tr a (-2,8)) (tr a (4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(2,8)) (children:=[(-1,6),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_494 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2835 fit),
    True.intro⟩

theorem seat93_4415 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 15 (tr a (-2,7)) (tr a (4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=14) (u:=(-2,7)) (t:=(2,9)) (children:=[(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_644 fit),
    True.intro⟩

theorem seat93_4432 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 15 (tr a (-8,4)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-8,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4345 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4346 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4368 fit),
    True.intro⟩

theorem seat93_4441 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,7⟩) :
    Win n 15 (tr a (-6,2)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-5,3)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4436 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4439 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3915 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4440 fit),
    True.intro⟩

theorem seat93_4478 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,7⟩) :
    Win n 15 (tr a (-8,2)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-8,2)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4442 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4443 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4477 fit),
    True.intro⟩

theorem seat93_4502 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,7⟩) :
    Win n 15 (tr a (-9,3)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-9,3)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4488 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4489 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4500 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4501 fit),
    True.intro⟩

theorem seat93_4509 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,8⟩) :
    Win n 15 (tr a (-8,3)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-8,3)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3919 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3920 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3993 fit),
    True.intro⟩

theorem seat93_4510 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 15 (tr a (-6,3)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-6,3)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3915 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3916 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3917 fit),
    True.intro⟩

theorem seat93_4513 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 15 (tr a (-2,5)) (tr a (5,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,5)) (t:=(2,8)) (children:=[(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_39 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_356 fit),
    True.intro⟩

theorem seat93_4520 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,6⟩) :
    Win n 15 (tr a (-8,3)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-8,3)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3919 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3920 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3993 fit),
    True.intro⟩

theorem seat93_4539 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,6⟩) :
    Win n 15 (tr a (-10,3)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-9,2)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4521 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4537 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4538 fit),
    True.intro⟩

theorem seat93_4552 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,6⟩) :
    Win n 15 (tr a (-8,3)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-8,3)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3919 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3920 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3993 fit),
    True.intro⟩

theorem seat93_4555 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,6⟩) :
    Win n 15 (tr a (-8,2)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-8,2)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4442 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4443 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4477 fit),
    True.intro⟩

theorem seat93_4559 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,6⟩) :
    Win n 15 (tr a (-10,2)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-9,1)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4556 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4557 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4558 fit),
    True.intro⟩

theorem seat93_4582 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 15 (tr a (-6,9)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-6,9)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1982 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1983 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2047 fit),
    True.intro⟩

theorem seat93_4585 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 15 (tr a (-6,9)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-6,9)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1982 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1983 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2047 fit),
    True.intro⟩

theorem seat93_4619 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,5,13⟩) :
    Win n 15 (tr a (-7,9)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-7,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3520 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4590 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4618 fit),
    True.intro⟩

theorem seat93_4622 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,5,13⟩) :
    Win n 15 (tr a (-8,9)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-8,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2089 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2147 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2210 fit),
    True.intro⟩

theorem seat93_4666 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,4,13⟩) :
    Win n 15 (tr a (-10,9)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-10,9)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4642 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4643 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4665 fit),
    True.intro⟩

theorem seat93_4681 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 15 (tr a (-2,9)) (tr a (2,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1638 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1640 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1645 fit),
    True.intro⟩

theorem seat93_4743 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,10,13⟩) :
    Win n 15 (tr a (-2,9)) (tr a (-1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(-2,6)) (children:=[(-1,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4704 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4741 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4742 fit),
    True.intro⟩

theorem seat93_4769 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,13⟩) :
    Win n 15 (tr a (-4,9)) (tr a (-3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-4,9)) (t:=(-2,6)) (children:=[(-1,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4744 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4767 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4768 fit),
    True.intro⟩

theorem seat93_4770 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,13⟩) :
    Win n 15 (tr a (-4,9)) (tr a (-3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-4,9)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2278 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2283 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2284 fit),
    True.intro⟩

theorem seat93_4795 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,10,13⟩) :
    Win n 15 (tr a (0,9)) (tr a (1,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(0,9)) (t:=(-2,6)) (children:=[(-1,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4792 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4793 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4794 fit),
    True.intro⟩

theorem seat93_4796 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,9⟩) :
    Win n 15 (tr a (0,9)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(0,9)) (t:=(0,8)) (children:=[(-1,6),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2827 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2827 fit),
    True.intro⟩

theorem seat93_4825 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,10,13⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-2,9)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(-2,6)) (children:=[(-1,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4797 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4823 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4824 fit),
    True.intro⟩

theorem seat93_4826 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(0,8)) (t:=(-2,9)) (children:=[(-1,5),(-1,6),(0,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1554 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1557 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1546 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1541 fit),
    True.intro⟩

theorem seat93_4832 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,13⟩) :
    Win n 15 (tr a (0,9)) (tr a (4,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(0,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4793 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4794 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4792 fit),
    True.intro⟩

theorem seat93_4837 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,9⟩) :
    Win n 15 (tr a (0,9)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(0,8)) (t:=(2,9)) (children:=[(-1,5),(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1541 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1546 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1554 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1557 fit),
    True.intro⟩

theorem seat93_4840 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 15 (tr a (-3,9)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(1,9)) (children:=[(-1,6),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_467 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_487 fit),
    True.intro⟩

theorem seat93_4931 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,11⟩) :
    Win n 15 (tr a (-1,9)) (tr a (2,11)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(0,8)) (t:=(2,11)) (children:=[(-1,5),(-1,6),(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4915 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4916 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4925 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4929 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4930 fit),
    True.intro⟩

theorem seat93_4932 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,11⟩) :
    Win n 15 (tr a (-1,9)) (tr a (2,11)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(2,7)) (children:=[(-1,6),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_854 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3105 fit),
    True.intro⟩

theorem seat93_4933 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,13⟩) :
    Win n 15 (tr a (0,9)) (tr a (3,11)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(0,9)) (t:=(0,8)) (children:=[(-1,5),(-1,6),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2825 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2827 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2825 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2827 fit),
    True.intro⟩

theorem seat93_4993 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,11⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-4,11)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(0,8)) (t:=(-4,11)) (children:=[(-1,5),(-1,6),(0,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4934 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4935 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4936 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4992 fit),
    True.intro⟩

theorem seat93_4996 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,11⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-2,11)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(0,8)) (t:=(-2,11)) (children:=[(-1,5),(-1,6),(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4929 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4930 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4925 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4915 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4916 fit),
    True.intro⟩

theorem seat93_4997 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,11⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-2,11)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(2,7)) (children:=[(-1,6),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_854 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3105 fit),
    True.intro⟩

theorem seat93_5001 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,11⟩) :
    Win n 15 (tr a (0,9)) (tr a (1,11)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(0,8)) (t:=(1,11)) (children:=[(-1,5),(-1,6),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4998 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4999 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5000 fit),
    True.intro⟩

theorem seat93_5064 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,10,13⟩) :
    Win n 15 (tr a (-1,10)) (tr a (-3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-1,10)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5029 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5062 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5063 fit),
    True.intro⟩

theorem seat93_5065 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,10,13⟩) :
    Win n 15 (tr a (-1,10)) (tr a (-3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(0,9)) (t:=(-3,6)) (children:=[(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3029 fit),
    link91 (d:=0) (m:=true) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1609 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3022 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3023 fit),
    True.intro⟩

theorem seat93_5100 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,13⟩) :
    Win n 15 (tr a (-1,10)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-1,10)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5087 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5098 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5099 fit),
    True.intro⟩

theorem seat93_5101 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,13⟩) :
    Win n 15 (tr a (-1,10)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(0,9)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3022 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3023 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1609 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3029 fit),
    True.intro⟩

theorem seat93_5133 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,13⟩) :
    Win n 15 (tr a (0,10)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(0,10)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5130 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5131 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5132 fit),
    True.intro⟩

theorem seat93_5134 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,13⟩) :
    Win n 15 (tr a (0,10)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(0,9)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3022 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3023 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1609 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3029 fit),
    True.intro⟩

theorem seat93_5140 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 15 (tr a (-2,10)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(1,8)) (children:=[(-1,4),(-1,5),(0,4),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5137 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5138 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5139 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2841 fit),
    True.intro⟩

theorem seat93_5162 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 15 (tr a (-2,10)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-2,10)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5156 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5157 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5161 fit),
    True.intro⟩

theorem seat93_5168 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,13⟩) :
    Win n 15 (tr a (-2,10)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5163 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5166 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1674 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5167 fit),
    True.intro⟩

theorem seat93_5177 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,13⟩) :
    Win n 15 (tr a (-4,10)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-3,9)) (t:=(1,8)) (children:=[(-1,4),(-1,5),(0,4),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5175 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4833 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5176 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3113 fit),
    True.intro⟩

theorem seat93_5192 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 15 (tr a (-1,10)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(1,8)) (children:=[(-1,4),(-1,5),(0,4),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5137 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5138 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5139 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2841 fit),
    True.intro⟩

theorem seat93_5198 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 15 (tr a (-3,10)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(1,8)) (children:=[(-1,4),(-1,5),(0,4),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5137 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5138 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5139 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2841 fit),
    True.intro⟩

theorem seat93_5338 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,15⟩) :
    Win n 15 (tr a (-3,10)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-3,10)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5314 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5336 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3394 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5337 fit),
    True.intro⟩

theorem seat93_5341 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,13⟩) :
    Win n 15 (tr a (-3,10)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5339 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5340 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3426 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1709 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1710 fit),
    True.intro⟩

theorem seat93_5345 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,13⟩) :
    Win n 15 (tr a (-6,10)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-5,9)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1768 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1769 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1827 fit),
    True.intro⟩

theorem seat93_5411 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,15⟩) :
    Win n 15 (tr a (-2,11)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-2,11)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5386 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5396 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5410 fit),
    True.intro⟩

theorem seat93_5424 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,13⟩) :
    Win n 15 (tr a (-2,11)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-1,10)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5412 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5422 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5156 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5423 fit),
    True.intro⟩

theorem seat93_5452 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,6,15⟩) :
    Win n 15 (tr a (-4,11)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-4,11)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5425 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5426 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5451 fit),
    True.intro⟩

theorem seat93_5454 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,13⟩) :
    Win n 15 (tr a (-1,10)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-1,10)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5412 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5422 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5156 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5423 fit),
    True.intro⟩

theorem seat93_5476 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,13⟩) :
    Win n 15 (tr a (-1,10)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(0,9)) (t:=(4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5474 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5475 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5163 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1674 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1675 fit),
    True.intro⟩

theorem seat93_5486 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,6,15⟩) :
    Win n 15 (tr a (-5,11)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-4,10)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5479 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5477 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5485 fit),
    True.intro⟩

theorem seat93_5490 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,13⟩) :
    Win n 15 (tr a (-4,10)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-3,9)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1691 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1692 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1759 fit),
    True.intro⟩

theorem seat93_5492 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 15 (tr a (-4,10)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-4,10)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3394 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3416 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3424 fit),
    True.intro⟩

theorem seat93_5505 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,15⟩) :
    Win n 15 (tr a (-5,10)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-5,10)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5493 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5503 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3540 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5504 fit),
    True.intro⟩

theorem seat93_5531 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 15 (tr a (-3,10)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-3,10)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5523 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5526 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5530 fit),
    True.intro⟩

theorem seat93_5535 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,13⟩) :
    Win n 15 (tr a (-3,10)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5532 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5533 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1641 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5534 fit),
    True.intro⟩

theorem seat93_5571 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,13⟩) :
    Win n 15 (tr a (-5,10)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-4,9)) (t:=(1,8)) (children:=[(-1,4),(-1,5),(0,4),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5543 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5544 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5570 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1652 fit),
    True.intro⟩

theorem seat93_5578 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,13⟩) :
    Win n 15 (tr a (-6,10)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-5,9)) (t:=(1,8)) (children:=[(-1,4),(-1,5),(0,4),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5576 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3265 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5577 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1762 fit),
    True.intro⟩

theorem seat93_5616 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,15⟩) :
    Win n 15 (tr a (-4,10)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-4,10)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5596 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5600 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5614 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5615 fit),
    True.intro⟩

theorem seat93_5625 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,13⟩) :
    Win n 15 (tr a (-4,10)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-3,9)) (t:=(4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5617 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5618 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5624 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1919 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1920 fit),
    True.intro⟩

theorem seat93_5628 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,6,13⟩) :
    Win n 15 (tr a (-5,10)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-5,10)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5614 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5626 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5627 fit),
    True.intro⟩

theorem seat93_5634 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,13⟩) :
    Win n 15 (tr a (-5,10)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-4,9)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5624 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5632 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1919 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5633 fit),
    True.intro⟩

theorem seat93_5646 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 15 (tr a (-7,10)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-6,9)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1982 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1983 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2047 fit),
    True.intro⟩

theorem seat93_5650 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,6,15⟩) :
    Win n 15 (tr a (-4,11)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-4,11)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5425 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5426 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5451 fit),
    True.intro⟩

theorem seat93_5651 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,15⟩) :
    Win n 15 (tr a (-4,11)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-3,10)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5314 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5336 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3394 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5337 fit),
    True.intro⟩

theorem seat93_5689 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,5,15⟩) :
    Win n 15 (tr a (-6,11)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-6,11)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5652 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5653 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,4,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5688 fit),
    True.intro⟩

theorem seat93_5712 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,15⟩) :
    Win n 15 (tr a (-7,11)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-6,10)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5701 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5342 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5711 fit),
    True.intro⟩

theorem seat93_5715 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 15 (tr a (-6,10)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-6,10)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3540 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3541 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3547 fit),
    True.intro⟩

theorem seat93_5743 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,15⟩) :
    Win n 15 (tr a (-7,10)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-7,10)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5716 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5722 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5741 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5742 fit),
    True.intro⟩

theorem seat93_5750 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,5,15⟩) :
    Win n 15 (tr a (-6,11)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-6,11)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5652 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5653 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,4,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5688 fit),
    True.intro⟩

theorem seat93_5751 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,15⟩) :
    Win n 15 (tr a (-6,11)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-5,10)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5493 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5503 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3540 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5504 fit),
    True.intro⟩

theorem seat93_5786 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,5,15⟩) :
    Win n 15 (tr a (-8,11)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-8,11)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5752 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5753 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,4,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5785 fit),
    True.intro⟩

theorem seat93_5788 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,15⟩) :
    Win n 15 (tr a (-5,10)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-5,10)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5493 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5503 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3540 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5504 fit),
    True.intro⟩

theorem seat93_5791 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,15⟩) :
    Win n 15 (tr a (-5,10)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-4,9)) (t:=(4,6)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5789 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5790 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3333 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1901 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1938 fit),
    True.intro⟩

theorem seat93_5792 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,5,13⟩) :
    Win n 15 (tr a (-7,10)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-6,9)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1901 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1938 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1980 fit),
    True.intro⟩

#print axioms seat93_5792

end OMA.S_oeis_a225551.SolUpper93
