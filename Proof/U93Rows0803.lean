import U92Receivers
import U93Rows0501
import U93Rows0600
import U93Rows0601
import U93Rows0602
import U93Rows0700
import U93Rows0701
import U93Rows0702
import U93Rows0703

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_4052 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,6⟩) :
    Win n 8 (tr a (-2,4)) (tr a (-3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=7) (u:=(-2,4)) (t:=(1,6)) (children:=[(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-4,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1 fit),
    True.intro⟩

theorem seat93_4056 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 8 (tr a (-3,4)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-3,4)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2211 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4054 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4055 fit),
    True.intro⟩

theorem seat93_4057 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,5⟩) :
    Win n 8 (tr a (-4,4)) (tr a (-4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-4,4)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1076 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_283 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1088 fit),
    True.intro⟩

theorem seat93_4354 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,4⟩) :
    Win n 8 (tr a (-5,1)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-5,1)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_429 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_3956 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4353 fit),
    True.intro⟩

theorem seat93_4356 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,4⟩) :
    Win n 8 (tr a (-6,1)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,1)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3839 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3844 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3847 fit),
    True.intro⟩

theorem seat93_4448 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,3⟩) :
    Win n 8 (tr a (-5,0)) (tr a (4,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-5,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3842 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3858 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3859 fit),
    True.intro⟩

theorem seat93_4450 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,3⟩) :
    Win n 8 (tr a (-7,0)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3927 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3928 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3929 fit),
    True.intro⟩

theorem seat93_4453 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,3⟩) :
    Win n 8 (tr a (-8,0)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-7,0)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3933 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3929 fit),
    True.intro⟩

theorem seat93_4457 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 8 (tr a (-4,1)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-4,1)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2540 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1702 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2541 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1711 fit),
    True.intro⟩

theorem seat93_4459 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,5⟩) :
    Win n 8 (tr a (-1,2)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=7) (u:=(-2,3)) (t:=(3,5)) (children:=[(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_105 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_206 fit),
    True.intro⟩

theorem seat93_4465 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,3⟩) :
    Win n 8 (tr a (-6,0)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,0)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3927 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3928 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_3929 fit),
    True.intro⟩

theorem seat93_4496 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,2⟩) :
    Win n 8 (tr a (-7,1)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-6,0)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3967 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3968 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3969 fit),
    True.intro⟩

theorem seat93_4526 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,6⟩) :
    Win n 8 (tr a (-3,3)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=7) (u:=(-2,4)) (t:=(1,6)) (children:=[(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-4,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1 fit),
    True.intro⟩

theorem seat93_4543 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 8 (tr a (-6,3)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-6,3)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2416 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2423 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2427 fit),
    True.intro⟩

theorem seat93_4602 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 8 (tr a (-6,7)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-6,7)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4601 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2174 fit),
    True.intro⟩

theorem seat93_4611 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,10⟩) :
    Win n 8 (tr a (-5,6)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-5,6)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_855 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_863 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_864 fit),
    True.intro⟩

theorem seat93_4614 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 8 (tr a (-6,6)) (tr a (1,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-6,6)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4612 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4613 fit),
    True.intro⟩

theorem seat93_4625 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-7,8)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-7,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2010 fit),
    True.intro⟩

theorem seat93_4626 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 8 (tr a (-7,8)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-7,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2010 fit),
    True.intro⟩

theorem seat93_4627 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,8⟩) :
    Win n 8 (tr a (-9,8)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2174 fit),
    True.intro⟩

theorem seat93_4638 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,7⟩) :
    Win n 8 (tr a (-7,7)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-7,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1974 fit),
    True.intro⟩

theorem seat93_4646 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,7⟩) :
    Win n 8 (tr a (-8,7)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2174 fit),
    True.intro⟩

theorem seat93_4648 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 8 (tr a (-8,7)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2174 fit),
    True.intro⟩

theorem seat93_4649 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 8 (tr a (-8,6)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2135 fit),
    True.intro⟩

theorem seat93_4655 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 8 (tr a (-8,8)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2074 fit),
    True.intro⟩

theorem seat93_4661 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,7⟩) :
    Win n 8 (tr a (-8,7)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2174 fit),
    True.intro⟩

theorem seat93_4684 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (0,8)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(0,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1680 fit),
    True.intro⟩

theorem seat93_4690 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-5,8)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-5,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1907 fit),
    True.intro⟩

theorem seat93_4706 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 8 (tr a (-1,8)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,8)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1772 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1773 fit),
    True.intro⟩

theorem seat93_4707 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,8⟩) :
    Win n 8 (tr a (-2,8)) (tr a (-2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,7)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1079 fit),
    True.intro⟩

theorem seat93_4708 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-4,8)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-4,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1698 fit),
    True.intro⟩

theorem seat93_4710 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 8 (tr a (-2,7)) (tr a (-1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-2,7)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3067 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3068 fit),
    True.intro⟩

theorem seat93_4711 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,7⟩) :
    Win n 8 (tr a (-3,7)) (tr a (-2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-3,7)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2733 fit),
    True.intro⟩

theorem seat93_4719 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-7,8)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-7,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2010 fit),
    True.intro⟩

theorem seat93_4733 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,9⟩) :
    Win n 8 (tr a (-1,6)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_2143 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_201 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4732 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_2141 fit),
    True.intro⟩

theorem seat93_4751 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 8 (tr a (-3,9)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-2,8)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4750 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1698 fit),
    True.intro⟩

theorem seat93_4753 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 8 (tr a (-2,8)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-2,8)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4750 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1698 fit),
    True.intro⟩

theorem seat93_4805 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-6,8)) (tr a (-3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-6,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1800 fit),
    True.intro⟩

theorem seat93_4890 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,11⟩) :
    Win n 8 (tr a (-1,5)) (tr a (-4,11)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_103 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_108 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1268 fit),
    True.intro⟩

theorem seat93_4894 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,11⟩) :
    Win n 8 (tr a (-1,5)) (tr a (-3,11)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_792 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_793 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_344 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_83 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_84 fit),
    True.intro⟩

theorem seat93_4895 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,11⟩) :
    Win n 8 (tr a (0,5)) (tr a (2,11)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1619 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1620 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1618 fit),
    True.intro⟩

theorem seat93_4900 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,11⟩) :
    Win n 8 (tr a (-1,5)) (tr a (1,11)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(1,1)) (children:=[(-1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_196 fit),
    True.intro⟩

theorem seat93_4902 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,11⟩) :
    Win n 8 (tr a (0,5)) (tr a (2,11)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(2,3)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1620 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_999 fit),
    True.intro⟩

theorem seat93_4950 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,11⟩) :
    Win n 8 (tr a (-1,5)) (tr a (-5,11)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_58 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_59 fit),
    True.intro⟩

theorem seat93_4953 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,11⟩) :
    Win n 8 (tr a (-1,5)) (tr a (3,11)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1894 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1895 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1898 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_34 fit),
    True.intro⟩

theorem seat93_4964 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,11⟩) :
    Win n 8 (tr a (-1,5)) (tr a (4,11)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_792 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_793 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_344 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_83 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_84 fit),
    True.intro⟩

theorem seat93_4970 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,11⟩) :
    Win n 8 (tr a (-1,5)) (tr a (6,11)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4968 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2764 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4969 fit),
    True.intro⟩

theorem seat93_4971 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,11⟩) :
    Win n 8 (tr a (-1,5)) (tr a (6,11)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_103 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_108 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1268 fit),
    True.intro⟩

theorem seat93_5031 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,8,9⟩) :
    Win n 8 (tr a (-1,9)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(0,8)) (t:=(-4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1566 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5030 fit),
    True.intro⟩

theorem seat93_5044 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-3,8)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-3,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1596 fit),
    True.intro⟩

theorem seat93_5082 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 8 (tr a (0,9)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(0,8)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5030 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1566 fit),
    True.intro⟩

theorem seat93_5151 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 8 (tr a (-1,9)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(0,8)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5030 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1566 fit),
    True.intro⟩

theorem seat93_5219 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 8 (tr a (0,8)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(0,8)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5030 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1566 fit),
    True.intro⟩

theorem seat93_5220 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-2,8)) (tr a (-6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-2,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1566 fit),
    True.intro⟩

theorem seat93_5224 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 8 (tr a (-1,7)) (tr a (-7,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,7)) (t:=(-6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1717 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5223 fit),
    True.intro⟩

theorem seat93_5254 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,15⟩) :
    Win n 8 (tr a (-1,7)) (tr a (-7,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(0,6)) (t:=(-7,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1946 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1947 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,7,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5225 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5227 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5253 fit),
    True.intro⟩

theorem seat93_5260 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 8 (tr a (-1,8)) (tr a (4,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1570 fit),
    True.intro⟩

theorem seat93_5261 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 8 (tr a (0,8)) (tr a (5,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(0,8)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1834 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1835 fit),
    True.intro⟩

theorem seat93_5266 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 8 (tr a (-1,7)) (tr a (-7,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,7)) (t:=(-5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1229 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_3271 fit),
    True.intro⟩

theorem seat93_5269 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,13⟩) :
    Win n 8 (tr a (0,6)) (tr a (7,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(7,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3303 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3304 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1952 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1969 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2103 fit),
    True.intro⟩

theorem seat93_5271 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 8 (tr a (-1,6)) (tr a (-8,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-1,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_991 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_992 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_995 fit),
    True.intro⟩

theorem seat93_5277 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,13⟩) :
    Win n 8 (tr a (-1,6)) (tr a (-8,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(-8,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_5272 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_5273 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5274 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_5275 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_5276 fit),
    True.intro⟩

theorem seat93_5279 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,13⟩) :
    Win n 8 (tr a (0,6)) (tr a (7,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(0,6)) (t:=(6,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3274 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3290 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1925 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1290 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1291 fit),
    True.intro⟩

theorem seat93_5289 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-3,8)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-3,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1596 fit),
    True.intro⟩

theorem seat93_5292 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 8 (tr a (-2,7)) (tr a (-7,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-2,7)) (t:=(-5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1090 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5291 fit),
    True.intro⟩

theorem seat93_5295 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 8 (tr a (-2,6)) (tr a (-8,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-2,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1006 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1007 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1020 fit),
    True.intro⟩

theorem seat93_5298 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,13⟩) :
    Win n 8 (tr a (-2,6)) (tr a (-8,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(-8,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1952 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1968 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3303 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_5296 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_5297 fit),
    True.intro⟩

theorem seat93_5317 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 8 (tr a (-3,7)) (tr a (-7,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-3,7)) (t:=(-5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1216 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_5316 fit),
    True.intro⟩

theorem seat93_5320 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 8 (tr a (-3,6)) (tr a (-8,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-3,6)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1164 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1162 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1167 fit),
    True.intro⟩

theorem seat93_5323 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,6⟩) :
    Win n 8 (tr a (-3,6)) (tr a (-8,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-2,5)) (t:=(-8,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1742 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_1743 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3317 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_5321 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_5322 fit),
    True.intro⟩

theorem seat93_5363 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,8,9⟩) :
    Win n 8 (tr a (-1,9)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(0,8)) (t:=(-5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1985 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5362 fit),
    True.intro⟩

theorem seat93_5388 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,8,9⟩) :
    Win n 8 (tr a (-1,9)) (tr a (-2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(0,8)) (t:=(-2,1)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1680 fit),
    True.intro⟩

theorem seat93_5404 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 8 (tr a (0,9)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(0,8)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5362 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1985 fit),
    True.intro⟩

theorem seat93_5413 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-4,8)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-4,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1698 fit),
    True.intro⟩

theorem seat93_5445 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 8 (tr a (-2,9)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,8)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5444 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1858 fit),
    True.intro⟩

theorem seat93_5460 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-5,8)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-5,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1907 fit),
    True.intro⟩

theorem seat93_5517 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 8 (tr a (-2,9)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,8)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1596 fit),
    True.intro⟩

theorem seat93_5518 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,9⟩) :
    Win n 8 (tr a (-4,9)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-3,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1596 fit),
    True.intro⟩

theorem seat93_5549 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 8 (tr a (-1,8)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,8)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1596 fit),
    True.intro⟩

theorem seat93_5608 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 8 (tr a (-4,9)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-3,8)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5607 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1907 fit),
    True.intro⟩

theorem seat93_5609 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,9⟩) :
    Win n 8 (tr a (-6,9)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-5,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1907 fit),
    True.intro⟩

theorem seat93_5673 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 8 (tr a (-1,8)) (tr a (6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-1,8)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5444 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1858 fit),
    True.intro⟩

theorem seat93_5682 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 8 (tr a (-4,9)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-3,8)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5681 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2053 fit),
    True.intro⟩

theorem seat93_5696 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 8 (tr a (-5,9)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-4,8)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5695 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1800 fit),
    True.intro⟩

theorem seat93_5728 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 8 (tr a (-4,8)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-4,8)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5695 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1800 fit),
    True.intro⟩

theorem seat93_5736 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 8 (tr a (-7,9)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-6,8)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5735 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2074 fit),
    True.intro⟩

theorem seat93_5768 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 8 (tr a (-3,8)) (tr a (6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-3,8)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5681 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2053 fit),
    True.intro⟩

theorem seat93_5770 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,15⟩) :
    Win n 8 (tr a (-1,7)) (tr a (7,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(0,6)) (t:=(7,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5227 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5253 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,7,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5225 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1946 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1947 fit),
    True.intro⟩

theorem seat93_5778 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 8 (tr a (-5,9)) (tr a (5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-4,8)) (t:=(5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5777 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2154 fit),
    True.intro⟩

theorem seat93_5815 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,8,15⟩) :
    Win n 8 (tr a (0,6)) (tr a (8,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(0,6)) (t:=(7,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5227 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5253 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,7,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5225 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1946 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1947 fit),
    True.intro⟩

theorem seat93_5816 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,8,13⟩) :
    Win n 8 (tr a (0,6)) (tr a (8,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(8,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_5275 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_5276 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5274 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_5272 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_5273 fit),
    True.intro⟩

theorem seat93_5903 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 8 (tr a (-6,9)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-5,8)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5902 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2010 fit),
    True.intro⟩

theorem seat93_5904 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,9⟩) :
    Win n 8 (tr a (-8,9)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-7,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2010 fit),
    True.intro⟩

theorem seat93_5908 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 8 (tr a (-5,8)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-5,8)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_5902 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2010 fit),
    True.intro⟩

theorem seat93_5913 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,13⟩) :
    Win n 8 (tr a (-3,7)) (tr a (6,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-2,6)) (t:=(6,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5910 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5911 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_5912 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2022 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2026 fit),
    True.intro⟩

theorem seat93_5916 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 8 (tr a (-6,8)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-6,8)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2154 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2155 fit),
    True.intro⟩

theorem seat93_5929 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 8 (tr a (-6,8)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-6,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1800 fit),
    True.intro⟩

theorem seat93_5930 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-8,8)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-7,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1974 fit),
    True.intro⟩

theorem seat93_6006 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,8⟩) :
    Win n 8 (tr a (-6,8)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-6,8)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1800 fit),
    True.intro⟩

theorem seat93_6106 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 8 (tr a (-8,7)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,7)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_2174 fit),
    True.intro⟩

theorem seat93_6117 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,5⟩) :
    Win n 8 (tr a (-8,5)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_966 fit),
    True.intro⟩

theorem seat93_6125 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,5⟩) :
    Win n 8 (tr a (-8,5)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_966 fit),
    True.intro⟩

theorem seat93_6126 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,4⟩) :
    Win n 8 (tr a (-8,4)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2392 fit),
    True.intro⟩

theorem seat93_6132 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,6⟩) :
    Win n 8 (tr a (-8,6)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2135 fit),
    True.intro⟩

theorem seat93_6141 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,5⟩) :
    Win n 8 (tr a (-8,5)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_966 fit),
    True.intro⟩

theorem seat93_6163 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,6⟩) :
    Win n 8 (tr a (-8,6)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2135 fit),
    True.intro⟩

theorem seat93_6165 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,6⟩) :
    Win n 8 (tr a (-8,6)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2135 fit),
    True.intro⟩

theorem seat93_6166 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,5⟩) :
    Win n 8 (tr a (-8,5)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_966 fit),
    True.intro⟩

theorem seat93_6185 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,4⟩) :
    Win n 8 (tr a (-8,4)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2392 fit),
    True.intro⟩

theorem seat93_6187 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,4⟩) :
    Win n 8 (tr a (-8,4)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2392 fit),
    True.intro⟩

theorem seat93_6188 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,3⟩) :
    Win n 8 (tr a (-8,3)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2584 fit),
    True.intro⟩

theorem seat93_6203 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 8 (tr a (-7,5)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-6,4)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2388 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2389 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2390 fit),
    True.intro⟩

theorem seat93_6221 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,4⟩) :
    Win n 8 (tr a (-8,4)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2392 fit),
    True.intro⟩

theorem seat93_6229 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,4⟩) :
    Win n 8 (tr a (-8,3)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2584 fit),
    True.intro⟩

theorem seat93_6311 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,3⟩) :
    Win n 8 (tr a (-7,3)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-6,2)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2564 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2565 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2566 fit),
    True.intro⟩

theorem seat93_6319 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,3⟩) :
    Win n 8 (tr a (-8,3)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2584 fit),
    True.intro⟩

theorem seat93_6321 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,3⟩) :
    Win n 8 (tr a (-8,3)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2584 fit),
    True.intro⟩

theorem seat93_6322 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,2⟩) :
    Win n 8 (tr a (-8,2)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2568 fit),
    True.intro⟩

theorem seat93_6336 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,5⟩) :
    Win n 8 (tr a (-8,5)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,5)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_966 fit),
    True.intro⟩

theorem seat93_6354 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,3⟩) :
    Win n 8 (tr a (-8,2)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2568 fit),
    True.intro⟩

theorem seat93_6356 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,2⟩) :
    Win n 8 (tr a (-8,2)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2568 fit),
    True.intro⟩

theorem seat93_6357 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,2⟩) :
    Win n 8 (tr a (-8,1)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3986 fit),
    True.intro⟩

theorem seat93_6390 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,2⟩) :
    Win n 8 (tr a (-8,2)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2568 fit),
    True.intro⟩

theorem seat93_6398 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,4⟩) :
    Win n 8 (tr a (-8,1)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3986 fit),
    True.intro⟩

theorem seat93_6437 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,3⟩) :
    Win n 8 (tr a (-8,3)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2584 fit),
    True.intro⟩

theorem seat93_6450 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,3⟩) :
    Win n 8 (tr a (-8,1)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3986 fit),
    True.intro⟩

theorem seat93_6465 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,2⟩) :
    Win n 8 (tr a (-8,1)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3986 fit),
    True.intro⟩

theorem seat93_6466 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,2⟩) :
    Win n 8 (tr a (-8,0)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3971 fit),
    True.intro⟩

theorem seat93_6515 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,3⟩) :
    Win n 8 (tr a (-8,0)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3971 fit),
    True.intro⟩

theorem seat93_6530 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,2⟩) :
    Win n 8 (tr a (-8,0)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3971 fit),
    True.intro⟩

#print axioms seat93_6530

end OMA.S_oeis_a225551.SolUpper93
