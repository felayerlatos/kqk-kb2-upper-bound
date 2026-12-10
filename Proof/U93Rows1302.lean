import U92Receivers
import U93Rows1004
import U93Rows1100
import U93Rows1101
import U93Rows1102
import U93Rows1103
import U93Rows1200
import U93Rows1201
import U93Rows1202
import U93Rows1203

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_4654 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,11⟩) :
    Win n 13 (tr a (-9,8)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3749 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3750 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3753 fit),
    True.intro⟩

theorem seat93_4700 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,13⟩) :
    Win n 13 (tr a (-2,9)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-2,9)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4683 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4698 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4699 fit),
    True.intro⟩

theorem seat93_4703 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,13⟩) :
    Win n 13 (tr a (-2,9)) (tr a (-3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3046 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2802 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4701 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4702 fit),
    True.intro⟩

theorem seat93_4705 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,13⟩) :
    Win n 13 (tr a (-2,9)) (tr a (-1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-2,9)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4683 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4698 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4699 fit),
    True.intro⟩

theorem seat93_4729 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,13⟩) :
    Win n 13 (tr a (-4,9)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-4,9)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4717 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4727 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4728 fit),
    True.intro⟩

theorem seat93_4740 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,13⟩) :
    Win n 13 (tr a (-4,9)) (tr a (-3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4737 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2774 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4738 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4739 fit),
    True.intro⟩

theorem seat93_4745 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,13⟩) :
    Win n 13 (tr a (-4,9)) (tr a (-1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-4,9)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4717 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4727 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4728 fit),
    True.intro⟩

theorem seat93_4759 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-6,9)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-6,9)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3542 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3332 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4758 fit),
    True.intro⟩

theorem seat93_4766 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,13⟩) :
    Win n 13 (tr a (-6,9)) (tr a (-3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-5,8)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4760 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4761 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4765 fit),
    True.intro⟩

theorem seat93_4792 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 13 (tr a (-1,9)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1611 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1612 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1636 fit),
    True.intro⟩

theorem seat93_4797 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 13 (tr a (0,9)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1611 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1612 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1636 fit),
    True.intro⟩

theorem seat93_4798 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,9,13⟩) :
    Win n 13 (tr a (-1,9)) (tr a (-1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-1,9)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2987 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2995 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2996 fit),
    True.intro⟩

theorem seat93_4815 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,13⟩) :
    Win n 13 (tr a (-3,9)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-3,9)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4799 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4813 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4814 fit),
    True.intro⟩

theorem seat93_4822 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,13⟩) :
    Win n 13 (tr a (-3,9)) (tr a (-3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-2,8)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4819 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2821 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4820 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4821 fit),
    True.intro⟩

theorem seat93_4916 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,11⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-3,11)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(2,6)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_465 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_466 fit),
    True.intro⟩

theorem seat93_4925 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,11⟩) :
    Win n 13 (tr a (0,8)) (tr a (2,11)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(2,11)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4917 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4918 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4919 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4923 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4924 fit),
    True.intro⟩

theorem seat93_4929 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,11⟩) :
    Win n 13 (tr a (-1,8)) (tr a (1,11)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(1,11)) (children:=[(-1,4),(-1,5),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4926 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4927 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4928 fit),
    True.intro⟩

theorem seat93_4936 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,11⟩) :
    Win n 13 (tr a (0,8)) (tr a (4,11)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(0,7)) (children:=[(-1,4),(-1,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_778 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1545 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1545 fit),
    True.intro⟩

theorem seat93_4992 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,11⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-5,11)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(-5,11)) (children:=[(-1,4),(-1,5),(0,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4957 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4958 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4959 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4991 fit),
    True.intro⟩

theorem seat93_4998 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,11⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-2,11)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(-2,11)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4923 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4924 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4919 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4917 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4918 fit),
    True.intro⟩

theorem seat93_5000 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,11⟩) :
    Win n 13 (tr a (0,8)) (tr a (1,11)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(1,11)) (children:=[(-1,4),(-1,5),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4926 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4927 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4928 fit),
    True.intro⟩

theorem seat93_5029 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 13 (tr a (0,10)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-1,9)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5024 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2981 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5028 fit),
    True.intro⟩

theorem seat93_5050 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,13⟩) :
    Win n 13 (tr a (-1,10)) (tr a (-1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-1,10)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5038 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5048 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5049 fit),
    True.intro⟩

theorem seat93_5060 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,13⟩) :
    Win n 13 (tr a (-3,10)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-2,9)) (t:=(-3,4)) (children:=[(-1,1),(-1,3),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5054 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2998 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2996 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5059 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3016 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3017 fit),
    True.intro⟩

theorem seat93_5061 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,13⟩) :
    Win n 13 (tr a (-3,10)) (tr a (-3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-2,9)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2998 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2995 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3016 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3017 fit),
    True.intro⟩

theorem seat93_5066 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 13 (tr a (0,9)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(0,9)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3098 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3099 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3100 fit),
    True.intro⟩

theorem seat93_5067 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,12⟩) :
    Win n 13 (tr a (0,9)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3027 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_465 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3028 fit),
    True.intro⟩

theorem seat93_5068 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 13 (tr a (-1,9)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-1,9)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3368 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3375 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3124 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3376 fit),
    True.intro⟩

theorem seat93_5073 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,13⟩) :
    Win n 13 (tr a (-1,10)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-1,10)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5038 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5048 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5049 fit),
    True.intro⟩

theorem seat93_5077 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,9,13⟩) :
    Win n 13 (tr a (-1,10)) (tr a (-3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(0,9)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5074 fit),
    link91 (d:=0) (m:=true) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3065 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5075 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5076 fit),
    True.intro⟩

theorem seat93_5086 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,13⟩) :
    Win n 13 (tr a (-1,10)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-1,10)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5078 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5079 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5085 fit),
    True.intro⟩

theorem seat93_5095 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,13⟩) :
    Win n 13 (tr a (-1,9)) (tr a (-4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-1,9)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5088 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3098 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5093 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5094 fit),
    True.intro⟩

theorem seat93_5096 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,12⟩) :
    Win n 13 (tr a (-1,9)) (tr a (-4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1077 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1078 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3130 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3412 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3413 fit),
    True.intro⟩

theorem seat93_5099 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 13 (tr a (-2,10)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-1,9)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5024 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2981 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5028 fit),
    True.intro⟩

theorem seat93_5102 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,13⟩) :
    Win n 13 (tr a (-1,9)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-1,9)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3065 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3075 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3076 fit),
    True.intro⟩

theorem seat93_5106 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,13⟩) :
    Win n 13 (tr a (-2,9)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-2,9)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5103 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5104 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3189 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5105 fit),
    True.intro⟩

theorem seat93_5120 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 13 (tr a (0,10)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(0,10)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5114 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5115 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5119 fit),
    True.intro⟩

theorem seat93_5128 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,12⟩) :
    Win n 13 (tr a (-2,10)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-2,10)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5123 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5126 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5127 fit),
    True.intro⟩

theorem seat93_5129 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,13⟩) :
    Win n 13 (tr a (-2,10)) (tr a (-3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-1,9)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5088 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3098 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5093 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5094 fit),
    True.intro⟩

theorem seat93_5132 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 13 (tr a (-1,10)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-1,9)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5024 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2981 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5028 fit),
    True.intro⟩

theorem seat93_5145 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 13 (tr a (0,10)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(0,10)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5114 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5115 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5119 fit),
    True.intro⟩

theorem seat93_5146 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 13 (tr a (0,10)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(0,9)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5075 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5076 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3065 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5074 fit),
    True.intro⟩

theorem seat93_5155 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,13⟩) :
    Win n 13 (tr a (-2,10)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-2,10)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5147 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3359 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5154 fit),
    True.intro⟩

theorem seat93_5161 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,13⟩) :
    Win n 13 (tr a (-3,10)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-2,9)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5158 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5097 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5160 fit),
    True.intro⟩

theorem seat93_5164 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,13⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-5,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1211 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1212 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2254 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3019 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3020 fit),
    True.intro⟩

theorem seat93_5165 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,12⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-5,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3027 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_465 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3028 fit),
    True.intro⟩

theorem seat93_5167 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,12⟩) :
    Win n 13 (tr a (-2,9)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3027 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_465 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3028 fit),
    True.intro⟩

theorem seat93_5169 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 13 (tr a (-2,9)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-2,9)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3124 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3125 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3128 fit),
    True.intro⟩

theorem seat93_5170 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,13⟩) :
    Win n 13 (tr a (-3,9)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-3,9)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3312 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3326 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1863 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3327 fit),
    True.intro⟩

theorem seat93_5288 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,15⟩) :
    Win n 13 (tr a (-1,10)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-1,10)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5259 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5286 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5147 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5287 fit),
    True.intro⟩

theorem seat93_5311 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 13 (tr a (-1,10)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(0,9)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5305 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5310 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3368 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3124 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3125 fit),
    True.intro⟩

theorem seat93_5312 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,13⟩) :
    Win n 13 (tr a (-2,10)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-2,10)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5147 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3359 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5154 fit),
    True.intro⟩

theorem seat93_5313 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 13 (tr a (-3,10)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-2,9)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3124 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3125 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3128 fit),
    True.intro⟩

theorem seat93_5315 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 13 (tr a (0,9)) (tr a (5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(0,9)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5305 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5310 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3368 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3124 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3125 fit),
    True.intro⟩

theorem seat93_5335 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,12⟩) :
    Win n 13 (tr a (0,9)) (tr a (5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(5,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5332 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5333 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5334 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3195 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3196 fit),
    True.intro⟩

theorem seat93_5372 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,15⟩) :
    Win n 13 (tr a (0,11)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(0,11)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5368 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,10,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5369 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5371 fit),
    True.intro⟩

theorem seat93_5378 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,13⟩) :
    Win n 13 (tr a (0,11)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(0,10)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5375 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5376 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5078 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5377 fit),
    True.intro⟩

theorem seat93_5385 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,15⟩) :
    Win n 13 (tr a (-2,11)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-2,11)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5379 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5380 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5384 fit),
    True.intro⟩

theorem seat93_5393 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,9,13⟩) :
    Win n 13 (tr a (-1,10)) (tr a (-4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-1,10)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5387 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5114 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5391 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5392 fit),
    True.intro⟩

theorem seat93_5394 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,9,13⟩) :
    Win n 13 (tr a (-1,10)) (tr a (-4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(0,9)) (t:=(-4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3124 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3125 fit),
    link91 (d:=0) (m:=true) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3368 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5305 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5310 fit),
    True.intro⟩

theorem seat93_5395 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 13 (tr a (-1,10)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(0,9)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3098 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3099 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3100 fit),
    True.intro⟩

theorem seat93_5397 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,15⟩) :
    Win n 13 (tr a (-2,11)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-2,11)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5379 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5380 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5384 fit),
    True.intro⟩

theorem seat93_5398 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,15⟩) :
    Win n 13 (tr a (-2,11)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-1,10)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5259 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5286 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5147 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5287 fit),
    True.intro⟩

theorem seat93_5409 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,15⟩) :
    Win n 13 (tr a (-4,11)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-4,11)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5399 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5403 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5408 fit),
    True.intro⟩

theorem seat93_5419 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,9,13⟩) :
    Win n 13 (tr a (-1,9)) (tr a (-5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-1,9)) (t:=(-4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3065 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3075 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5075 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5417 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5418 fit),
    True.intro⟩

theorem seat93_5420 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,12⟩) :
    Win n 13 (tr a (-1,9)) (tr a (-5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(-5,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3195 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3196 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5334 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5332 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5333 fit),
    True.intro⟩

theorem seat93_5421 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 13 (tr a (0,9)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(0,9)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5075 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5076 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3065 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5074 fit),
    True.intro⟩

theorem seat93_5427 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,15⟩) :
    Win n 13 (tr a (-4,11)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-4,11)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5399 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5403 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5408 fit),
    True.intro⟩

theorem seat93_5434 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,15⟩) :
    Win n 13 (tr a (-4,11)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-3,10)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5428 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5431 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5432 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5433 fit),
    True.intro⟩

theorem seat93_5450 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,15⟩) :
    Win n 13 (tr a (-6,11)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-6,11)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5435 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5443 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5449 fit),
    True.intro⟩

theorem seat93_5470 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,13⟩) :
    Win n 13 (tr a (-2,9)) (tr a (-5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-2,9)) (t:=(-4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3098 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3099 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5093 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5468 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5469 fit),
    True.intro⟩

theorem seat93_5473 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,13⟩) :
    Win n 13 (tr a (-2,9)) (tr a (-5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(-5,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3130 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3133 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3412 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5471 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5472 fit),
    True.intro⟩

theorem seat93_5480 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,15⟩) :
    Win n 13 (tr a (-3,10)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-3,10)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5428 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5431 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5432 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5433 fit),
    True.intro⟩

theorem seat93_5483 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,15⟩) :
    Win n 13 (tr a (-3,10)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-2,9)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5481 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5482 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3312 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1863 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1877 fit),
    True.intro⟩

theorem seat93_5484 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-5,10)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-4,9)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1863 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1877 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1883 fit),
    True.intro⟩

theorem seat93_5494 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,15⟩) :
    Win n 13 (tr a (-2,9)) (tr a (5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-2,9)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5481 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5482 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3312 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1863 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1877 fit),
    True.intro⟩

theorem seat93_5502 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 13 (tr a (-2,9)) (tr a (5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(5,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5495 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5501 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3329 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1885 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1886 fit),
    True.intro⟩

theorem seat93_5509 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,13⟩) :
    Win n 13 (tr a (-1,10)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-1,10)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5078 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5079 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5085 fit),
    True.intro⟩

theorem seat93_5510 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 13 (tr a (-1,10)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(0,9)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5075 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5076 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3065 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5074 fit),
    True.intro⟩

theorem seat93_5522 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,13⟩) :
    Win n 13 (tr a (-3,10)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-3,10)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5511 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5512 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5521 fit),
    True.intro⟩

theorem seat93_5524 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,12⟩) :
    Win n 13 (tr a (0,9)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3412 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3413 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3130 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1077 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1078 fit),
    True.intro⟩

theorem seat93_5530 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-4,10)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-3,9)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5527 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5525 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5529 fit),
    True.intro⟩

theorem seat93_5534 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 13 (tr a (-3,9)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-2,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1225 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1226 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1253 fit),
    True.intro⟩

theorem seat93_5536 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-3,9)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-3,9)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3189 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3192 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3193 fit),
    True.intro⟩

theorem seat93_5538 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,13⟩) :
    Win n 13 (tr a (-4,9)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-4,9)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5537 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3486 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3493 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3494 fit),
    True.intro⟩

theorem seat93_5545 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,13⟩) :
    Win n 13 (tr a (-3,9)) (tr a (-1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-3,9)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4799 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4813 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4814 fit),
    True.intro⟩

theorem seat93_5559 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-5,9)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-5,9)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5546 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5547 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5558 fit),
    True.intro⟩

theorem seat93_5569 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 13 (tr a (-5,9)) (tr a (-3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-4,8)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5565 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5566 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5567 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5568 fit),
    True.intro⟩

theorem seat93_5590 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,15⟩) :
    Win n 13 (tr a (-2,10)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-2,10)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5587 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5588 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5511 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5589 fit),
    True.intro⟩

theorem seat93_5593 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 13 (tr a (-2,10)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-1,9)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5591 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5592 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5103 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3189 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3192 fit),
    True.intro⟩

theorem seat93_5594 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,13⟩) :
    Win n 13 (tr a (-3,10)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-3,10)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5511 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5512 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5521 fit),
    True.intro⟩

theorem seat93_5595 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-4,10)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-3,9)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3189 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3192 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3193 fit),
    True.intro⟩

theorem seat93_5597 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 13 (tr a (-1,9)) (tr a (5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-1,9)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5591 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5592 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5103 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3189 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3192 fit),
    True.intro⟩

theorem seat93_5598 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,12⟩) :
    Win n 13 (tr a (-1,9)) (tr a (5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(5,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5332 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5333 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5334 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3195 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3196 fit),
    True.intro⟩

theorem seat93_5599 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,13⟩) :
    Win n 13 (tr a (-2,9)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-2,9)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5103 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5104 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3189 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5105 fit),
    True.intro⟩

theorem seat93_5601 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,13⟩) :
    Win n 13 (tr a (-3,10)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-2,9)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5103 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5104 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3189 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5105 fit),
    True.intro⟩

theorem seat93_5613 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,13⟩) :
    Win n 13 (tr a (-5,10)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-5,10)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5602 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5603 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5612 fit),
    True.intro⟩

theorem seat93_5623 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,12⟩) :
    Win n 13 (tr a (-2,9)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5334 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5622 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3195 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1227 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1228 fit),
    True.intro⟩

theorem seat93_5627 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-6,10)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-5,9)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5546 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5547 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5558 fit),
    True.intro⟩

theorem seat93_5633 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 13 (tr a (-5,9)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-4,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1262 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1267 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1325 fit),
    True.intro⟩

theorem seat93_5635 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-5,9)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-5,9)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3493 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3505 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3506 fit),
    True.intro⟩

theorem seat93_5643 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,13⟩) :
    Win n 13 (tr a (-6,9)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-6,9)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5636 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5641 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4597 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5642 fit),
    True.intro⟩

theorem seat93_5654 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,15⟩) :
    Win n 13 (tr a (-6,11)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-6,11)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5435 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5443 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5449 fit),
    True.intro⟩

theorem seat93_5669 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,15⟩) :
    Win n 13 (tr a (-6,11)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-5,10)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5655 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5663 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5667 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5668 fit),
    True.intro⟩

theorem seat93_5687 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,15⟩) :
    Win n 13 (tr a (-8,11)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-8,11)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5670 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5679 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5686 fit),
    True.intro⟩

theorem seat93_5700 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,13⟩) :
    Win n 13 (tr a (-6,10)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-6,10)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5667 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5692 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5699 fit),
    True.intro⟩

theorem seat93_5702 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,15⟩) :
    Win n 13 (tr a (-5,10)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-5,10)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5655 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5663 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5667 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5668 fit),
    True.intro⟩

theorem seat93_5708 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,15⟩) :
    Win n 13 (tr a (-5,10)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-4,9)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5703 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5706 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5707 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2058 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2059 fit),
    True.intro⟩

theorem seat93_5709 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,13⟩) :
    Win n 13 (tr a (-6,10)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-6,10)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5667 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5692 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5699 fit),
    True.intro⟩

theorem seat93_5710 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-7,10)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-6,9)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2058 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2059 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2066 fit),
    True.intro⟩

theorem seat93_5717 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,15⟩) :
    Win n 13 (tr a (-4,9)) (tr a (5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-4,9)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5703 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5706 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5707 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2058 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2059 fit),
    True.intro⟩

theorem seat93_5720 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,15⟩) :
    Win n 13 (tr a (-4,9)) (tr a (5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(5,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5718 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5719 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3587 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1809 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1810 fit),
    True.intro⟩

theorem seat93_5721 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,13⟩) :
    Win n 13 (tr a (-5,9)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-5,9)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5707 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3441 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2058 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3442 fit),
    True.intro⟩

theorem seat93_5723 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,13⟩) :
    Win n 13 (tr a (-6,10)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-5,9)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5707 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3441 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2058 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3442 fit),
    True.intro⟩

theorem seat93_5740 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,13⟩) :
    Win n 13 (tr a (-8,10)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-8,10)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5724 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5725 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5739 fit),
    True.intro⟩

theorem seat93_5754 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,15⟩) :
    Win n 13 (tr a (-8,11)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-8,11)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5670 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5679 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5686 fit),
    True.intro⟩

theorem seat93_5764 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,15⟩) :
    Win n 13 (tr a (-8,11)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-7,10)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5755 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5762 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5724 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5763 fit),
    True.intro⟩

theorem seat93_5784 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,15⟩) :
    Win n 13 (tr a (-10,11)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-10,11)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5765 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5775 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5783 fit),
    True.intro⟩

theorem seat93_5797 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,15⟩) :
    Win n 13 (tr a (-7,10)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-7,10)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5755 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5762 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5724 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5763 fit),
    True.intro⟩

theorem seat93_5806 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,15⟩) :
    Win n 13 (tr a (-7,10)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-6,9)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5798 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5804 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5805 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2160 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2167 fit),
    True.intro⟩

theorem seat93_5807 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,13⟩) :
    Win n 13 (tr a (-8,10)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-8,10)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5724 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5725 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5739 fit),
    True.intro⟩

theorem seat93_5808 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-9,10)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-8,9)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2160 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2167 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2179 fit),
    True.intro⟩

theorem seat93_5810 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,15⟩) :
    Win n 13 (tr a (-10,11)) (tr a (3,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-10,11)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5765 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5775 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5783 fit),
    True.intro⟩

theorem seat93_5826 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,15⟩) :
    Win n 13 (tr a (-10,11)) (tr a (3,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-9,10)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5811 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5823 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5824 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5825 fit),
    True.intro⟩

theorem seat93_5833 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,13⟩) :
    Win n 13 (tr a (-12,11)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=12) (u:=(-11,10)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5827 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5825 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5832 fit),
    True.intro⟩

theorem seat93_5852 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-8,10)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-7,9)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5805 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5851 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2160 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3553 fit),
    True.intro⟩

theorem seat93_5859 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,15⟩) :
    Win n 13 (tr a (-6,9)) (tr a (5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-6,9)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5798 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5804 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5805 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2160 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2167 fit),
    True.intro⟩

theorem seat93_5863 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,15⟩) :
    Win n 13 (tr a (-6,9)) (tr a (5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-5,8)) (t:=(5,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5860 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_5861 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5862 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2181 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2185 fit),
    True.intro⟩

theorem seat93_5864 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-7,9)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-7,9)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5805 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5851 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2160 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3553 fit),
    True.intro⟩

theorem seat93_5870 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,15⟩) :
    Win n 13 (tr a (-9,10)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-9,10)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5811 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5823 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5824 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5825 fit),
    True.intro⟩

#print axioms seat93_5870

end OMA.S_oeis_a225551.SolUpper93
