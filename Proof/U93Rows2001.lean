import U92Receivers
import U93Rows1600
import U93Rows1700
import U93Rows1701
import U93Rows1800
import U93Rows1801
import U93Rows1900
import U93Rows1901

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_6683 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,11⟩) :
    Win n 20 (tr a (-3,7)) (tr a (-6,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-3,7)) (t:=(-5,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2600 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6676 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2604 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6681 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6682 fit),
    True.intro⟩

theorem seat93_6733 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,11,13⟩) :
    Win n 20 (tr a (-2,11)) (tr a (5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,11)) (t:=(1,11)) (children:=[(-1,8),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5006 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5008 fit),
    True.intro⟩

theorem seat93_6735 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,11,13⟩) :
    Win n 20 (tr a (-3,11)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-3,11)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6042 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6044 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5180 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6045 fit),
    True.intro⟩

theorem seat93_6755 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,10,12⟩) :
    Win n 20 (tr a (-3,8)) (tr a (-5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-3,8)) (t:=(-4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1349 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6752 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1432 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6753 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6754 fit),
    True.intro⟩

theorem seat93_6760 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,13⟩) :
    Win n 20 (tr a (-4,9)) (tr a (-6,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-4,9)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4784 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1660 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4785 fit),
    True.intro⟩

theorem seat93_6774 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,11⟩) :
    Win n 20 (tr a (-3,8)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-2,9)) (t:=(3,11)) (children:=[(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_869 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1660 fit),
    True.intro⟩

theorem seat93_6801 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,12⟩) :
    Win n 20 (tr a (-5,8)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-5,8)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6775 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6776 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6800 fit),
    True.intro⟩

theorem seat93_6815 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,10,11⟩) :
    Win n 20 (tr a (-5,6)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-4,7)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4417 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4418 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6094 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6814 fit),
    True.intro⟩

theorem seat93_6837 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,10⟩) :
    Win n 20 (tr a (-7,6)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-7,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6816 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6817 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6836 fit),
    True.intro⟩

theorem seat93_6840 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,10⟩) :
    Win n 20 (tr a (-7,6)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-7,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6816 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6817 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6836 fit),
    True.intro⟩

theorem seat93_6920 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,10⟩) :
    Win n 20 (tr a (-9,6)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=19) (u:=(-9,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6841 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6842 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6919 fit),
    True.intro⟩

theorem seat93_6942 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,10⟩) :
    Win n 20 (tr a (-7,4)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-7,4)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4424 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4429 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4505 fit),
    True.intro⟩

theorem seat93_6945 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 20 (tr a (-3,6)) (tr a (5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,7)) (t:=(5,10)) (children:=[(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4414 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_943 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4417 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4418 fit),
    True.intro⟩

theorem seat93_6952 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,10⟩) :
    Win n 20 (tr a (-8,3)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-7,4)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4424 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4429 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4505 fit),
    True.intro⟩

theorem seat93_7000 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,9⟩) :
    Win n 20 (tr a (-9,4)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=19) (u:=(-9,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4507 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4508 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4562 fit),
    True.intro⟩

theorem seat93_7002 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,8⟩) :
    Win n 20 (tr a (-9,4)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=19) (u:=(-9,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4507 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4508 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4562 fit),
    True.intro⟩

theorem seat93_7122 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,8⟩) :
    Win n 20 (tr a (-11,4)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=19) (u:=(-11,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7033 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7053 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7121 fit),
    True.intro⟩

theorem seat93_7128 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,8⟩) :
    Win n 20 (tr a (-11,4)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=19) (u:=(-11,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7033 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7053 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7121 fit),
    True.intro⟩

theorem seat93_7176 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,5,8⟩) :
    Win n 20 (tr a (-13,4)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=19) (u:=(-13,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7129 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7130 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_7175 fit),
    True.intro⟩

theorem seat93_7199 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,12⟩) :
    Win n 20 (tr a (0,6)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(0,7)) (t:=(2,10)) (children:=[(-1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1434 fit),
    True.intro⟩

theorem seat93_7219 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 20 (tr a (-2,6)) (tr a (-4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,7)) (t:=(-4,10)) (children:=[(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1434 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2600 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2604 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2605 fit),
    True.intro⟩

theorem seat93_7222 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,10,12⟩) :
    Win n 20 (tr a (-1,6)) (tr a (-3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(0,7)) (t:=(-3,10)) (children:=[(-1,9),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_659 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2227 fit),
    True.intro⟩

theorem seat93_7226 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,11⟩) :
    Win n 20 (tr a (-1,7)) (tr a (-3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-1,7)) (t:=(-2,10)) (children:=[(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7225 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_673 fit),
    True.intro⟩

theorem seat93_7228 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 20 (tr a (-1,7)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,8)) (t:=(1,11)) (children:=[(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2293 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_866 fit),
    True.intro⟩

theorem seat93_7232 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,12⟩) :
    Win n 20 (tr a (0,6)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(0,7)) (t:=(4,10)) (children:=[(-1,9),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1339 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_665 fit),
    True.intro⟩

theorem seat93_7272 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 20 (tr a (-2,7)) (tr a (-4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,7)) (t:=(-3,10)) (children:=[(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7266 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7225 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7270 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7271 fit),
    True.intro⟩

theorem seat93_7277 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,11⟩) :
    Win n 20 (tr a (-3,7)) (tr a (-5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-3,7)) (t:=(-4,10)) (children:=[(-1,8),(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7225 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_673 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7270 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7275 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7276 fit),
    True.intro⟩

theorem seat93_7297 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 20 (tr a (-3,9)) (tr a (-3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-3,9)) (t:=(-2,10)) (children:=[(-1,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7294 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7295 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7296 fit),
    True.intro⟩

theorem seat93_7298 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 20 (tr a (-3,9)) (tr a (-3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-3,9)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_869 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1671 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2215 fit),
    True.intro⟩

theorem seat93_7303 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,10,12⟩) :
    Win n 20 (tr a (-3,8)) (tr a (-4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-3,8)) (t:=(-3,10)) (children:=[(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7300 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7264 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7301 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7302 fit),
    True.intro⟩

theorem seat93_7308 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,13⟩) :
    Win n 20 (tr a (-4,9)) (tr a (-5,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-4,9)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4784 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1660 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4785 fit),
    True.intro⟩

theorem seat93_7320 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 20 (tr a (-2,10)) (tr a (1,13)) (tr a (0,10)) := by
  apply checkedMove91 (k:=19) (u:=(-2,10)) (t:=(1,12)) (children:=[(0,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2975 fit),
    True.intro⟩

theorem seat93_7327 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 20 (tr a (-3,6)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,7)) (t:=(3,10)) (children:=[(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3696 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_676 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_681 fit),
    True.intro⟩

theorem seat93_7335 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,11⟩) :
    Win n 20 (tr a (-5,7)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-5,7)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6094 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6095 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6152 fit),
    True.intro⟩

theorem seat93_7349 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 20 (tr a (-2,7)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,7)) (t:=(3,10)) (children:=[(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3696 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_676 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_681 fit),
    True.intro⟩

theorem seat93_7370 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,10⟩) :
    Win n 20 (tr a (-1,4)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-1,4)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7366 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7367 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7369 fit),
    True.intro⟩

theorem seat93_7390 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,10⟩) :
    Win n 20 (tr a (-3,4)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-3,4)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7384 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7388 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7389 fit),
    True.intro⟩

theorem seat93_7396 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,10⟩) :
    Win n 20 (tr a (-3,4)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-3,4)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7384 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7388 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7389 fit),
    True.intro⟩

theorem seat93_7404 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,10⟩) :
    Win n 20 (tr a (-5,4)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-5,4)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_446 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7402 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7403 fit),
    True.intro⟩

theorem seat93_7419 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 20 (tr a (-3,6)) (tr a (-5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(-2,7)) (t:=(-5,10)) (children:=[(-1,9),(0,8),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2227 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4159 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4163 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4164 fit),
    True.intro⟩

theorem seat93_7434 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,10⟩) :
    Win n 20 (tr a (-5,4)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-5,4)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_446 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7402 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7403 fit),
    True.intro⟩

theorem seat93_7437 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,10,12⟩) :
    Win n 20 (tr a (-1,6)) (tr a (5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(0,7)) (t:=(5,10)) (children:=[(-1,9),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4144 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3696 fit),
    True.intro⟩

theorem seat93_7443 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,10⟩) :
    Win n 20 (tr a (-7,4)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=19) (u:=(-7,4)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4424 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4429 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4505 fit),
    True.intro⟩

theorem seat93_7477 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,10,12⟩) :
    Win n 20 (tr a (0,7)) (tr a (6,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=19) (u:=(0,7)) (t:=(5,10)) (children:=[(-1,9),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4144 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3696 fit),
    True.intro⟩

#print axioms seat93_7477

end OMA.S_oeis_a225551.SolUpper93
