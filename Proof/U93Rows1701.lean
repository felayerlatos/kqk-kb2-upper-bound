import U92Receivers
import U93Rows1300
import U93Rows1301
import U93Rows1303
import U93Rows1400
import U93Rows1401
import U93Rows1402
import U93Rows1403
import U93Rows1500
import U93Rows1501
import U93Rows1502
import U93Rows1600
import U93Rows1601
import U93Rows1602

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_4541 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,8⟩) :
    Win n 17 (tr a (-8,3)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-8,3)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4517 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4518 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4540 fit),
    True.intro⟩

theorem seat93_4561 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,8⟩) :
    Win n 17 (tr a (-9,3)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(-9,3)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4551 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4552 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4553 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4560 fit),
    True.intro⟩

theorem seat93_4573 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,12⟩) :
    Win n 17 (tr a (-2,9)) (tr a (2,12)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_868 fit),
    True.intro⟩

theorem seat93_4579 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,12⟩) :
    Win n 17 (tr a (-4,9)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-4,9)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1653 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1655 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1656 fit),
    True.intro⟩

theorem seat93_4583 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,13⟩) :
    Win n 17 (tr a (-5,9)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-5,9)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2285 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4581 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4582 fit),
    True.intro⟩

theorem seat93_4586 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,13⟩) :
    Win n 17 (tr a (-6,9)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-6,9)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1828 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1833 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2212 fit),
    True.intro⟩

theorem seat93_4668 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,6,13⟩) :
    Win n 17 (tr a (-8,9)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-8,9)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4619 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4620 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4667 fit),
    True.intro⟩

theorem seat93_4679 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 17 (tr a (-3,10)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-3,10)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3111 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3119 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3146 fit),
    True.intro⟩

theorem seat93_4680 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 17 (tr a (-3,10)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_868 fit),
    True.intro⟩

theorem seat93_4772 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,13⟩) :
    Win n 17 (tr a (-4,10)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-3,9)) (t:=(1,10)) (children:=[(-1,6),(-1,7),(0,6),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4681 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2233 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4771 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_868 fit),
    True.intro⟩

theorem seat93_4784 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 17 (tr a (-3,9)) (tr a (2,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-3,9)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1672 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1673 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1763 fit),
    True.intro⟩

theorem seat93_4830 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,12,13⟩) :
    Win n 17 (tr a (0,10)) (tr a (4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(0,10)) (t:=(0,9)) (children:=[(-1,6),(-1,7),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4827 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4829 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4827 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4829 fit),
    True.intro⟩

theorem seat93_4831 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,10⟩) :
    Win n 17 (tr a (0,10)) (tr a (4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(0,10)) (t:=(0,9)) (children:=[(-1,7),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4829 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4829 fit),
    True.intro⟩

theorem seat93_4836 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,13⟩) :
    Win n 17 (tr a (-1,10)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4834 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2837 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4835 fit),
    True.intro⟩

theorem seat93_4841 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,10⟩) :
    Win n 17 (tr a (-2,10)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(2,9)) (children:=[(-1,7),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4839 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4840 fit),
    True.intro⟩

theorem seat93_4843 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,12,13⟩) :
    Win n 17 (tr a (0,10)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(0,10)) (t:=(0,9)) (children:=[(-1,6),(-1,7),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4827 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4829 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4827 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4829 fit),
    True.intro⟩

theorem seat93_4844 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,10⟩) :
    Win n 17 (tr a (0,10)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(0,10)) (t:=(0,9)) (children:=[(-1,7),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4829 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4829 fit),
    True.intro⟩

theorem seat93_4995 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,12,13⟩) :
    Win n 17 (tr a (0,10)) (tr a (2,11)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(0,10)) (t:=(0,9)) (children:=[(-1,6),(-1,7),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4827 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4829 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4827 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4829 fit),
    True.intro⟩

theorem seat93_5004 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,13⟩) :
    Win n 17 (tr a (0,10)) (tr a (2,6)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(0,9)) (t:=(2,6)) (children:=[(-1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5003 fit),
    True.intro⟩

theorem seat93_5007 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,11⟩) :
    Win n 17 (tr a (0,10)) (tr a (2,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(0,10)) (t:=(0,9)) (children:=[(-1,7),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4829 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4829 fit),
    True.intro⟩

theorem seat93_5110 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 17 (tr a (-1,11)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(3,8)) (children:=[(-1,5),(-1,6),(-1,7),(0,7),(1,5),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5070 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5071 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5072 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3158 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5108 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5109 fit),
    True.intro⟩

theorem seat93_5111 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 17 (tr a (-1,11)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5071 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5072 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3157 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5109 fit),
    True.intro⟩

theorem seat93_5141 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 17 (tr a (-3,11)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-2,10)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5136 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2842 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5140 fit),
    True.intro⟩

theorem seat93_5173 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 17 (tr a (-3,11)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-2,10)) (t:=(3,8)) (children:=[(-1,5),(-1,6),(-1,7),(0,7),(1,5),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5144 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3035 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3043 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3119 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5172 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3114 fit),
    True.intro⟩

theorem seat93_5174 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 17 (tr a (-3,11)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-2,10)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3035 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3043 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3111 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3114 fit),
    True.intro⟩

theorem seat93_5178 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,9,13⟩) :
    Win n 17 (tr a (-5,11)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-4,10)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5172 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3114 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5177 fit),
    True.intro⟩

theorem seat93_5181 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,13⟩) :
    Win n 17 (tr a (-1,10)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(2,8)) (children:=[(-1,7),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2837 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2842 fit),
    True.intro⟩

theorem seat93_5188 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 17 (tr a (0,11)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(3,8)) (children:=[(-1,5),(-1,6),(-1,7),(0,7),(1,5),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5070 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5071 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5072 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3158 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5108 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5109 fit),
    True.intro⟩

theorem seat93_5189 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 17 (tr a (0,11)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5071 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5072 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3157 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5109 fit),
    True.intro⟩

theorem seat93_5193 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,13⟩) :
    Win n 17 (tr a (-2,11)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5190 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5191 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5192 fit),
    True.intro⟩

theorem seat93_5196 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 17 (tr a (-2,11)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(3,8)) (children:=[(-1,5),(-1,6),(-1,7),(0,7),(1,5),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5070 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5071 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5072 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3158 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5108 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5109 fit),
    True.intro⟩

theorem seat93_5197 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 17 (tr a (-2,11)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5071 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5072 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3157 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5109 fit),
    True.intro⟩

theorem seat93_5199 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 17 (tr a (-4,11)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-3,10)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5108 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5109 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5198 fit),
    True.intro⟩

theorem seat93_5203 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 17 (tr a (-2,10)) (tr a (2,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-2,10)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3157 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3158 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3163 fit),
    True.intro⟩

theorem seat93_5204 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 17 (tr a (-2,10)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_868 fit),
    True.intro⟩

theorem seat93_5205 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 17 (tr a (-3,10)) (tr a (1,10)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-3,10)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3173 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3174 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3175 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3176 fit),
    True.intro⟩

theorem seat93_5346 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,7,15⟩) :
    Win n 17 (tr a (-5,10)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-5,10)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5343 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5344 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3445 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5345 fit),
    True.intro⟩

theorem seat93_5487 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,7,15⟩) :
    Win n 17 (tr a (-4,11)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(-4,11)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5453 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5478 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5486 fit),
    True.intro⟩

theorem seat93_5491 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,13⟩) :
    Win n 17 (tr a (-4,11)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-3,10)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5488 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5489 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3140 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5490 fit),
    True.intro⟩

theorem seat93_5541 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,13⟩) :
    Win n 17 (tr a (-4,11)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-3,10)) (t:=(3,8)) (children:=[(-1,5),(-1,6),(-1,7),(0,7),(1,5),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5508 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3173 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3174 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3180 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5540 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3176 fit),
    True.intro⟩

theorem seat93_5542 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,13⟩) :
    Win n 17 (tr a (-4,11)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-3,10)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3173 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3174 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3175 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3176 fit),
    True.intro⟩

theorem seat93_5572 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,8,13⟩) :
    Win n 17 (tr a (-6,11)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-5,10)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5540 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3176 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5571 fit),
    True.intro⟩

theorem seat93_5579 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,7,13⟩) :
    Win n 17 (tr a (-7,11)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-6,10)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5574 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5575 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5578 fit),
    True.intro⟩

theorem seat93_5647 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,7,15⟩) :
    Win n 17 (tr a (-6,10)) (tr a (1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-6,10)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5630 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5631 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5645 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5646 fit),
    True.intro⟩

theorem seat93_5713 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,7,15⟩) :
    Win n 17 (tr a (-6,11)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(-6,11)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5690 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5691 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5712 fit),
    True.intro⟩

theorem seat93_5714 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,7,15⟩) :
    Win n 17 (tr a (-6,11)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-5,10)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5343 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5344 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3445 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5345 fit),
    True.intro⟩

theorem seat93_5746 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,7,15⟩) :
    Win n 17 (tr a (-5,10)) (tr a (4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-5,10)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5343 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5344 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3445 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5345 fit),
    True.intro⟩

theorem seat93_5747 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,13⟩) :
    Win n 17 (tr a (-5,10)) (tr a (4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-5,10)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3263 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3264 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3337 fit),
    True.intro⟩

theorem seat93_5748 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,13⟩) :
    Win n 17 (tr a (-7,10)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-6,9)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1828 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1833 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2212 fit),
    True.intro⟩

theorem seat93_5837 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,7,15⟩) :
    Win n 17 (tr a (-8,11)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(-8,11)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5787 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5793 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5836 fit),
    True.intro⟩

theorem seat93_5843 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,7,15⟩) :
    Win n 17 (tr a (-8,11)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-7,10)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5838 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5841 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3556 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5842 fit),
    True.intro⟩

theorem seat93_5943 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,5,15⟩) :
    Win n 17 (tr a (-10,11)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(-10,11)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5844 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,6,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5856 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,4,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5942 fit),
    True.intro⟩

theorem seat93_6031 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,11,13⟩) :
    Win n 17 (tr a (0,10)) (tr a (5,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(0,10)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6028 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6029 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3151 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6030 fit),
    True.intro⟩

theorem seat93_6032 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,12,13⟩) :
    Win n 17 (tr a (0,10)) (tr a (5,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(0,10)) (t:=(0,9)) (children:=[(-1,6),(-1,7),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4827 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4829 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4827 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4829 fit),
    True.intro⟩

theorem seat93_6033 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,10⟩) :
    Win n 17 (tr a (0,10)) (tr a (5,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(0,10)) (t:=(0,9)) (children:=[(-1,7),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4829 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4829 fit),
    True.intro⟩

theorem seat93_6035 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 17 (tr a (-1,10)) (tr a (4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(4,9)) (children:=[(-1,7),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3116 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3117 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1653 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1655 fit),
    True.intro⟩

theorem seat93_6037 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 17 (tr a (-1,10)) (tr a (4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5071 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5072 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3157 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5109 fit),
    True.intro⟩

theorem seat93_6039 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,13⟩) :
    Win n 17 (tr a (-1,10)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(2,8)) (children:=[(-1,7),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2837 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2842 fit),
    True.intro⟩

theorem seat93_6056 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,10⟩) :
    Win n 17 (tr a (-3,10)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(2,9)) (children:=[(-1,7),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4839 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4840 fit),
    True.intro⟩

theorem seat93_6094 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,11⟩) :
    Win n 17 (tr a (-4,7)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-4,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1452 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1453 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_534 fit),
    True.intro⟩

theorem seat93_6099 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,11⟩) :
    Win n 17 (tr a (-6,7)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-6,7)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3733 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3757 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3772 fit),
    True.intro⟩

theorem seat93_6150 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,11⟩) :
    Win n 17 (tr a (-8,7)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-8,7)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6100 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6101 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6149 fit),
    True.intro⟩

theorem seat93_6154 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,11⟩) :
    Win n 17 (tr a (-6,7)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-6,7)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3733 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3757 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3772 fit),
    True.intro⟩

theorem seat93_6159 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,6,11⟩) :
    Win n 17 (tr a (-8,7)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-8,7)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6100 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6101 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6149 fit),
    True.intro⟩

theorem seat93_6252 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,5,11⟩) :
    Win n 17 (tr a (-10,7)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(-10,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6160 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6161 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6251 fit),
    True.intro⟩

theorem seat93_6274 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 17 (tr a (-2,9)) (tr a (5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(1,10)) (children:=[(-1,7),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_858 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1561 fit),
    True.intro⟩

theorem seat93_6275 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 17 (tr a (-2,9)) (tr a (5,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_868 fit),
    True.intro⟩

theorem seat93_6276 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,9⟩) :
    Win n 17 (tr a (-2,9)) (tr a (4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(2,9)) (children:=[(-1,7),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4839 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4840 fit),
    True.intro⟩

theorem seat93_6283 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 17 (tr a (-2,8)) (tr a (4,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,8)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_515 fit),
    True.intro⟩

theorem seat93_6302 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,9⟩) :
    Win n 17 (tr a (-8,5)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-8,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3803 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3804 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3890 fit),
    True.intro⟩

theorem seat93_6423 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,9⟩) :
    Win n 17 (tr a (-10,5)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(-10,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6331 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6332 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6422 fit),
    True.intro⟩

theorem seat93_6485 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,4,9⟩) :
    Win n 17 (tr a (-12,5)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=16) (u:=(-12,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6460 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6461 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6484 fit),
    True.intro⟩

theorem seat93_6495 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,9⟩) :
    Win n 17 (tr a (-10,5)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(-10,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6331 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6332 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6422 fit),
    True.intro⟩

theorem seat93_6500 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,4,9⟩) :
    Win n 17 (tr a (-12,5)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=16) (u:=(-12,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6460 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6461 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6484 fit),
    True.intro⟩

theorem seat93_6601 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,3,8⟩) :
    Win n 17 (tr a (-14,5)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=16) (u:=(-13,4)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6524 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6589 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_6600 fit),
    True.intro⟩

theorem seat93_6611 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,9⟩) :
    Win n 17 (tr a (-4,4)) (tr a (4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-4,4)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_439 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_641 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_440 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_610 fit),
    True.intro⟩

theorem seat93_6619 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,11⟩) :
    Win n 17 (tr a (-1,6)) (tr a (6,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,7)) (t:=(6,9)) (children:=[(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_72 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6618 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_93 fit),
    True.intro⟩

theorem seat93_6662 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,10⟩) :
    Win n 17 (tr a (-1,4)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-1,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6652 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6661 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_425 fit),
    True.intro⟩

theorem seat93_6664 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 17 (tr a (-3,4)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-3,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_155 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_156 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_157 fit),
    True.intro⟩

theorem seat93_6752 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 17 (tr a (-2,8)) (tr a (-3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,8)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_515 fit),
    True.intro⟩

theorem seat93_6775 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 17 (tr a (-4,8)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-4,8)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1335 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_291 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_934 fit),
    True.intro⟩

theorem seat93_6780 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,12⟩) :
    Win n 17 (tr a (-6,8)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-6,8)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2636 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2670 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2712 fit),
    True.intro⟩

theorem seat93_6798 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,6,12⟩) :
    Win n 17 (tr a (-8,8)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-8,8)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6781 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6782 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6797 fit),
    True.intro⟩

theorem seat93_6816 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,10⟩) :
    Win n 17 (tr a (-6,6)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-6,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4267 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4268 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4283 fit),
    True.intro⟩

theorem seat93_6821 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,10⟩) :
    Win n 17 (tr a (-8,6)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-8,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4288 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4289 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4300 fit),
    True.intro⟩

theorem seat93_6834 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,9⟩) :
    Win n 17 (tr a (-10,6)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(-9,5)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6822 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6823 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6833 fit),
    True.intro⟩

theorem seat93_6841 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,10⟩) :
    Win n 17 (tr a (-8,6)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-8,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4288 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4289 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4300 fit),
    True.intro⟩

theorem seat93_6896 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,5,10⟩) :
    Win n 17 (tr a (-10,6)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(-10,6)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6856 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6857 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6895 fit),
    True.intro⟩

theorem seat93_6917 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,4,10⟩) :
    Win n 17 (tr a (-12,6)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=16) (u:=(-12,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6907 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6908 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6916 fit),
    True.intro⟩

theorem seat93_6951 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 17 (tr a (-8,3)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-8,3)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4517 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4518 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4540 fit),
    True.intro⟩

theorem seat93_6959 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,7⟩) :
    Win n 17 (tr a (-8,3)) (tr a (4,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-8,3)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4517 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4518 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4540 fit),
    True.intro⟩

theorem seat93_6965 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,7⟩) :
    Win n 17 (tr a (-8,2)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=16) (u:=(-8,2)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6962 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6963 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6964 fit),
    True.intro⟩

theorem seat93_6994 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,7⟩) :
    Win n 17 (tr a (-10,2)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(-9,1)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6966 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6967 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6993 fit),
    True.intro⟩

theorem seat93_7033 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,8⟩) :
    Win n 17 (tr a (-10,4)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(-10,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7003 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7004 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7032 fit),
    True.intro⟩

theorem seat93_7037 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,8⟩) :
    Win n 17 (tr a (-10,4)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(-10,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7003 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7004 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7032 fit),
    True.intro⟩

theorem seat93_7051 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,4,8⟩) :
    Win n 17 (tr a (-12,4)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=16) (u:=(-12,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7040 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7041 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7050 fit),
    True.intro⟩

theorem seat93_7057 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,4,8⟩) :
    Win n 17 (tr a (-12,4)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=16) (u:=(-12,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7040 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7041 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7050 fit),
    True.intro⟩

theorem seat93_7119 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,3,5⟩) :
    Win n 17 (tr a (-14,4)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=16) (u:=(-13,3)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7077 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7114 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7118 fit),
    True.intro⟩

theorem seat93_7129 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,4,8⟩) :
    Win n 17 (tr a (-12,4)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=16) (u:=(-12,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7040 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7041 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7050 fit),
    True.intro⟩

theorem seat93_7136 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,6⟩) :
    Win n 17 (tr a (-10,2)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(-10,2)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_7133 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_7134 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_7135 fit),
    True.intro⟩

theorem seat93_7172 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,6⟩) :
    Win n 17 (tr a (-12,2)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=16) (u:=(-12,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7152 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7153 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7171 fit),
    True.intro⟩

theorem seat93_7174 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,3,6⟩) :
    Win n 17 (tr a (-13,3)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=16) (u:=(-13,3)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7077 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7114 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7118 fit),
    True.intro⟩

theorem seat93_7194 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,10⟩) :
    Win n 17 (tr a (-1,5)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-1,5)) (t:=(0,9)) (children:=[(-1,7),(1,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4125 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4126 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_70 fit),
    True.intro⟩

theorem seat93_7212 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 17 (tr a (-1,6)) (tr a (-2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,7)) (t:=(-2,9)) (children:=[(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7210 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7211 fit),
    True.intro⟩

theorem seat93_7217 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,10⟩) :
    Win n 17 (tr a (-3,6)) (tr a (-4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-3,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_351 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_981 fit),
    True.intro⟩

theorem seat93_7225 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,10⟩) :
    Win n 17 (tr a (-2,7)) (tr a (-3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,7)) (t:=(-2,9)) (children:=[(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7210 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7211 fit),
    True.intro⟩

theorem seat93_7242 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,10⟩) :
    Win n 17 (tr a (-3,6)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-3,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_351 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_685 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_981 fit),
    True.intro⟩

theorem seat93_7263 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 17 (tr a (-4,8)) (tr a (-3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-4,8)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1335 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_291 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_934 fit),
    True.intro⟩

theorem seat93_7269 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,11⟩) :
    Win n 17 (tr a (-4,7)) (tr a (-4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-4,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1452 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1453 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_534 fit),
    True.intro⟩

theorem seat93_7294 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 17 (tr a (-2,9)) (tr a (-1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(1,10)) (children:=[(-1,7),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat92_858 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1561 fit),
    True.intro⟩

theorem seat93_7300 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,10⟩) :
    Win n 17 (tr a (-2,8)) (tr a (-2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=16) (u:=(-2,8)) (t:=(2,10)) (children:=[(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_515 fit),
    True.intro⟩

theorem seat93_7366 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,10⟩) :
    Win n 17 (tr a (0,4)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(0,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7364 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7365 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_540 fit),
    True.intro⟩

theorem seat93_7369 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,10⟩) :
    Win n 17 (tr a (-2,4)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-2,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4062 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7368 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_405 fit),
    True.intro⟩

theorem seat93_7384 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,10⟩) :
    Win n 17 (tr a (-2,4)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-2,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4062 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7368 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_405 fit),
    True.intro⟩

theorem seat93_7387 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,9⟩) :
    Win n 17 (tr a (-2,5)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-2,6)) (t:=(2,9)) (children:=[(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_653 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_654 fit),
    True.intro⟩

theorem seat93_7389 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,9⟩) :
    Win n 17 (tr a (-4,4)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-4,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_33 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_34 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_588 fit),
    True.intro⟩

theorem seat93_7403 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,9⟩) :
    Win n 17 (tr a (-6,4)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-6,4)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4340 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4343 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4370 fit),
    True.intro⟩

theorem seat93_7417 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,10⟩) :
    Win n 17 (tr a (-4,6)) (tr a (-5,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=16) (u:=(-4,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2313 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3698 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3721 fit),
    True.intro⟩

#print axioms seat93_7417

end OMA.S_oeis_a225551.SolUpper93
