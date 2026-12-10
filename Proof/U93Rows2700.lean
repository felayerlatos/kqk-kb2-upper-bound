import U92Receivers
import U93Rows1900
import U93Rows2100
import U93Rows2200
import U93Rows2300
import U93Rows2400
import U93Rows2500
import U93Rows2600

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_541 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,11⟩) :
    Win n 27 (tr a (-4,5)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=26) (u:=(-3,6)) (t:=(4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_497 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_537 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_538 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_539 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_540 fit),
    True.intro⟩

theorem seat93_649 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,5,11⟩) :
    Win n 27 (tr a (-6,4)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=26) (u:=(-5,5)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_593 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_647 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_648 fit),
    True.intro⟩

theorem seat93_3778 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,12,13⟩) :
    Win n 27 (tr a (-3,5)) (tr a (3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=26) (u:=(-2,6)) (t:=(3,12)) (children:=[(-1,10),(-1,11),(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2598 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3693 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3724 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3777 fit),
    True.intro⟩

theorem seat93_4026 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,8,12⟩) :
    Win n 27 (tr a (-6,4)) (tr a (1,12)) (tr a (0,9)) := by
  apply checkedMove91 (k:=26) (u:=(-6,4)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_559 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_602 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_646 fit),
    True.intro⟩

theorem seat93_4122 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,11⟩) :
    Win n 27 (tr a (-3,5)) (tr a (5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=26) (u:=(-2,6)) (t:=(5,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4109 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4121 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_497 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_538 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_566 fit),
    True.intro⟩

theorem seat93_4259 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,13,13⟩) :
    Win n 27 (tr a (-2,5)) (tr a (4,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=26) (u:=(-1,6)) (t:=(4,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4185 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,14,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4253 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2598 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3724 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4258 fit),
    True.intro⟩

theorem seat93_4306 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,11,13⟩) :
    Win n 27 (tr a (-4,5)) (tr a (2,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=26) (u:=(-3,6)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3724 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4258 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4305 fit),
    True.intro⟩

theorem seat93_4318 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,8,11⟩) :
    Win n 27 (tr a (-7,4)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=26) (u:=(-6,4)) (t:=(1,11)) (children:=[(-1,8),(-1,10),(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_559 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_602 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_646 fit),
    True.intro⟩

theorem seat93_4568 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,12,13⟩) :
    Win n 27 (tr a (-2,6)) (tr a (4,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=26) (u:=(-2,6)) (t:=(3,12)) (children:=[(-1,10),(-1,11),(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2598 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3693 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3724 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3777 fit),
    True.intro⟩

theorem seat93_5984 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,15,15⟩) :
    Win n 27 (tr a (-1,8)) (tr a (-6,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=26) (u:=(0,9)) (t:=(-6,13)) (children:=[(-1,11),(-1,12),(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4791 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,15,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5960 fit),
    link91 (d:=0) (m:=true) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5961 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5962 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5983 fit),
    True.intro⟩

theorem seat93_6069 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,15,15⟩) :
    Win n 27 (tr a (-1,8)) (tr a (4,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=26) (u:=(0,9)) (t:=(4,13)) (children:=[(-1,11),(-1,12),(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5988 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-15,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5989 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5990 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5991 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6068 fit),
    True.intro⟩

theorem seat93_6074 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,15,15⟩) :
    Win n 27 (tr a (0,8)) (tr a (4,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=26) (u:=(0,9)) (t:=(4,13)) (children:=[(-1,11),(-1,12),(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5988 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-15,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5989 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5990 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5991 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6068 fit),
    True.intro⟩

theorem seat93_6079 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,13,15⟩) :
    Win n 27 (tr a (-2,8)) (tr a (2,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=26) (u:=(-1,9)) (t:=(2,13)) (children:=[(-1,11),(-1,12),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6076 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6077 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6078 fit),
    True.intro⟩

theorem seat93_6082 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,11,13⟩) :
    Win n 27 (tr a (-3,6)) (tr a (3,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=26) (u:=(-3,6)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3724 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4258 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4305 fit),
    True.intro⟩

theorem seat93_6269 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,12,13⟩) :
    Win n 27 (tr a (-5,5)) (tr a (3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=26) (u:=(-4,6)) (t:=(3,12)) (children:=[(-1,10),(-1,11),(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6262 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6266 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6267 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6268 fit),
    True.intro⟩

theorem seat93_6675 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,13,13⟩) :
    Win n 27 (tr a (-1,6)) (tr a (5,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=26) (u:=(-1,6)) (t:=(4,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4185 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,14,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4253 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2598 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3724 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4258 fit),
    True.intro⟩

theorem seat93_6723 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,15,15⟩) :
    Win n 27 (tr a (-1,8)) (tr a (5,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=26) (u:=(0,9)) (t:=(5,13)) (children:=[(-1,11),(-1,12),(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6697 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6709 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6710 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6711 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6722 fit),
    True.intro⟩

theorem seat93_6749 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,15,15⟩) :
    Win n 27 (tr a (-1,8)) (tr a (-7,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=26) (u:=(0,9)) (t:=(-7,13)) (children:=[(-1,11),(-1,12),(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6726 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6727 fit),
    link91 (d:=0) (m:=true) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6728 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6729 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6748 fit),
    True.intro⟩

theorem seat93_6766 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,15,15⟩) :
    Win n 27 (tr a (-1,8)) (tr a (-5,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=26) (u:=(0,9)) (t:=(-5,13)) (children:=[(-1,11),(-1,12),(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6711 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6722 fit),
    link91 (d:=0) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6710 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6697 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6709 fit),
    True.intro⟩

theorem seat93_6771 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,13,15⟩) :
    Win n 27 (tr a (-1,8)) (tr a (3,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=26) (u:=(0,9)) (t:=(3,13)) (children:=[(-1,11),(-1,12),(0,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6767 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6768 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6076 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6770 fit),
    True.intro⟩

theorem seat93_6924 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,11,13⟩) :
    Win n 27 (tr a (-5,6)) (tr a (1,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=26) (u:=(-5,6)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6267 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6809 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6923 fit),
    True.intro⟩

theorem seat93_6933 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,13,13⟩) :
    Win n 27 (tr a (-4,5)) (tr a (4,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=26) (u:=(-3,6)) (t:=(4,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6929 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6932 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6262 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6267 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6809 fit),
    True.intro⟩

theorem seat93_6934 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,11,13⟩) :
    Win n 27 (tr a (-6,5)) (tr a (2,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=26) (u:=(-5,6)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6267 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6809 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6923 fit),
    True.intro⟩

theorem seat93_7250 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,12,13⟩) :
    Win n 27 (tr a (-2,5)) (tr a (3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=26) (u:=(-1,6)) (t:=(3,12)) (children:=[(-1,10),(-1,11),(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7239 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7240 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7244 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7249 fit),
    True.intro⟩

theorem seat93_7259 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,12,13⟩) :
    Win n 27 (tr a (-1,6)) (tr a (4,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=26) (u:=(-1,6)) (t:=(3,12)) (children:=[(-1,10),(-1,11),(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7239 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7240 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7244 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7249 fit),
    True.intro⟩

theorem seat93_7314 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,15,15⟩) :
    Win n 27 (tr a (-1,8)) (tr a (-4,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=26) (u:=(0,9)) (t:=(-4,13)) (children:=[(-1,11),(-1,12),(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5991 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6068 fit),
    link91 (d:=0) (m:=true) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5990 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5988 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5989 fit),
    True.intro⟩

theorem seat93_7322 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,13,15⟩) :
    Win n 27 (tr a (-1,8)) (tr a (2,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=26) (u:=(0,9)) (t:=(2,13)) (children:=[(-1,11),(-1,12),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7318 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_7319 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7321 fit),
    True.intro⟩

theorem seat93_7331 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,11,13⟩) :
    Win n 27 (tr a (-2,6)) (tr a (3,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=26) (u:=(-2,6)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7244 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7325 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7330 fit),
    True.intro⟩

theorem seat93_7346 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,12,13⟩) :
    Win n 27 (tr a (-4,5)) (tr a (3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=26) (u:=(-3,6)) (t:=(3,12)) (children:=[(-1,10),(-1,11),(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7341 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7343 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7344 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7345 fit),
    True.intro⟩

theorem seat93_7424 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,13,13⟩) :
    Win n 27 (tr a (-1,5)) (tr a (4,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=26) (u:=(0,6)) (t:=(4,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7422 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,15,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7423 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7239 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7244 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7325 fit),
    True.intro⟩

theorem seat93_7425 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,11,13⟩) :
    Win n 27 (tr a (-3,5)) (tr a (2,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=26) (u:=(-2,6)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7244 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7325 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7330 fit),
    True.intro⟩

theorem seat93_7448 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,13,13⟩) :
    Win n 27 (tr a (0,6)) (tr a (5,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=26) (u:=(0,6)) (t:=(4,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7422 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,15,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7423 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7239 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7244 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7325 fit),
    True.intro⟩

theorem seat93_7451 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,13,15⟩) :
    Win n 27 (tr a (0,8)) (tr a (3,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=26) (u:=(0,9)) (t:=(3,13)) (children:=[(-1,11),(-1,12),(0,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6767 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6768 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6076 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6770 fit),
    True.intro⟩

theorem seat93_7464 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,11,13⟩) :
    Win n 27 (tr a (-4,6)) (tr a (1,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=26) (u:=(-4,6)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7344 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7458 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7463 fit),
    True.intro⟩

theorem seat93_7471 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,13,13⟩) :
    Win n 27 (tr a (-3,5)) (tr a (4,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=26) (u:=(-2,6)) (t:=(4,12)) (children:=[(-1,10),(-1,11),(0,10),(1,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7469 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,14,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7470 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7341 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7344 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7458 fit),
    True.intro⟩

theorem seat93_7472 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,11,13⟩) :
    Win n 27 (tr a (-5,5)) (tr a (2,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=26) (u:=(-4,6)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7344 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7458 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7463 fit),
    True.intro⟩

#print axioms seat93_7472

end OMA.S_oeis_a225551.SolUpper93
