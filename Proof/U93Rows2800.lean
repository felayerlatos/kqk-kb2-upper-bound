import U92Receivers
import U93Rows2200
import U93Rows2300
import U93Rows2500
import U93Rows2600
import U93Rows2700

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_552 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,11⟩) :
    Win n 28 (tr a (-4,4)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=27) (u:=(-5,5)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_496 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_541 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_542 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_551 fit),
    True.intro⟩

theorem seat93_4025 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,11,13⟩) :
    Win n 28 (tr a (-5,4)) (tr a (2,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=27) (u:=(-4,5)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2597 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4024 fit),
    True.intro⟩

theorem seat93_4123 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,9,11⟩) :
    Win n 28 (tr a (-3,4)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=27) (u:=(-4,5)) (t:=(4,11)) (children:=[(-1,9),(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4108 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4122 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_496 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_542 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_578 fit),
    True.intro⟩

theorem seat93_4307 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,12,13⟩) :
    Win n 28 (tr a (-4,4)) (tr a (3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=27) (u:=(-3,5)) (t:=(3,12)) (children:=[(-1,10),(-1,11),(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4184 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4259 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2597 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4306 fit),
    True.intro⟩

theorem seat93_4317 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,11⟩) :
    Win n 28 (tr a (-5,4)) (tr a (3,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=27) (u:=(-5,5)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_496 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_541 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_542 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_551 fit),
    True.intro⟩

theorem seat93_4567 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,11,13⟩) :
    Win n 28 (tr a (-4,5)) (tr a (3,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=27) (u:=(-4,5)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2597 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4024 fit),
    True.intro⟩

theorem seat93_6070 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,16,15⟩) :
    Win n 28 (tr a (0,7)) (tr a (5,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=27) (u:=(0,8)) (t:=(5,13)) (children:=[(-1,11),(-1,12),(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4675 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-16,15,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5984 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5985 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5987 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,15,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6069 fit),
    True.intro⟩

theorem seat93_6080 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,14,15⟩) :
    Win n 28 (tr a (-2,7)) (tr a (3,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=27) (u:=(-1,8)) (t:=(3,13)) (children:=[(-1,11),(-1,12),(0,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6073 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,15,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6074 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6075 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6079 fit),
    True.intro⟩

theorem seat93_6609 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,11,13⟩) :
    Win n 28 (tr a (-6,5)) (tr a (1,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=27) (u:=(-6,5)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6261 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6269 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6608 fit),
    True.intro⟩

theorem seat93_6674 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,12,13⟩) :
    Win n 28 (tr a (-3,5)) (tr a (4,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=27) (u:=(-3,5)) (t:=(3,12)) (children:=[(-1,10),(-1,11),(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4184 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4259 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2597 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4306 fit),
    True.intro⟩

theorem seat93_6750 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,16,15⟩) :
    Win n 28 (tr a (-1,7)) (tr a (-6,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=27) (u:=(0,8)) (t:=(-6,13)) (children:=[(-1,11),(-1,12),(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6696 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-15,15,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6723 fit),
    link91 (d:=0) (m:=true) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6724 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6725 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,15,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6749 fit),
    True.intro⟩

theorem seat93_6772 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,14,15⟩) :
    Win n 28 (tr a (-1,7)) (tr a (4,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=27) (u:=(0,8)) (t:=(4,13)) (children:=[(-1,11),(-1,12),(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6765 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-15,15,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6766 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6073 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6075 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6771 fit),
    True.intro⟩

theorem seat93_6804 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,12,15⟩) :
    Win n 28 (tr a (-3,7)) (tr a (2,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=27) (u:=(-2,8)) (t:=(2,13)) (children:=[(-1,11),(-1,12),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6075 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6771 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6803 fit),
    True.intro⟩

theorem seat93_6935 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,12,13⟩) :
    Win n 28 (tr a (-6,4)) (tr a (3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=27) (u:=(-5,5)) (t:=(3,12)) (children:=[(-1,10),(-1,11),(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6928 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6933 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6261 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6934 fit),
    True.intro⟩

theorem seat93_7258 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,11,13⟩) :
    Win n 28 (tr a (-3,5)) (tr a (3,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=27) (u:=(-3,5)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7238 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7250 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7257 fit),
    True.intro⟩

theorem seat93_7282 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,16,15⟩) :
    Win n 28 (tr a (-1,7)) (tr a (-5,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=27) (u:=(0,8)) (t:=(-5,13)) (children:=[(-1,11),(-1,12),(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5987 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-15,15,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6069 fit),
    link91 (d:=0) (m:=true) (c:=⟨-14,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5985 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4675 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,15,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5984 fit),
    True.intro⟩

theorem seat93_7323 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,14,15⟩) :
    Win n 28 (tr a (-1,7)) (tr a (3,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=27) (u:=(0,8)) (t:=(3,13)) (children:=[(-1,11),(-1,12),(0,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7313 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-15,15,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_7314 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7315 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_7322 fit),
    True.intro⟩

theorem seat93_7356 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,11,13⟩) :
    Win n 28 (tr a (-5,5)) (tr a (1,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=27) (u:=(-5,5)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7340 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7346 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7355 fit),
    True.intro⟩

theorem seat93_7426 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,12,13⟩) :
    Win n 28 (tr a (-3,4)) (tr a (3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=27) (u:=(-2,5)) (t:=(3,12)) (children:=[(-1,10),(-1,11),(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7407 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7424 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7238 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7425 fit),
    True.intro⟩

theorem seat93_7447 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,12,13⟩) :
    Win n 28 (tr a (-2,5)) (tr a (4,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=27) (u:=(-2,5)) (t:=(3,12)) (children:=[(-1,10),(-1,11),(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7407 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7424 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7238 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7425 fit),
    True.intro⟩

theorem seat93_7450 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,14,15⟩) :
    Win n 28 (tr a (0,7)) (tr a (4,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=27) (u:=(0,8)) (t:=(4,13)) (children:=[(-1,11),(-1,12),(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6765 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-15,15,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6766 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6073 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6075 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6771 fit),
    True.intro⟩

theorem seat93_7454 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,12,15⟩) :
    Win n 28 (tr a (-2,7)) (tr a (2,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=27) (u:=(-1,8)) (t:=(2,13)) (children:=[(-1,11),(-1,12),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7315 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_7451 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7453 fit),
    True.intro⟩

theorem seat93_7473 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,12,13⟩) :
    Win n 28 (tr a (-5,4)) (tr a (3,12)) (tr a (0,11)) := by
  apply checkedMove91 (k:=27) (u:=(-4,5)) (t:=(3,12)) (children:=[(-1,10),(-1,11),(0,10),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7468 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7471 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7340 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7472 fit),
    True.intro⟩

#print axioms seat93_7473

end OMA.S_oeis_a225551.SolUpper93
