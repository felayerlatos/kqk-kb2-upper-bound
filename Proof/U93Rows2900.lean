import U92Receivers
import U93Rows2100
import U93Rows2300
import U93Rows2400
import U93Rows2600
import U93Rows2700
import U93Rows2800

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_650 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,9,12⟩) :
    Win n 29 (tr a (-5,4)) (tr a (2,12)) (tr a (0,9)) := by
  apply checkedMove91 (k:=28) (u:=(-5,4)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(0,8),(0,10),(1,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_474 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_552 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_559 fit),
    link91 (d:=0) (m:=false) (c:=⟨-14,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_602 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_646 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_649 fit),
    True.intro⟩

theorem seat93_4124 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,10,12⟩) :
    Win n 29 (tr a (-4,4)) (tr a (3,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=28) (u:=(-4,4)) (t:=(3,11)) (children:=[(-1,9),(-1,10),(0,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4107 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4123 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_474 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_602 fit),
    True.intro⟩

theorem seat93_4319 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,9,12⟩) :
    Win n 29 (tr a (-6,4)) (tr a (1,12)) (tr a (0,10)) := by
  apply checkedMove91 (k:=28) (u:=(-6,4)) (t:=(2,11)) (children:=[(-1,9),(-1,10),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4316 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4317 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4318 fit),
    True.intro⟩

theorem seat93_6081 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,15,15⟩) :
    Win n 29 (tr a (-2,6)) (tr a (4,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=28) (u:=(-1,7)) (t:=(4,13)) (children:=[(-1,11),(-1,12),(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4569 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,16,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6070 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6071 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6072 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6080 fit),
    True.intro⟩

theorem seat93_6259 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,13,15⟩) :
    Win n 29 (tr a (-4,6)) (tr a (2,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=28) (u:=(-3,7)) (t:=(2,13)) (children:=[(-1,11),(-1,12),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6072 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6080 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6258 fit),
    True.intro⟩

theorem seat93_6673 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-18,11,13⟩) :
    Win n 29 (tr a (-5,4)) (tr a (3,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=28) (u:=(-5,4)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6671 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-17,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4307 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6672 fit),
    True.intro⟩

theorem seat93_6773 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,15,15⟩) :
    Win n 29 (tr a (-1,6)) (tr a (5,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=28) (u:=(0,7)) (t:=(5,13)) (children:=[(-1,11),(-1,12),(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,14,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6693 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-16,16,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6750 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4569 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6071 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6772 fit),
    True.intro⟩

theorem seat93_6805 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,13,15⟩) :
    Win n 29 (tr a (-3,6)) (tr a (3,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=28) (u:=(-2,7)) (t:=(3,13)) (children:=[(-1,11),(-1,12),(0,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6071 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6772 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6072 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,12,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6804 fit),
    True.intro⟩

theorem seat93_7182 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-18,11,13⟩) :
    Win n 29 (tr a (-7,4)) (tr a (1,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=28) (u:=(-7,4)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6927 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-17,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6935 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7181 fit),
    True.intro⟩

theorem seat93_7324 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,15,15⟩) :
    Win n 29 (tr a (-1,6)) (tr a (4,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=28) (u:=(0,7)) (t:=(4,13)) (children:=[(-1,11),(-1,12),(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-13,14,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7281 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-16,16,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_7282 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7291 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7292 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_7323 fit),
    True.intro⟩

theorem seat93_7338 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,13,15⟩) :
    Win n 29 (tr a (-3,6)) (tr a (2,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=28) (u:=(-2,7)) (t:=(2,13)) (children:=[(-1,11),(-1,12),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7292 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_7323 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7337 fit),
    True.intro⟩

theorem seat93_7446 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-18,11,13⟩) :
    Win n 29 (tr a (-4,4)) (tr a (3,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=28) (u:=(-4,4)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7406 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-17,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7426 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7445 fit),
    True.intro⟩

theorem seat93_7449 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,15,15⟩) :
    Win n 29 (tr a (0,6)) (tr a (5,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=28) (u:=(0,7)) (t:=(5,13)) (children:=[(-1,11),(-1,12),(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-14,14,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6693 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-16,16,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6750 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4569 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6071 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6772 fit),
    True.intro⟩

theorem seat93_7455 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,13,15⟩) :
    Win n 29 (tr a (-2,6)) (tr a (3,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=28) (u:=(-1,7)) (t:=(3,13)) (children:=[(-1,11),(-1,12),(0,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7291 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_7450 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7292 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,12,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_7454 fit),
    True.intro⟩

theorem seat93_7485 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-18,11,13⟩) :
    Win n 29 (tr a (-6,4)) (tr a (1,13)) (tr a (0,11)) := by
  apply checkedMove91 (k:=28) (u:=(-6,4)) (t:=(2,12)) (children:=[(-1,10),(-1,11),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7467 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-17,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7473 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7484 fit),
    True.intro⟩

#print axioms seat93_7485

end OMA.S_oeis_a225551.SolUpper93
