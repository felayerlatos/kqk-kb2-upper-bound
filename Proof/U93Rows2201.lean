import U92Receivers
import U93Rows1801
import U93Rows1901
import U93Rows2001
import U93Rows2100
import U93Rows2101

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_7348 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,11,13⟩) :
    Win n 22 (tr a (-1,7)) (tr a (5,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(0,8)) (t:=(5,11)) (children:=[(-1,10),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2217 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,10,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1662 fit),
    True.intro⟩

theorem seat93_7354 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,11⟩) :
    Win n 22 (tr a (-7,5)) (tr a (1,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-7,5)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6294 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6299 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6489 fit),
    True.intro⟩

theorem seat93_7383 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,12⟩) :
    Win n 22 (tr a (-1,4)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(0,5)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7380 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,11,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7381 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7192 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7382 fit),
    True.intro⟩

theorem seat93_7392 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,12⟩) :
    Win n 22 (tr a (0,5)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(0,5)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7380 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,11,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7381 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7192 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7382 fit),
    True.intro⟩

theorem seat93_7400 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,12⟩) :
    Win n 22 (tr a (-3,4)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-2,5)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7397 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7398 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7231 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7399 fit),
    True.intro⟩

theorem seat93_7428 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,12⟩) :
    Win n 22 (tr a (-2,5)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-2,5)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7397 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7398 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7231 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7399 fit),
    True.intro⟩

theorem seat93_7442 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,10,12⟩) :
    Win n 22 (tr a (-5,4)) (tr a (3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-4,5)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7435 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7439 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7440 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7441 fit),
    True.intro⟩

theorem seat93_7459 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,13⟩) :
    Win n 22 (tr a (-2,7)) (tr a (4,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(-2,8)) (t:=(4,11)) (children:=[(-1,10),(0,9),(1,9),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4175 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6088 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6090 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6774 fit),
    True.intro⟩

theorem seat93_7475 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,10,12⟩) :
    Win n 22 (tr a (-4,5)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=21) (u:=(-4,5)) (t:=(3,10)) (children:=[(-1,8),(-1,9),(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7435 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7439 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7440 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7441 fit),
    True.intro⟩

theorem seat93_7478 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,12,13⟩) :
    Win n 22 (tr a (0,7)) (tr a (6,11)) (tr a (0,10)) := by
  apply checkedMove91 (k:=21) (u:=(0,8)) (t:=(6,11)) (children:=[(-1,10),(1,10)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4179 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4175 fit),
    True.intro⟩

#print axioms seat93_7478

end OMA.S_oeis_a225551.SolUpper93
