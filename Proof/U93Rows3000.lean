import U92Receivers
import U93Rows2700
import U93Rows2900

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_6260 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-18,14,15⟩) :
    Win n 30 (tr a (-4,5)) (tr a (3,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=29) (u:=(-3,6)) (t:=(3,13)) (children:=[(-1,11),(-1,12),(0,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4568 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-17,15,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6081 fit),
    link91 (d:=0) (m:=false) (c:=⟨-16,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6082 fit),
    link91 (d:=1) (m:=false) (c:=⟨-17,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6259 fit),
    True.intro⟩

theorem seat93_6806 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-18,14,15⟩) :
    Win n 30 (tr a (-3,5)) (tr a (4,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=29) (u:=(-2,6)) (t:=(4,13)) (children:=[(-1,11),(-1,12),(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6675 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-17,15,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6773 fit),
    link91 (d:=0) (m:=false) (c:=⟨-16,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4568 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6082 fit),
    link91 (d:=1) (m:=false) (c:=⟨-17,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6805 fit),
    True.intro⟩

theorem seat93_6925 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-18,12,15⟩) :
    Win n 30 (tr a (-5,5)) (tr a (2,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=29) (u:=(-4,6)) (t:=(2,13)) (children:=[(-1,11),(-1,12),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6082 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-17,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6805 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6924 fit),
    True.intro⟩

theorem seat93_7339 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-18,14,15⟩) :
    Win n 30 (tr a (-3,5)) (tr a (3,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=29) (u:=(-2,6)) (t:=(3,13)) (children:=[(-1,11),(-1,12),(0,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7259 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-17,15,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_7324 fit),
    link91 (d:=0) (m:=false) (c:=⟨-16,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7331 fit),
    link91 (d:=1) (m:=false) (c:=⟨-17,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_7338 fit),
    True.intro⟩

theorem seat93_7456 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-18,14,15⟩) :
    Win n 30 (tr a (-2,5)) (tr a (4,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=29) (u:=(-1,6)) (t:=(4,13)) (children:=[(-1,11),(-1,12),(0,11),(1,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,13,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7448 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-17,15,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_7449 fit),
    link91 (d:=0) (m:=false) (c:=⟨-16,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7259 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7331 fit),
    link91 (d:=1) (m:=false) (c:=⟨-17,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_7455 fit),
    True.intro⟩

theorem seat93_7465 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-18,12,15⟩) :
    Win n 30 (tr a (-4,5)) (tr a (2,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=29) (u:=(-3,6)) (t:=(2,13)) (children:=[(-1,11),(-1,12),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7331 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-17,13,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_7455 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7464 fit),
    True.intro⟩

#print axioms seat93_7465

end OMA.S_oeis_a225551.SolUpper93
