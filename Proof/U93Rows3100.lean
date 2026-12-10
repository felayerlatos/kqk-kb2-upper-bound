import U92Receivers
import U93Rows2800
import U93Rows3000

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_6610 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-19,13,15⟩) :
    Win n 31 (tr a (-6,4)) (tr a (2,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=30) (u:=(-5,5)) (t:=(2,13)) (children:=[(-1,11),(-1,12),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-17,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4567 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-18,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6260 fit),
    link91 (d:=1) (m:=false) (c:=⟨-17,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6609 fit),
    True.intro⟩

theorem seat93_6926 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-19,13,15⟩) :
    Win n 31 (tr a (-5,4)) (tr a (3,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=30) (u:=(-4,5)) (t:=(3,13)) (children:=[(-1,11),(-1,12),(0,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-17,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6674 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-18,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6806 fit),
    link91 (d:=0) (m:=false) (c:=⟨-17,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4567 fit),
    link91 (d:=1) (m:=false) (c:=⟨-18,12,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_6925 fit),
    True.intro⟩

theorem seat93_7357 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-19,13,15⟩) :
    Win n 31 (tr a (-5,4)) (tr a (2,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=30) (u:=(-4,5)) (t:=(2,13)) (children:=[(-1,11),(-1,12),(1,11)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-17,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7258 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-18,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_7339 fit),
    link91 (d:=1) (m:=false) (c:=⟨-17,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7356 fit),
    True.intro⟩

theorem seat93_7466 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-19,13,15⟩) :
    Win n 31 (tr a (-4,4)) (tr a (3,13)) (tr a (0,12)) := by
  apply checkedMove91 (k:=30) (u:=(-3,5)) (t:=(3,13)) (children:=[(-1,11),(-1,12),(0,11),(1,12)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-17,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7447 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-18,14,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_7456 fit),
    link91 (d:=0) (m:=false) (c:=⟨-17,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_7258 fit),
    link91 (d:=1) (m:=false) (c:=⟨-18,12,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_7465 fit),
    True.intro⟩

#print axioms seat93_7466

end OMA.S_oeis_a225551.SolUpper93
