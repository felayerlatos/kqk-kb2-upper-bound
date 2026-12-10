import U92Receivers
import U93Rows0501
import U93Rows0701
import U93Rows0702

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_6559 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,2⟩) :
    Win n 8 (tr a (-8,0)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3971 fit),
    True.intro⟩

theorem seat93_6567 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,4⟩) :
    Win n 8 (tr a (-8,0)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,0)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3971 fit),
    True.intro⟩

theorem seat93_6791 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,6⟩) :
    Win n 8 (tr a (-8,6)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,6)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2135 fit),
    True.intro⟩

theorem seat93_6850 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,4⟩) :
    Win n 8 (tr a (-8,4)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_2392 fit),
    True.intro⟩

theorem seat93_6873 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,4⟩) :
    Win n 8 (tr a (-7,4)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-6,3)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2580 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2581 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat93_2582 fit),
    True.intro⟩

theorem seat93_6881 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,4⟩) :
    Win n 8 (tr a (-8,2)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_2568 fit),
    True.intro⟩

theorem seat93_6978 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,2⟩) :
    Win n 8 (tr a (-7,0)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(-6,0)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3967 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3968 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3969 fit),
    True.intro⟩

theorem seat93_7013 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,2⟩) :
    Win n 8 (tr a (-8,1)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=7) (u:=(-8,1)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat93_3986 fit),
    True.intro⟩

theorem seat93_7359 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,5⟩) :
    Win n 8 (tr a (-4,4)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-4,4)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1076 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_283 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1088 fit),
    True.intro⟩

#print axioms seat93_7359

end OMA.S_oeis_a225551.SolUpper93
