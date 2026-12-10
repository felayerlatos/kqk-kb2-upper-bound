import U93Table
import U94Feet0900
import U94Feet1100

namespace OMA.S_oeis_a225551.SolUpper94
open KnightRun StraightTurn SolLower45 SolUpper91 SolUpper92 SolUpper93
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

theorem seat94_12 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,8⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(0,6)) (t:=(-3,6)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_107 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat94_6 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat94_11 fit),
    True.intro⟩

theorem seat94_23 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,11⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-3,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(0,6)) (t:=(-3,3)) (children:=[(-1,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat94_18 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat94_22 fit),
    True.intro⟩

theorem seat94_39 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,12⟩) :
    Win n 12 (tr a (-2,7)) (tr a (-4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat94_36 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4735 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat94_37 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat94_38 fit),
    True.intro⟩

theorem seat94_59 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,12⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-4,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4734 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4735 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_4736 fit),
    True.intro⟩

#print axioms seat94_59

end OMA.S_oeis_a225551.SolUpper94
