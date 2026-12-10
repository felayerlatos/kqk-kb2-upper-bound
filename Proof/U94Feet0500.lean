import U93Table
import U94Feet0300
import U94Feet0400

namespace OMA.S_oeis_a225551.SolUpper94
open KnightRun StraightTurn SolLower45 SolUpper91 SolUpper92 SolUpper93
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

theorem seat94_1 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,6⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-4,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-4,6)) (children:=[(-1,0),(-1,1),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1355 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat94_0 fit),
    link91 (d:=0) (m:=true) (c:=⟨-2,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1916 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_256 fit),
    True.intro⟩

theorem seat94_2 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,6⟩) :
    Win n 5 (tr a (-1,4)) (tr a (2,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(2,6)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1362 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1363 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_210 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_213 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1925 fit),
    True.intro⟩

theorem seat94_28 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-5,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-5,5)) (children:=[(-1,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat94_24 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat94_26 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat94_27 fit),
    True.intro⟩

#print axioms seat94_28

end OMA.S_oeis_a225551.SolUpper94
