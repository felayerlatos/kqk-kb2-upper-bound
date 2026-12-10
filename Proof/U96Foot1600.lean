import U94Finish
import U95Root
import U96Foot1400
import U96Foot1500

namespace OMA.S_oeis_a225551.SolUpper96
open KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat96_1672 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,9⟩) :
    Win n 16 (tr a (-2,9)) (tr a (-5,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(-2,3)) (children:=[(-1,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1673 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1680 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1730 fit),
    True.intro⟩

theorem seat96_1747 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,9⟩) :
    Win n 16 (tr a (-2,9)) (tr a (-5,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=15) (u:=(-2,9)) (t:=(-2,3)) (children:=[(-1,5),(-1,6),(0,4),(0,6),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1673 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1748 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1750 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1756 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1680 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1730 fit),
    True.intro⟩

theorem seat96_1659 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,9⟩) :
    Win n 16 (tr a (0,9)) (tr a (2,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(0,9)) (t:=(2,3)) (children:=[(-1,4),(-1,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,10,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1660 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,10,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1661 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1665 fit),
    True.intro⟩

theorem seat96_1414 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,9⟩) :
    Win n 16 (tr a (-1,9)) (tr a (2,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(2,3)) (children:=[(-1,4),(-1,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1415 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1420 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1443 fit),
    True.intro⟩

theorem seat96_1525 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,11,9⟩) :
    Win n 16 (tr a (0,9)) (tr a (3,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(0,9)) (t:=(-3,3)) (children:=[(-1,4),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1526 fit),
    link91 (d:=0) (m:=true) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1420 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,10,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1527 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,10,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1589 fit),
    True.intro⟩

theorem seat96_1600 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,9⟩) :
    Win n 16 (tr a (-1,9)) (tr a (-4,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=15) (u:=(-1,9)) (t:=(2,3)) (children:=[(-1,4),(-1,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1415 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1420 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1443 fit),
    True.intro⟩

#print axioms seat96_1600

end OMA.S_oeis_a225551.SolUpper96
