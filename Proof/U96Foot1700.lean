import U94Finish
import U95Root
import U96Foot1400
import U96Foot1500
import U96Foot1600

namespace OMA.S_oeis_a225551.SolUpper96
open KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat96_1871 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,9⟩) :
    Win n 17 (tr a (-1,9)) (tr a (-4,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=16) (u:=(-1,9)) (t:=(-4,3)) (children:=[(-1,4),(-1,5),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1415 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1420 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,10,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1589 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1672 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1747 fit),
    True.intro⟩

theorem seat96_1671 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,9⟩) :
    Win n 17 (tr a (-1,9)) (tr a (1,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=16) (u:=(-1,9)) (t:=(-4,3)) (children:=[(-1,4),(-1,5),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1415 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1420 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,10,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1589 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1672 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat96_1747 fit),
    True.intro⟩

#print axioms seat96_1671

end OMA.S_oeis_a225551.SolUpper96
