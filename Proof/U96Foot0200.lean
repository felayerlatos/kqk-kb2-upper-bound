import U91HighGraph00
import U93Rows0100
import U94Finish
import U95Root

namespace OMA.S_oeis_a225551.SolUpper96
open KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat96_23 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,2⟩) :
    Win n 2 (tr a (-2,2)) (tr a (-4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-2,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_17 fit),
    True.intro⟩

theorem seat96_126 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,2⟩) :
    Win n 2 (tr a (-2,2)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-2,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_17 fit),
    True.intro⟩

theorem seat96_2090 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,5⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,5)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_130 fit),
    True.intro⟩

theorem seat96_2093 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,5⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-1,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_3 fit),
    True.intro⟩

#print axioms seat96_2093

end OMA.S_oeis_a225551.SolUpper96
