import SeamSnap
namespace OMA.S_oeis_a225551.Seam
open KnightRun
/-- The old failed first-snap exit is legal, with the 46 white moves left
after Q(14,20) on the real 41-board. -/
theorem formerExit41 :
    BMove 41 (15,15) (14,20) (12,17) (12,16) ∧
    Win 41 46 (15,15) (14,20) (12,16) := by
  constructor
  · refine ⟨by unfold OnBoard;decide,by unfold KAdj;decide,by decide,by unfold KAdj;decide,Or.inr ?_⟩
    intro hit
    have shape:=rayShape hit
    omega
  · have pol : Local ⟨9,4,13,10⟩ (0,0) (-1,3) (4,2) 0 :=
      contact (u:=2) (h:=2) (v:=4) (l:=3) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    have z:=@pol 12 16 41 (by unfold Space;decide)
    convert swapWin z using 1 <;> decide
#print axioms formerExit41
end OMA.S_oeis_a225551.Seam