import U91HighGraph25

namespace OMA.S_oeis_a225551.SolUpper91
open KnightRun StraightTurn
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

theorem highGate91_0 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,19,12⟩) :
    After n 27 (tr a (0,4)) (tr a (7,11)) (tr a (6,9)) :=
  checkedAfter91 (children:=[(5,8),(5,10),(6,8)]) g (by decide) ⟨
    link91 (d:=5) (m:=false) (c:=⟨-16,8,11⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_763 fit),
    link91 (d:=5) (m:=false) (c:=⟨-19,14,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2121 fit),
    link91 (d:=6) (m:=false) (c:=⟨-19,12,12⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_2505 fit),
    True.intro⟩

#print axioms highGate91_0

end OMA.S_oeis_a225551.SolUpper91
