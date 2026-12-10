import PivotData
namespace OMA.S_oeis_a225551.NarrowHandoff
open AlignedHandoff
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem part1024 : TurnRange 1024 1036 := fromTurnRange (by decide +kernel)
private theorem part1036 : TurnRange 1036 1048 := fromTurnRange (by decide +kernel)
private theorem part1048 : TurnRange 1048 1060 := fromTurnRange (by decide +kernel)
private theorem part1060 : TurnRange 1060 1072 := fromTurnRange (by decide +kernel)
private theorem part1072 : TurnRange 1072 1084 := fromTurnRange (by decide +kernel)
private theorem part1084 : TurnRange 1084 1096 := fromTurnRange (by decide +kernel)
private theorem part1096 : TurnRange 1096 1108 := fromTurnRange (by decide +kernel)
private theorem part1108 : TurnRange 1108 1120 := fromTurnRange (by decide +kernel)
private theorem part1120 : TurnRange 1120 1132 := fromTurnRange (by decide +kernel)
private theorem part1132 : TurnRange 1132 1144 := fromTurnRange (by decide +kernel)
private theorem part1144 : TurnRange 1144 1156 := fromTurnRange (by decide +kernel)
private theorem part1156 : TurnRange 1156 1165 := fromTurnRange (by decide +kernel)
theorem block1024 : TurnRange 1024 1165 := (plusRange (plusRange (plusRange part1024 (plusRange part1036 part1048)) (plusRange part1060 (plusRange part1072 part1084))) (plusRange (plusRange part1096 (plusRange part1108 part1120)) (plusRange part1132 (plusRange part1144 part1156))))
end OMA.S_oeis_a225551.NarrowHandoff
