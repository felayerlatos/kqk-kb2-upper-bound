import WestData
namespace OMA.S_oeis_a225551.NarrowHandoff.West
open AlignedHandoff
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem part3072 : TurnRange 3072 3084 := fromTurnRange (by decide +kernel)
private theorem part3084 : TurnRange 3084 3096 := fromTurnRange (by decide +kernel)
private theorem part3096 : TurnRange 3096 3108 := fromTurnRange (by decide +kernel)
private theorem part3108 : TurnRange 3108 3120 := fromTurnRange (by decide +kernel)
private theorem part3120 : TurnRange 3120 3132 := fromTurnRange (by decide +kernel)
private theorem part3132 : TurnRange 3132 3144 := fromTurnRange (by decide +kernel)
private theorem part3144 : TurnRange 3144 3156 := fromTurnRange (by decide +kernel)
private theorem part3156 : TurnRange 3156 3168 := fromTurnRange (by decide +kernel)
private theorem part3168 : TurnRange 3168 3180 := fromTurnRange (by decide +kernel)
private theorem part3180 : TurnRange 3180 3192 := fromTurnRange (by decide +kernel)
private theorem part3192 : TurnRange 3192 3204 := fromTurnRange (by decide +kernel)
private theorem part3204 : TurnRange 3204 3216 := fromTurnRange (by decide +kernel)
private theorem part3216 : TurnRange 3216 3228 := fromTurnRange (by decide +kernel)
private theorem part3228 : TurnRange 3228 3240 := fromTurnRange (by decide +kernel)
private theorem part3240 : TurnRange 3240 3252 := fromTurnRange (by decide +kernel)
private theorem part3252 : TurnRange 3252 3264 := fromTurnRange (by decide +kernel)
private theorem part3264 : TurnRange 3264 3276 := fromTurnRange (by decide +kernel)
private theorem part3276 : TurnRange 3276 3279 := fromTurnRange (by decide +kernel)
theorem block3072 : TurnRange 3072 3279 := (plusRange (plusRange (plusRange (plusRange part3072 part3084) (plusRange part3096 part3108)) (plusRange (plusRange part3120 part3132) (plusRange part3144 (plusRange part3156 part3168)))) (plusRange (plusRange (plusRange part3180 part3192) (plusRange part3204 part3216)) (plusRange (plusRange part3228 part3240) (plusRange part3252 (plusRange part3264 part3276)))))
end OMA.S_oeis_a225551.NarrowHandoff.West
