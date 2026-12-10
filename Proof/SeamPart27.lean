import SeamPacked
namespace OMA.S_oeis_a225551.Seam.Edge
open TimedHandoff StraightTurn
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem z13824 : Section 13824 13840 := batch (by decide +kernel)
private theorem z13840 : Section 13840 13856 := batch (by decide +kernel)
private theorem z13856 : Section 13856 13872 := batch (by decide +kernel)
private theorem z13872 : Section 13872 13888 := batch (by decide +kernel)
private theorem z13888 : Section 13888 13904 := batch (by decide +kernel)
private theorem z13904 : Section 13904 13920 := batch (by decide +kernel)
private theorem z13920 : Section 13920 13936 := batch (by decide +kernel)
private theorem z13936 : Section 13936 13952 := batch (by decide +kernel)
private theorem z13952 : Section 13952 13968 := batch (by decide +kernel)
private theorem z13968 : Section 13968 13984 := batch (by decide +kernel)
private theorem z13984 : Section 13984 14000 := batch (by decide +kernel)
private theorem z14000 : Section 14000 14016 := batch (by decide +kernel)
private theorem z14016 : Section 14016 14032 := batch (by decide +kernel)
private theorem z14032 : Section 14032 14048 := batch (by decide +kernel)
private theorem z14048 : Section 14048 14064 := batch (by decide +kernel)
private theorem z14064 : Section 14064 14080 := batch (by decide +kernel)
private theorem z14080 : Section 14080 14096 := batch (by decide +kernel)
private theorem z14096 : Section 14096 14112 := batch (by decide +kernel)
private theorem z14112 : Section 14112 14128 := batch (by decide +kernel)
private theorem z14128 : Section 14128 14142 := batch (by decide +kernel)
theorem seg13824 : Section 13824 14142 := (join (join (join (join z13824 z13840) (join z13856 (join z13872 z13888))) (join (join z13904 z13920) (join z13936 (join z13952 z13968)))) (join (join (join z13984 z14000) (join z14016 (join z14032 z14048))) (join (join z14064 z14080) (join z14096 (join z14112 z14128)))))
end OMA.S_oeis_a225551.Seam.Edge
