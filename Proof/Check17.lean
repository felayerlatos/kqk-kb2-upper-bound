import Ranges
namespace OMA.S_oeis_a225551.TimedHandoff
set_option maxHeartbeats 0
set_option maxRecDepth 120000
private theorem row8704 : Valid 8704 8720 := fromRange (by decide +kernel)
private theorem row8720 : Valid 8720 8736 := fromRange (by decide +kernel)
private theorem row8736 : Valid 8736 8752 := fromRange (by decide +kernel)
private theorem row8752 : Valid 8752 8768 := fromRange (by decide +kernel)
private theorem row8768 : Valid 8768 8784 := fromRange (by decide +kernel)
private theorem row8784 : Valid 8784 8800 := fromRange (by decide +kernel)
private theorem row8800 : Valid 8800 8816 := fromRange (by decide +kernel)
private theorem row8816 : Valid 8816 8832 := fromRange (by decide +kernel)
private theorem row8832 : Valid 8832 8848 := fromRange (by decide +kernel)
private theorem row8848 : Valid 8848 8864 := fromRange (by decide +kernel)
private theorem row8864 : Valid 8864 8880 := fromRange (by decide +kernel)
private theorem row8880 : Valid 8880 8896 := fromRange (by decide +kernel)
private theorem row8896 : Valid 8896 8912 := fromRange (by decide +kernel)
private theorem row8912 : Valid 8912 8928 := fromRange (by decide +kernel)
private theorem row8928 : Valid 8928 8944 := fromRange (by decide +kernel)
private theorem row8944 : Valid 8944 8960 := fromRange (by decide +kernel)
private theorem row8960 : Valid 8960 8976 := fromRange (by decide +kernel)
private theorem row8976 : Valid 8976 8992 := fromRange (by decide +kernel)
private theorem row8992 : Valid 8992 9008 := fromRange (by decide +kernel)
private theorem row9008 : Valid 9008 9024 := fromRange (by decide +kernel)
private theorem row9024 : Valid 9024 9040 := fromRange (by decide +kernel)
private theorem row9040 : Valid 9040 9056 := fromRange (by decide +kernel)
private theorem row9056 : Valid 9056 9059 := fromRange (by decide +kernel)
theorem segment8704 : Valid 8704 9059 := (joinRanges (joinRanges (joinRanges (joinRanges row8704 row8720) (joinRanges row8736 (joinRanges row8752 row8768))) (joinRanges (joinRanges row8784 (joinRanges row8800 row8816)) (joinRanges row8832 (joinRanges row8848 row8864)))) (joinRanges (joinRanges (joinRanges row8880 (joinRanges row8896 row8912)) (joinRanges row8928 (joinRanges row8944 row8960))) (joinRanges (joinRanges row8976 (joinRanges row8992 row9008)) (joinRanges row9024 (joinRanges row9040 row9056)))))
end OMA.S_oeis_a225551.TimedHandoff
