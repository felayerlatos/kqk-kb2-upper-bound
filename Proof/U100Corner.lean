import SolRing
import U100CornerPart00
import U100CornerPart01
import U100CornerPart02
import U100CornerPart03
import U100CornerPart04
import U100CornerPart05
import U100CornerPart06
import U100CornerPart07
import U100CornerPart08
import U100CornerPart09
import U100CornerPart10
import U100CornerPart11
import U100CornerPart13
import U100CornerPart14
import U100CornerPart15
import U100CornerPart17
import U100CornerPart18
import U100Track

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolHandoff.RingCert
set_option maxHeartbeats 3000000
set_option linter.unnecessarySeqFocus false

theorem westCorner4_100 {n : ℕ} (big : 17<n) : westCornerSpec100 n 4 := by
  intro i x y xlo xhi ilo ihi ylo yhi diag
  have a : x=2 ∨ x=3 := by omega
  rcases a with rfl|rfl
  · have b : y=0 ∨ y=1 ∨ y=2 ∨ y=3 := by omega
    rcases b with rfl|rfl|rfl|rfl
    · have c : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
      rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (liftBudget (cornerNode100_11 big) (by decide : 6≤18))
      · exact (liftBudget (cornerNode100_113 big) (by decide : 6≤18))
      · exact (liftBudget (cornerNode100_229 big) (by decide : 6≤18))
      · exact (liftBudget (cornerNode100_262 big) (by decide : 6≤18))
      · exact (liftBudget (cornerNode100_325 big) (by decide : 6≤18))
      · exact (liftBudget (cornerNode100_385 big) (by decide : 6≤18))
      · exact (liftBudget (cornerNode100_610 big) (by decide : 7≤18))
    · have c : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
      rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (liftBudget (cornerNode100_48 big) (by decide : 7≤18))
      · exact (liftBudget (cornerNode100_127 big) (by decide : 7≤18))
      · exact (liftBudget (cornerNode100_243 big) (by decide : 7≤18))
      · exact (liftBudget (cornerNode100_289 big) (by decide : 7≤18))
      · exact (liftBudget (cornerNode100_349 big) (by decide : 7≤18))
      · exact (liftBudget (cornerNode100_489 big) (by decide : 8≤18))
      · exact (liftBudget (cornerNode100_625 big) (by decide : 8≤18))
    · have c : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
      rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (liftBudget (cornerNode100_95 big) (by decide : 7≤18))
      · exact (liftBudget (cornerNode100_215 big) (by decide : 7≤18))
      · exact (liftBudget (cornerNode100_244 big) (by decide : 7≤18))
      · exact (liftBudget (cornerNode100_308 big) (by decide : 7≤18))
      · exact (liftBudget (cornerNode100_374 big) (by decide : 7≤18))
      · exact (liftBudget (cornerNode100_574 big) (by decide : 8≤18))
      · exact (liftBudget (cornerNode100_795 big) (by decide : 9≤18))
    · have c : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
      rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (liftBudget (cornerNode100_108 big) (by decide : 6≤18))
      · exact (liftBudget (cornerNode100_222 big) (by decide : 6≤18))
      · exact (liftBudget (cornerNode100_255 big) (by decide : 6≤18))
      · exact (liftBudget (cornerNode100_316 big) (by decide : 6≤18))
      · exact (liftBudget (cornerNode100_376 big) (by decide : 7≤18))
      · exact (liftBudget (cornerNode100_594 big) (by decide : 8≤18))
      · exact (liftBudget (cornerNode100_813 big) (by decide : 8≤18))
  · have b : y=0 ∨ y=1 ∨ y=2 ∨ y=4 := by omega
    rcases b with rfl|rfl|rfl|rfl
    · have c : i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
      rcases c with rfl|rfl|rfl|rfl|rfl|rfl
      · exact (liftBudget (cornerNode100_821 big) (by decide : 6≤18))
      · exact (liftBudget (cornerNode100_887 big) (by decide : 6≤18))
      · exact (liftBudget (cornerNode100_932 big) (by decide : 6≤18))
      · exact (liftBudget (cornerNode100_1021 big) (by decide : 6≤18))
      · exact (liftBudget (cornerNode100_1218 big) (by decide : 6≤18))
      · exact (liftBudget (cornerNode100_1395 big) (by decide : 6≤18))
    · have c : i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
      rcases c with rfl|rfl|rfl|rfl|rfl|rfl
      · exact (liftBudget (cornerNode100_873 big) (by decide : 8≤18))
      · exact (liftBudget (cornerNode100_913 big) (by decide : 8≤18))
      · exact (liftBudget (cornerNode100_940 big) (by decide : 8≤18))
      · exact (liftBudget (cornerNode100_1027 big) (by decide : 8≤18))
      · exact (liftBudget (cornerNode100_1244 big) (by decide : 8≤18))
      · exact (liftBudget (cornerNode100_1396 big) (by decide : 8≤18))
    · have c : i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
      rcases c with rfl|rfl|rfl|rfl|rfl|rfl
      · exact (liftBudget (cornerNode100_882 big) (by decide : 8≤18))
      · exact (liftBudget (cornerNode100_929 big) (by decide : 8≤18))
      · exact (liftBudget (cornerNode100_997 big) (by decide : 8≤18))
      · exact (liftBudget (cornerNode100_1114 big) (by decide : 8≤18))
      · exact (liftBudget (cornerNode100_1355 big) (by decide : 9≤18))
      · exact (liftBudget (cornerNode100_1500 big) (by decide : 9≤18))
    · have c : i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
      rcases c with rfl|rfl|rfl|rfl|rfl|rfl
      · exact (liftBudget (cornerNode100_883 big) (by decide : 5≤18))
      · exact (liftBudget (cornerNode100_930 big) (by decide : 5≤18))
      · exact (liftBudget (cornerNode100_1019 big) (by decide : 7≤18))
      · exact (liftBudget (cornerNode100_1217 big) (by decide : 8≤18))
      · exact (liftBudget (cornerNode100_1394 big) (by decide : 9≤18))
      · exact (liftBudget (cornerNode100_1532 big) (by decide : 9≤18))
theorem westCorner5_100 {n : ℕ} (big : 17<n) : westCornerSpec100 n 5 := by
  intro i x y xlo xhi ilo ihi ylo yhi diag
  have a : x=3 ∨ x=4 := by omega
  rcases a with rfl|rfl
  · have b : y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=4 := by omega
    rcases b with rfl|rfl|rfl|rfl|rfl
    · have c : i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
      rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (liftBudget (cornerNode100_1551 big) (by decide : 7≤19))
      · exact (liftBudget (cornerNode100_1757 big) (by decide : 7≤19))
      · exact (liftBudget (cornerNode100_1985 big) (by decide : 7≤19))
      · exact (liftBudget (cornerNode100_2096 big) (by decide : 7≤19))
      · exact (liftBudget (cornerNode100_2273 big) (by decide : 7≤19))
      · exact (liftBudget (cornerNode100_2369 big) (by decide : 7≤19))
      · exact (liftBudget (cornerNode100_2844 big) (by decide : 8≤19))
    · have c : i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
      rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (liftBudget (cornerNode100_1631 big) (by decide : 9≤19))
      · exact (liftBudget (cornerNode100_1795 big) (by decide : 9≤19))
      · exact (liftBudget (cornerNode100_2008 big) (by decide : 9≤19))
      · exact (liftBudget (cornerNode100_2134 big) (by decide : 9≤19))
      · exact (liftBudget (cornerNode100_2310 big) (by decide : 9≤19))
      · exact (liftBudget (cornerNode100_2453 big) (by decide : 9≤19))
      · exact (liftBudget (cornerNode100_2878 big) (by decide : 10≤19))
    · have c : i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
      rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (liftBudget (cornerNode100_1699 big) (by decide : 9≤19))
      · exact (liftBudget (cornerNode100_1822 big) (by decide : 9≤19))
      · exact (liftBudget (cornerNode100_2049 big) (by decide : 9≤19))
      · exact (liftBudget (cornerNode100_2201 big) (by decide : 9≤19))
      · exact (liftBudget (cornerNode100_2329 big) (by decide : 9≤19))
      · exact (liftBudget (cornerNode100_2639 big) (by decide : 10≤19))
      · exact (liftBudget (cornerNode100_2910 big) (by decide : 10≤19))
    · have c : i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
      rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (liftBudget (cornerNode100_1741 big) (by decide : 9≤19))
      · exact (liftBudget (cornerNode100_1963 big) (by decide : 9≤19))
      · exact (liftBudget (cornerNode100_2050 big) (by decide : 9≤19))
      · exact (liftBudget (cornerNode100_2239 big) (by decide : 9≤19))
      · exact (liftBudget (cornerNode100_2354 big) (by decide : 9≤19))
      · exact (liftBudget (cornerNode100_2821 big) (by decide : 10≤19))
      · exact (liftBudget (cornerNode100_3282 big) (by decide : 11≤19))
    · have c : i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
      rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (liftBudget (cornerNode100_1751 big) (by decide : 8≤19))
      · exact (liftBudget (cornerNode100_1975 big) (by decide : 8≤19))
      · exact (liftBudget (cornerNode100_2087 big) (by decide : 8≤19))
      · exact (liftBudget (cornerNode100_2258 big) (by decide : 8≤19))
      · exact (liftBudget (cornerNode100_2356 big) (by decide : 9≤19))
      · exact (liftBudget (cornerNode100_2834 big) (by decide : 10≤19))
      · exact (liftBudget (cornerNode100_3289 big) (by decide : 10≤19))
  · have b : y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=5 := by omega
    rcases b with rfl|rfl|rfl|rfl|rfl
    · have c : i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
      rcases c with rfl|rfl|rfl|rfl|rfl|rfl
      · exact (liftBudget (cornerNode100_3297 big) (by decide : 7≤19))
      · exact (liftBudget (cornerNode100_3476 big) (by decide : 7≤19))
      · exact (liftBudget (cornerNode100_3567 big) (by decide : 7≤19))
      · exact (liftBudget (cornerNode100_3835 big) (by decide : 7≤19))
      · exact (liftBudget (cornerNode100_4280 big) (by decide : 7≤19))
      · exact (liftBudget (cornerNode100_4371 big) (by decide : 7≤19))
    · have c : i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
      rcases c with rfl|rfl|rfl|rfl|rfl|rfl
      · exact (liftBudget (cornerNode100_3330 big) (by decide : 8≤19))
      · exact (liftBudget (cornerNode100_3494 big) (by decide : 8≤19))
      · exact (liftBudget (cornerNode100_3598 big) (by decide : 8≤19))
      · exact (liftBudget (cornerNode100_3857 big) (by decide : 8≤19))
      · exact (liftBudget (cornerNode100_4281 big) (by decide : 9≤19))
      · exact (liftBudget (cornerNode100_4372 big) (by decide : 9≤19))
    · have c : i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
      rcases c with rfl|rfl|rfl|rfl|rfl|rfl
      · exact (liftBudget (cornerNode100_3450 big) (by decide : 10≤19))
      · exact (liftBudget (cornerNode100_3555 big) (by decide : 10≤19))
      · exact (liftBudget (cornerNode100_3656 big) (by decide : 10≤19))
      · exact (liftBudget (cornerNode100_3931 big) (by decide : 10≤19))
      · exact (liftBudget (cornerNode100_4303 big) (by decide : 10≤19))
      · exact (liftBudget (cornerNode100_4373 big) (by decide : 10≤19))
    · have c : i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
      rcases c with rfl|rfl|rfl|rfl|rfl|rfl
      · exact (liftBudget (cornerNode100_3472 big) (by decide : 10≤19))
      · exact (liftBudget (cornerNode100_3565 big) (by decide : 10≤19))
      · exact (liftBudget (cornerNode100_3773 big) (by decide : 10≤19))
      · exact (liftBudget (cornerNode100_3942 big) (by decide : 10≤19))
      · exact (liftBudget (cornerNode100_4307 big) (by decide : 10≤19))
      · exact (liftBudget (cornerNode100_4386 big) (by decide : 10≤19))
    · have c : i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
      rcases c with rfl|rfl|rfl|rfl|rfl|rfl
      · exact (liftBudget (cornerNode100_3474 big) (by decide : 7≤19))
      · exact (liftBudget (cornerNode100_3566 big) (by decide : 7≤19))
      · exact (liftBudget (cornerNode100_3834 big) (by decide : 9≤19))
      · exact (liftBudget (cornerNode100_4279 big) (by decide : 10≤19))
      · exact (liftBudget (cornerNode100_4370 big) (by decide : 11≤19))
      · exact (liftBudget (cornerNode100_4547 big) (by decide : 11≤19))

#print axioms westCorner4_100
#print axioms westCorner5_100
end OMA.S_oeis_a225551.SolUpper100
