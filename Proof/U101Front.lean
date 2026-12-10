import U101Residual
import U101Base

namespace OMA.S_oeis_a225551.SolUpper101
open SolUpper98 SolUpper100

/-- Now only the three stated rim classes remain, not the fixed base.
This is a conditional result at the common seat, not at the original root. -/
theorem commonWithResidualRim101 {t : ℕ} (big : 16≤t)
    (rim : ∀ h : ℕ, 14<h → h≤t-2 → ∀ x y, sw100 (board98 t) ((h:ℤ)+4) h x y →
       missingRim101 h x y → clockBox100 (board98 t) h x y) :
    Win (board98 t) (3*t-9) (4,4) (at98 t (2,1)) (at98 t (0,0)) :=
  commonWithResidualAndSeed101 big (baseClosed101 (by simp [board98];omega)) rim

/-- At t=16 the residual rim quantifier has no instances. This is
the common selected-history seat, not coverage of the root. -/
theorem commonSeat31_101 :
    Win (board98 16) (3*16-9) (4,4) (at98 16 (2,1)) (at98 16 (0,0)) :=
  commonWithResidualRim101 (by decide : 16≤(16:ℕ)) (by intro h hi lo;omega)

#print axioms commonWithResidualRim101
#print axioms commonSeat31_101
end OMA.S_oeis_a225551.SolUpper101

