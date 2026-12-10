import U109Sheet6
import U109Sheet7
import U109Sheet9
namespace OMA.S_oeis_a225551.SolUpper109
open KnightRun Shared SolLower45 SolUpper98
set_option maxHeartbeats 13000000
set_option maxRecDepth 7500

theorem earlyLowerA109 {t : ℕ} (big : 16≤t) : Goal109 t ⟨1,6,(2,1),(0,-2)⟩ :=
  routeNode109_512 big

theorem earlyLowerB109 {t : ℕ} (big : 16≤t) : Goal109 t ⟨1,6,(2,1),(1,-2)⟩ :=
  routeNode109_513 big

theorem lateLowerA109 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,9,(2,1),(1,-3)⟩ :=
  routeNode109_484 big

theorem lateLowerB109 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,9,(2,1),(1,-2)⟩ :=
  routeNode109_485 big

theorem earlyCheckSouthA109 {t : ℕ} (big : 16≤t) : Goal109 t ⟨1,7,(2,0),(-1,-1)⟩ :=
  routeNode109_508 big

theorem earlyCheckSouthB109 {t : ℕ} (big : 16≤t) : Goal109 t ⟨1,7,(2,0),(0,-1)⟩ :=
  routeNode109_510 big

#print axioms earlyLowerA109
#print axioms earlyLowerB109
#print axioms lateLowerA109
#print axioms lateLowerB109
#print axioms earlyCheckSouthA109
#print axioms earlyCheckSouthB109
end OMA.S_oeis_a225551.SolUpper109
