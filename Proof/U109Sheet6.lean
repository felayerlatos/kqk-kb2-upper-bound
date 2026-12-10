import U109Certificate
import U109Sheet7
namespace OMA.S_oeis_a225551.SolUpper109
open KnightRun Shared SolLower45 SolUpper98
set_option maxHeartbeats 13000000
set_option maxRecDepth 7500

theorem routeNode109_512 {t : ℕ} (big : 16≤t) : Goal109 t ⟨1,6,(2,1),(0,-2)⟩ :=
  oneStep109 big (u:=(some (2,-1))) (F:=[(-1,-2),(1,-3),(-1,-3)]) (by decide)
    ⟨routeNode109_506 big, routeNode109_507 big, routeNode109_505 big, True.intro⟩

theorem routeNode109_513 {t : ℕ} (big : 16≤t) : Goal109 t ⟨1,6,(2,1),(1,-2)⟩ :=
  oneStep109 big (u:=(some (2,0))) (F:=[(1,-3),(0,-1),(0,-3)]) (by decide)
    ⟨routeNode109_511 big, routeNode109_510 big, routeNode109_509 big, True.intro⟩

#print axioms routeNode109_513
end OMA.S_oeis_a225551.SolUpper109
