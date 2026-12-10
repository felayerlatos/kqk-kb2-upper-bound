import U109Certificate
import U109Sheet8
namespace OMA.S_oeis_a225551.SolUpper109
open KnightRun Shared SolLower45 SolUpper98
set_option maxHeartbeats 13000000
set_option maxRecDepth 7500

theorem routeNode109_505 {t : ℕ} (big : 16≤t) : Goal109 t ⟨1,7,(2,-1),(-1,-3)⟩ :=
  oneStep109 big (u:=none) (F:=[(-2,-3),(-1,-2),(0,-2),(0,-4),(-2,-2),(-2,-4)]) (by decide)
    ⟨routeNode109_487 big, routeNode109_490 big, routeNode109_492 big, routeNode109_491 big, routeNode109_488 big, routeNode109_486 big, True.intro⟩

theorem routeNode109_506 {t : ℕ} (big : 16≤t) : Goal109 t ⟨1,7,(2,-1),(-1,-2)⟩ :=
  oneStep109 big (u:=none) (F:=[(0,-2),(-2,-2),(-1,-3),(-2,-3)]) (by decide)
    ⟨routeNode109_492 big, routeNode109_488 big, routeNode109_489 big, routeNode109_487 big, True.intro⟩

theorem routeNode109_507 {t : ℕ} (big : 16≤t) : Goal109 t ⟨1,7,(2,-1),(1,-3)⟩ :=
  oneStep109 big (u:=none) (F:=[(1,-4),(0,-2),(0,-4)]) (by decide)
    ⟨routeNode109_493 big, routeNode109_492 big, routeNode109_491 big, True.intro⟩

theorem routeNode109_508 {t : ℕ} (big : 16≤t) : Goal109 t ⟨1,7,(2,0),(-1,-1)⟩ :=
  oneStep109 big (u:=none) (F:=[(0,-1),(-2,-1),(-1,-2),(-2,-2)]) (by decide)
    ⟨routeNode109_501 big, routeNode109_495 big, routeNode109_497 big, routeNode109_494 big, True.intro⟩

theorem routeNode109_509 {t : ℕ} (big : 16≤t) : Goal109 t ⟨1,7,(2,0),(0,-3)⟩ :=
  oneStep109 big (u:=none) (F:=[(1,-3),(0,-4),(1,-2),(1,-4),(-1,-2),(-1,-4)]) (by decide)
    ⟨routeNode109_503 big, routeNode109_499 big, routeNode109_504 big, routeNode109_502 big, routeNode109_497 big, routeNode109_496 big, True.intro⟩

theorem routeNode109_510 {t : ℕ} (big : 16≤t) : Goal109 t ⟨1,7,(2,0),(0,-1)⟩ :=
  oneStep109 big (u:=none) (F:=[(-1,-1),(1,-2),(-1,-2)]) (by decide)
    ⟨routeNode109_498 big, routeNode109_504 big, routeNode109_497 big, True.intro⟩

theorem routeNode109_511 {t : ℕ} (big : 16≤t) : Goal109 t ⟨1,7,(2,0),(1,-3)⟩ :=
  oneStep109 big (u:=none) (F:=[(0,-3),(1,-2),(1,-4),(0,-4)]) (by decide)
    ⟨routeNode109_500 big, routeNode109_504 big, routeNode109_502 big, routeNode109_499 big, True.intro⟩

#print axioms routeNode109_511
end OMA.S_oeis_a225551.SolUpper109
