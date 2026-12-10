import U109Certificate
import U109Sheet9
namespace OMA.S_oeis_a225551.SolUpper109
open KnightRun Shared SolLower45 SolUpper98
set_option maxHeartbeats 13000000
set_option maxRecDepth 7500

theorem routeNode109_486 {t : ℕ} (big : 16≤t) : Goal109 t ⟨2,8,(2,-1),(-2,-4)⟩ :=
  oneStep109 big (u:=none) (F:=[(-3,-4),(-2,-3),(-1,-3),(-1,-5),(-3,-3),(-3,-5)]) (by decide)
    ⟨routeNode109_450 big, routeNode109_454 big, routeNode109_457 big, routeNode109_456 big, routeNode109_451 big, routeNode109_449 big, True.intro⟩

theorem routeNode109_487 {t : ℕ} (big : 16≤t) : Goal109 t ⟨2,8,(2,-1),(-2,-3)⟩ :=
  oneStep109 big (u:=none) (F:=[(-1,-3),(-3,-3),(-2,-2),(-2,-4),(-1,-2),(-3,-2),(-3,-4)]) (by decide)
    ⟨routeNode109_457 big, routeNode109_451 big, routeNode109_455 big, routeNode109_453 big, routeNode109_458 big, routeNode109_452 big, routeNode109_450 big, True.intro⟩

theorem routeNode109_488 {t : ℕ} (big : 16≤t) : Goal109 t ⟨2,8,(2,-1),(-2,-2)⟩ :=
  oneStep109 big (u:=none) (F:=[(-1,-2),(-3,-2),(-2,-3),(-1,-3),(-3,-3)]) (by decide)
    ⟨routeNode109_458 big, routeNode109_452 big, routeNode109_454 big, routeNode109_457 big, routeNode109_451 big, True.intro⟩

theorem routeNode109_489 {t : ℕ} (big : 16≤t) : Goal109 t ⟨2,8,(2,-1),(-1,-3)⟩ :=
  oneStep109 big (u:=none) (F:=[(-2,-3),(-1,-2),(0,-2),(0,-4),(-2,-2),(-2,-4)]) (by decide)
    ⟨routeNode109_454 big, routeNode109_458 big, routeNode109_461 big, routeNode109_460 big, routeNode109_455 big, routeNode109_453 big, True.intro⟩

theorem routeNode109_490 {t : ℕ} (big : 16≤t) : Goal109 t ⟨2,8,(2,-1),(-1,-2)⟩ :=
  oneStep109 big (u:=none) (F:=[(0,-2),(-2,-2),(-1,-3),(-2,-3)]) (by decide)
    ⟨routeNode109_461 big, routeNode109_455 big, routeNode109_457 big, routeNode109_454 big, True.intro⟩

theorem routeNode109_491 {t : ℕ} (big : 16≤t) : Goal109 t ⟨2,8,(2,-1),(0,-4)⟩ :=
  oneStep109 big (u:=none) (F:=[(1,-4),(0,-5),(1,-3),(1,-5),(-1,-3),(-1,-5)]) (by decide)
    ⟨routeNode109_463 big, routeNode109_459 big, routeNode109_464 big, routeNode109_462 big, routeNode109_457 big, routeNode109_456 big, True.intro⟩

theorem routeNode109_492 {t : ℕ} (big : 16≤t) : Goal109 t ⟨2,8,(2,-1),(0,-2)⟩ :=
  oneStep109 big (u:=none) (F:=[(-1,-2),(1,-3),(-1,-3)]) (by decide)
    ⟨routeNode109_458 big, routeNode109_464 big, routeNode109_457 big, True.intro⟩

theorem routeNode109_493 {t : ℕ} (big : 16≤t) : Goal109 t ⟨2,8,(2,-1),(1,-4)⟩ :=
  oneStep109 big (u:=none) (F:=[(0,-4),(1,-3),(1,-5),(0,-5)]) (by decide)
    ⟨routeNode109_460 big, routeNode109_464 big, routeNode109_462 big, routeNode109_459 big, True.intro⟩

theorem routeNode109_494 {t : ℕ} (big : 16≤t) : Goal109 t ⟨2,8,(2,0),(-2,-2)⟩ :=
  oneStep109 big (u:=none) (F:=[(-1,-2),(-3,-2),(-2,-1),(-2,-3),(-1,-1),(-3,-1),(-3,-3)]) (by decide)
    ⟨routeNode109_474 big, routeNode109_466 big, routeNode109_471 big, routeNode109_469 big, routeNode109_475 big, routeNode109_467 big, routeNode109_465 big, True.intro⟩

theorem routeNode109_495 {t : ℕ} (big : 16≤t) : Goal109 t ⟨2,8,(2,0),(-2,-1)⟩ :=
  oneStep109 big (u:=none) (F:=[(-1,-1),(-3,-1),(-2,-2),(-1,-2),(-3,-2)]) (by decide)
    ⟨routeNode109_475 big, routeNode109_467 big, routeNode109_470 big, routeNode109_474 big, routeNode109_466 big, True.intro⟩

theorem routeNode109_496 {t : ℕ} (big : 16≤t) : Goal109 t ⟨2,8,(2,0),(-1,-4)⟩ :=
  oneStep109 big (u:=none) (F:=[(0,-4),(-1,-5),(0,-3),(0,-5),(-2,-3),(-2,-5)]) (by decide)
    ⟨routeNode109_477 big, routeNode109_472 big, routeNode109_478 big, routeNode109_476 big, routeNode109_469 big, routeNode109_468 big, True.intro⟩

theorem routeNode109_497 {t : ℕ} (big : 16≤t) : Goal109 t ⟨2,8,(2,0),(-1,-2)⟩ :=
  oneStep109 big (u:=none) (F:=[(-2,-2),(-1,-1),(0,-1),(0,-3),(-2,-1),(-2,-3)]) (by decide)
    ⟨routeNode109_470 big, routeNode109_475 big, routeNode109_479 big, routeNode109_478 big, routeNode109_471 big, routeNode109_469 big, True.intro⟩

theorem routeNode109_498 {t : ℕ} (big : 16≤t) : Goal109 t ⟨2,8,(2,0),(-1,-1)⟩ :=
  oneStep109 big (u:=none) (F:=[(0,-1),(-2,-1),(-1,-2),(-2,-2)]) (by decide)
    ⟨routeNode109_479 big, routeNode109_471 big, routeNode109_474 big, routeNode109_470 big, True.intro⟩

theorem routeNode109_499 {t : ℕ} (big : 16≤t) : Goal109 t ⟨2,8,(2,0),(0,-4)⟩ :=
  oneStep109 big (u:=none) (F:=[(1,-4),(-1,-4),(0,-3),(0,-5),(1,-3),(1,-5),(-1,-5)]) (by decide)
    ⟨routeNode109_481 big, routeNode109_473 big, routeNode109_478 big, routeNode109_476 big, routeNode109_482 big, routeNode109_480 big, routeNode109_472 big, True.intro⟩

theorem routeNode109_500 {t : ℕ} (big : 16≤t) : Goal109 t ⟨2,8,(2,0),(0,-3)⟩ :=
  oneStep109 big (u:=none) (F:=[(1,-3),(0,-4),(1,-2),(1,-4),(-1,-2),(-1,-4)]) (by decide)
    ⟨routeNode109_482 big, routeNode109_477 big, routeNode109_483 big, routeNode109_481 big, routeNode109_474 big, routeNode109_473 big, True.intro⟩

theorem routeNode109_501 {t : ℕ} (big : 16≤t) : Goal109 t ⟨2,8,(2,0),(0,-1)⟩ :=
  oneStep109 big (u:=none) (F:=[(-1,-1),(1,-2),(-1,-2)]) (by decide)
    ⟨routeNode109_475 big, routeNode109_483 big, routeNode109_474 big, True.intro⟩

theorem routeNode109_502 {t : ℕ} (big : 16≤t) : Goal109 t ⟨2,8,(2,0),(1,-4)⟩ :=
  oneStep109 big (u:=none) (F:=[(0,-4),(1,-3),(1,-5),(0,-3),(0,-5)]) (by decide)
    ⟨routeNode109_477 big, routeNode109_482 big, routeNode109_480 big, routeNode109_478 big, routeNode109_476 big, True.intro⟩

theorem routeNode109_503 {t : ℕ} (big : 16≤t) : Goal109 t ⟨2,8,(2,0),(1,-3)⟩ :=
  oneStep109 big (u:=none) (F:=[(0,-3),(1,-2),(1,-4),(0,-4)]) (by decide)
    ⟨routeNode109_478 big, routeNode109_483 big, routeNode109_481 big, routeNode109_477 big, True.intro⟩

theorem routeNode109_504 {t : ℕ} (big : 16≤t) : Goal109 t ⟨2,8,(2,0),(1,-2)⟩ :=
  oneStep109 big (u:=none) (F:=[(1,-3),(0,-1),(0,-3)]) (by decide)
    ⟨routeNode109_482 big, routeNode109_479 big, routeNode109_478 big, True.intro⟩

#print axioms routeNode109_504
end OMA.S_oeis_a225551.SolUpper109
