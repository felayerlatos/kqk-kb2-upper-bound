import U109Certificate
import U109Sheet10
namespace OMA.S_oeis_a225551.SolUpper109
open KnightRun Shared SolLower45 SolUpper98
set_option maxHeartbeats 13000000
set_option maxRecDepth 7500

theorem routeNode109_449 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,-1),(-3,-5)⟩ :=
  oneStep109 big (u:=(some (-1,-4))) (F:=[(-4,-5),(-2,-6),(-4,-6)]) (by decide)
    ⟨routeNode109_355 big, routeNode109_356 big, routeNode109_354 big, True.intro⟩

theorem routeNode109_450 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,-1),(-3,-4)⟩ :=
  oneStep109 big (u:=none) (F:=[(-2,-4),(-4,-4),(-3,-3),(-3,-5),(-2,-3),(-4,-3),(-4,-5)]) (by decide)
    ⟨routeNode109_416 big, routeNode109_412 big, routeNode109_415 big, routeNode109_414 big, routeNode109_417 big, routeNode109_413 big, routeNode109_411 big, True.intro⟩

theorem routeNode109_451 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,-1),(-3,-3)⟩ :=
  oneStep109 big (u:=(some (-2,-1))) (F:=[(-3,-4),(-4,-2),(-4,-4)]) (by decide)
    ⟨routeNode109_350 big, routeNode109_349 big, routeNode109_348 big, True.intro⟩

theorem routeNode109_452 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,-1),(-3,-2)⟩ :=
  oneStep109 big (u:=(some (-1,-1))) (F:=[(-4,-2),(-2,-3),(-4,-3)]) (by decide)
    ⟨routeNode109_361 big, routeNode109_365 big, routeNode109_360 big, True.intro⟩

theorem routeNode109_453 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,-1),(-2,-4)⟩ :=
  oneStep109 big (u:=(some (0,-3))) (F:=[(-3,-4),(-1,-5),(-3,-5)]) (by decide)
    ⟨routeNode109_373 big, routeNode109_377 big, routeNode109_372 big, True.intro⟩

theorem routeNode109_454 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,-1),(-2,-3)⟩ :=
  oneStep109 big (u:=(some (-1,-1))) (F:=[(-2,-4),(-3,-2),(-3,-4)]) (by decide)
    ⟨routeNode109_364 big, routeNode109_363 big, routeNode109_362 big, True.intro⟩

theorem routeNode109_455 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,-1),(-2,-2)⟩ :=
  oneStep109 big (u:=(some (0,-1))) (F:=[(-3,-2),(-1,-3),(-3,-3)]) (by decide)
    ⟨routeNode109_385 big, routeNode109_386 big, routeNode109_384 big, True.intro⟩

theorem routeNode109_456 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,-1),(-1,-5)⟩ :=
  oneStep109 big (u:=(some (0,-3))) (F:=[(-1,-6),(-2,-4),(-2,-6)]) (by decide)
    ⟨routeNode109_376 big, routeNode109_375 big, routeNode109_374 big, True.intro⟩

theorem routeNode109_457 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,-1),(-1,-3)⟩ :=
  oneStep109 big (u:=(some (1,-2))) (F:=[(-2,-3),(0,-4),(-2,-4)]) (by decide)
    ⟨routeNode109_391 big, routeNode109_395 big, routeNode109_390 big, True.intro⟩

theorem routeNode109_458 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,-1),(-1,-2)⟩ :=
  oneStep109 big (u:=(some (1,-1))) (F:=[(-2,-2),(0,-3),(-2,-3)]) (by decide)
    ⟨routeNode109_397 big, routeNode109_401 big, routeNode109_396 big, True.intro⟩

theorem routeNode109_459 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,-1),(0,-5)⟩ :=
  oneStep109 big (u:=(some (2,-4))) (F:=[(-1,-5),(1,-6),(-1,-6)]) (by decide)
    ⟨routeNode109_403 big, routeNode109_404 big, routeNode109_402 big, True.intro⟩

theorem routeNode109_460 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,-1),(0,-4)⟩ :=
  oneStep109 big (u:=(some (1,-2))) (F:=[(0,-5),(-1,-3),(-1,-5)]) (by decide)
    ⟨routeNode109_394 big, routeNode109_393 big, routeNode109_392 big, True.intro⟩

theorem routeNode109_461 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,-1),(0,-2)⟩ :=
  oneStep109 big (u:=none) (F:=[(-1,-2),(1,-3),(-1,-3)]) (by decide)
    ⟨routeNode109_419 big, routeNode109_425 big, routeNode109_418 big, True.intro⟩

theorem routeNode109_462 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,-1),(1,-5)⟩ :=
  oneStep109 big (u:=(some (2,-3))) (F:=[(1,-6),(0,-4),(0,-6)]) (by decide)
    ⟨routeNode109_409 big, routeNode109_408 big, routeNode109_407 big, True.intro⟩

theorem routeNode109_463 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,-1),(1,-4)⟩ :=
  oneStep109 big (u:=none) (F:=[(0,-4),(1,-3),(1,-5),(0,-5)]) (by decide)
    ⟨routeNode109_421 big, routeNode109_425 big, routeNode109_423 big, routeNode109_420 big, True.intro⟩

theorem routeNode109_464 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,-1),(1,-3)⟩ :=
  oneStep109 big (u:=none) (F:=[(1,-4),(0,-2),(0,-4)]) (by decide)
    ⟨routeNode109_424 big, routeNode109_422 big, routeNode109_421 big, True.intro⟩

theorem routeNode109_465 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,0),(-3,-3)⟩ :=
  oneStep109 big (u:=none) (F:=[(-2,-3),(-4,-3),(-3,-2),(-3,-4),(-2,-2),(-4,-2),(-4,-4)]) (by decide)
    ⟨routeNode109_433 big, routeNode109_427 big, routeNode109_430 big, routeNode109_429 big, routeNode109_434 big, routeNode109_428 big, routeNode109_426 big, True.intro⟩

theorem routeNode109_466 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,0),(-3,-2)⟩ :=
  oneStep109 big (u:=(some (-2,0))) (F:=[(-3,-3),(-4,-1),(-4,-3)]) (by decide)
    ⟨routeNode109_353 big, routeNode109_352 big, routeNode109_351 big, True.intro⟩

theorem routeNode109_467 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,0),(-3,-1)⟩ :=
  oneStep109 big (u:=(some (-1,0))) (F:=[(-4,-1),(-2,-2),(-4,-2)]) (by decide)
    ⟨routeNode109_367 big, routeNode109_371 big, routeNode109_366 big, True.intro⟩

theorem routeNode109_468 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,0),(-2,-5)⟩ :=
  oneStep109 big (u:=(some (-1,-3))) (F:=[(-2,-6),(-3,-4),(-3,-6)]) (by decide)
    ⟨routeNode109_359 big, routeNode109_358 big, routeNode109_357 big, True.intro⟩

theorem routeNode109_469 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,0),(-2,-3)⟩ :=
  oneStep109 big (u:=(some (0,-2))) (F:=[(-3,-3),(-1,-4),(-3,-4)]) (by decide)
    ⟨routeNode109_379 big, routeNode109_383 big, routeNode109_378 big, True.intro⟩

theorem routeNode109_470 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,0),(-2,-2)⟩ :=
  oneStep109 big (u:=(some (-1,0))) (F:=[(-2,-3),(-3,-1),(-3,-3)]) (by decide)
    ⟨routeNode109_370 big, routeNode109_369 big, routeNode109_368 big, True.intro⟩

theorem routeNode109_471 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,0),(-2,-1)⟩ :=
  oneStep109 big (u:=(some (0,0))) (F:=[(-3,-1),(-1,-2),(-3,-2)]) (by decide)
    ⟨routeNode109_388 big, routeNode109_389 big, routeNode109_387 big, True.intro⟩

theorem routeNode109_472 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,0),(-1,-5)⟩ :=
  oneStep109 big (u:=none) (F:=[(0,-5),(-2,-5),(-1,-4),(-1,-6),(0,-4),(0,-6),(-2,-6)]) (by decide)
    ⟨routeNode109_441 big, routeNode109_432 big, routeNode109_437 big, routeNode109_436 big, routeNode109_442 big, routeNode109_440 big, routeNode109_431 big, True.intro⟩

theorem routeNode109_473 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,0),(-1,-4)⟩ :=
  oneStep109 big (u:=(some (0,-2))) (F:=[(-1,-5),(-2,-3),(-2,-5)]) (by decide)
    ⟨routeNode109_382 big, routeNode109_381 big, routeNode109_380 big, True.intro⟩

theorem routeNode109_474 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,0),(-1,-2)⟩ :=
  oneStep109 big (u:=(some (1,-1))) (F:=[(-2,-2),(0,-3),(-2,-3)]) (by decide)
    ⟨routeNode109_397 big, routeNode109_401 big, routeNode109_396 big, True.intro⟩

theorem routeNode109_475 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,0),(-1,-1)⟩ :=
  oneStep109 big (u:=none) (F:=[(0,-1),(-2,-1),(-1,-2),(-2,-2)]) (by decide)
    ⟨routeNode109_444 big, routeNode109_435 big, routeNode109_438 big, routeNode109_434 big, True.intro⟩

theorem routeNode109_476 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,0),(0,-5)⟩ :=
  oneStep109 big (u:=(some (2,-4))) (F:=[(-1,-5),(1,-6),(-1,-6)]) (by decide)
    ⟨routeNode109_403 big, routeNode109_404 big, routeNode109_402 big, True.intro⟩

theorem routeNode109_477 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,0),(0,-4)⟩ :=
  oneStep109 big (u:=(some (2,-3))) (F:=[(-1,-4),(1,-5),(-1,-5)]) (by decide)
    ⟨routeNode109_406 big, routeNode109_410 big, routeNode109_405 big, True.intro⟩

theorem routeNode109_478 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,0),(0,-3)⟩ :=
  oneStep109 big (u:=(some (1,-1))) (F:=[(0,-4),(-1,-2),(-1,-4)]) (by decide)
    ⟨routeNode109_400 big, routeNode109_399 big, routeNode109_398 big, True.intro⟩

theorem routeNode109_479 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,0),(0,-1)⟩ :=
  oneStep109 big (u:=none) (F:=[(-1,-1),(1,-2),(-1,-2)]) (by decide)
    ⟨routeNode109_439 big, routeNode109_448 big, routeNode109_438 big, True.intro⟩

theorem routeNode109_480 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,0),(1,-5)⟩ :=
  oneStep109 big (u:=(some (2,-3))) (F:=[(1,-6),(0,-4),(0,-6)]) (by decide)
    ⟨routeNode109_409 big, routeNode109_408 big, routeNode109_407 big, True.intro⟩

theorem routeNode109_481 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,0),(1,-4)⟩ :=
  oneStep109 big (u:=none) (F:=[(0,-4),(1,-3),(1,-5),(0,-3),(0,-5)]) (by decide)
    ⟨routeNode109_442 big, routeNode109_447 big, routeNode109_445 big, routeNode109_443 big, routeNode109_441 big, True.intro⟩

theorem routeNode109_482 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,0),(1,-3)⟩ :=
  oneStep109 big (u:=none) (F:=[(0,-3),(1,-2),(1,-4),(0,-4)]) (by decide)
    ⟨routeNode109_443 big, routeNode109_448 big, routeNode109_446 big, routeNode109_442 big, True.intro⟩

theorem routeNode109_483 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,9,(2,0),(1,-2)⟩ :=
  oneStep109 big (u:=none) (F:=[(1,-3),(0,-1),(0,-3)]) (by decide)
    ⟨routeNode109_447 big, routeNode109_444 big, routeNode109_443 big, True.intro⟩

theorem routeNode109_484 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,9,(2,1),(1,-3)⟩ :=
  oneStep109 big (u:=(some (2,-1))) (F:=[(1,-4),(0,-2),(0,-4)]) (by decide)
    ⟨routeNode109_424 big, routeNode109_422 big, routeNode109_421 big, True.intro⟩

theorem routeNode109_485 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,9,(2,1),(1,-2)⟩ :=
  oneStep109 big (u:=(some (2,0))) (F:=[(1,-3),(0,-1),(0,-3)]) (by decide)
    ⟨routeNode109_447 big, routeNode109_444 big, routeNode109_443 big, True.intro⟩

#print axioms routeNode109_485
end OMA.S_oeis_a225551.SolUpper109
