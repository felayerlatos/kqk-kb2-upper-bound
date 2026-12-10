import SolRing
import U100CornerPart00
import U100CornerPart01
import U100Track

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolHandoff.RingCert
set_option maxHeartbeats 3000000
set_option linter.unnecessarySeqFocus false

theorem cornerNode100_489 {n : ℕ} (big : 17<n) : Win n 8 (6,6) (1,5) (2,1) := by
  exact checkMove (k:=7) big (6,6) (1,5) (2,1) (6,6) (1,3) [(2,0),(3,0),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_407 big),⟨(cornerNode100_417 big),⟨(cornerNode100_488 big),True.intro⟩⟩⟩
theorem cornerNode100_490 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (1,3) (2,0) := by
  exact checkMove (k:=1) big (3,3) (1,3) (2,0) (3,2) (1,3) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_390 big),True.intro⟩
theorem cornerNode100_491 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (1,3) (3,0) := by
  exact checkMove (k:=2) big (3,3) (1,3) (3,0) (3,2) (1,3) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_473 big),True.intro⟩
theorem cornerNode100_492 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (1,3) (2,1) := by
  exact checkMove (k:=3) big (4,4) (1,3) (2,1) (3,3) (1,3) [(2,0),(3,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_490 big) (by decide : 2≤3)),⟨(cornerNode100_491 big),True.intro⟩⟩
theorem cornerNode100_493 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (1,3) (2,0) := by
  exact checkMove (k:=5) big (5,5) (1,3) (2,0) (4,4) (1,3) [(2,1),(3,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_492 big) (by decide : 4≤5)),⟨(cornerNode100_389 big),True.intro⟩⟩
theorem cornerNode100_494 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (1,3) (4,1) := by
  exact checkMove (k:=4) big (4,4) (1,3) (4,1) (4,3) (1,3) [(3,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_474 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_475 big) (by decide : 3≤4)),⟨(cornerNode100_485 big),True.intro⟩⟩⟩
theorem cornerNode100_495 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (4,4) (2,0) := by
  simpa [Prod.swap] using (p883 big)
theorem cornerNode100_497 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (4,3) (2,0) := by
  simpa [Prod.swap] using (p885 big)
theorem cornerNode100_498 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (4,3) (2,0) := by
  simpa [Prod.swap] using (p886 big)
theorem cornerNode100_500 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (4,3) (3,1) := by
  simpa [Prod.swap] using (p888 big)
theorem cornerNode100_501 {n : ℕ} (big : 17<n) : Win n 1 (6,2) (4,3) (6,0) := by
  simpa [Prod.swap] using (p1095 big)
theorem cornerNode100_502 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (4,3) (5,0) := by
  exact checkMove (k:=1) big (5,3) (4,3) (5,0) (6,2) (4,3) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_501 big),True.intro⟩
theorem cornerNode100_503 {n : ℕ} (big : 17<n) : Win n 1 (6,2) (4,4) (6,0) := by
  simpa [Prod.swap] using (p891 big)
theorem cornerNode100_504 {n : ℕ} (big : 17<n) : Win n 2 (6,2) (4,3) (5,0) := by
  simpa [Prod.swap] using (p892 big)
theorem cornerNode100_505 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (4,3) (6,0) := by
  simpa [Prod.swap] using (p893 big)
theorem cornerNode100_506 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (4,3) (5,1) := by
  simpa [Prod.swap] using (p894 big)
theorem cornerNode100_507 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (1,3) (4,2) := by
  exact checkMove (k:=4) big (4,4) (1,3) (4,2) (4,4) (4,3) [(3,1),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_500 big),⟨(cornerNode100_506 big),True.intro⟩⟩
theorem cornerNode100_508 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (1,3) (3,2) := by
  exact checkMove (k:=5) big (5,5) (1,3) (3,2) (4,4) (1,3) [(2,1),(4,1),(4,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_492 big) (by decide : 4≤5)),⟨(cornerNode100_494 big),⟨(cornerNode100_507 big),True.intro⟩⟩⟩
theorem cornerNode100_509 {n : ℕ} (big : 17<n) : Win n 7 (5,5) (1,5) (2,1) := by
  exact checkMove (k:=6) big (5,5) (1,5) (2,1) (5,5) (1,3) [(2,0),(3,0),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_493 big),⟨(cornerNode100_406 big),⟨(cornerNode100_508 big),True.intro⟩⟩⟩
theorem cornerNode100_510 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (1,4) (3,0) := by
  exact checkMove (k:=0) big (2,2) (1,4) (3,0) (2,2) (5,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_511 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (1,4) (2,0) := by
  exact checkMove (k:=1) big (3,3) (1,4) (2,0) (2,2) (1,4) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_510 big),True.intro⟩
theorem cornerNode100_512 {n : ℕ} (big : 17<n) : Win n 4 (3,3) (1,4) (3,0) := by
  exact checkMove (k:=3) big (3,3) (1,4) (3,0) (3,3) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_191 big) (by decide : 2≤3)),True.intro⟩
theorem cornerNode100_513 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (1,1) (3,0) := by
  exact checkMove (k:=1) big (3,3) (1,1) (3,0) (3,2) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_175 big),True.intro⟩
theorem cornerNode100_514 {n : ℕ} (big : 17<n) : Win n 4 (3,3) (1,4) (3,1) := by
  exact checkMove (k:=3) big (3,3) (1,4) (3,1) (3,3) (1,1) [(3,0),(4,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_513 big) (by decide : 2≤3)),⟨(liftBudget (cornerNode100_191 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_515 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (1,4) (2,1) := by
  exact checkMove (k:=4) big (4,4) (1,4) (2,1) (3,3) (1,4) [(2,0),(3,0),(3,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_511 big) (by decide : 2≤4)),⟨(cornerNode100_512 big),⟨(cornerNode100_514 big),True.intro⟩⟩⟩
theorem cornerNode100_516 {n : ℕ} (big : 17<n) : Win n 4 (3,3) (1,4) (2,1) := by
  exact checkMove (k:=3) big (3,3) (1,4) (2,1) (3,3) (1,3) [(2,0),(3,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_490 big) (by decide : 2≤3)),⟨(cornerNode100_491 big),True.intro⟩⟩
theorem cornerNode100_517 {n : ℕ} (big : 17<n) : Win n 1 (4,2) (1,4) (3,0) := by
  exact checkMove (k:=0) big (4,2) (1,4) (3,0) (4,2) (1,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_518 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (1,4) (4,0) := by
  exact checkMove (k:=1) big (3,3) (1,4) (4,0) (4,2) (1,4) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_517 big),True.intro⟩
theorem cornerNode100_519 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (1,4) (3,1) := by
  exact checkMove (k:=4) big (4,4) (1,4) (3,1) (3,3) (1,4) [(2,0),(2,1),(3,0),(4,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_511 big) (by decide : 2≤4)),⟨(cornerNode100_516 big),⟨(cornerNode100_512 big),⟨(liftBudget (cornerNode100_518 big) (by decide : 2≤4)),True.intro⟩⟩⟩⟩
theorem cornerNode100_520 {n : ℕ} (big : 17<n) : Win n 6 (4,4) (1,5) (2,2) := by
  exact checkMove (k:=5) big (4,4) (1,5) (2,2) (4,4) (1,4) [(2,1),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_515 big),⟨(cornerNode100_519 big),True.intro⟩⟩
theorem cornerNode100_521 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (1,2) (3,1) := by
  exact checkMove (k:=2) big (4,3) (1,2) (3,1) (4,3) (1,1) [(3,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_176 big),⟨(cornerNode100_196 big),True.intro⟩⟩
theorem cornerNode100_522 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (6,2) (4,1) := by
  exact checkMove (k:=2) big (4,3) (6,2) (4,1) (4,3) (6,1) [(3,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_478 big),⟨(cornerNode100_481 big),True.intro⟩⟩
theorem cornerNode100_523 {n : ℕ} (big : 17<n) : Win n 4 (4,3) (1,2) (5,0) := by
  exact checkMove (k:=3) big (4,3) (1,2) (5,0) (4,3) (6,2) [(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_522 big),True.intro⟩
theorem cornerNode100_524 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (6,7) (4,0) := by
  exact checkMove (k:=2) big (4,3) (6,7) (4,0) (4,3) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_478 big),True.intro⟩
theorem cornerNode100_525 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (6,7) (4,1) := by
  exact checkMove (k:=2) big (4,3) (6,7) (4,1) (4,3) (6,1) [(3,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_478 big),⟨(cornerNode100_481 big),True.intro⟩⟩
theorem cornerNode100_526 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (6,7) (5,0) := by
  exact checkMove (k:=1) big (4,3) (6,7) (5,0) (4,2) (6,7) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_145 big),True.intro⟩
theorem cornerNode100_527 {n : ℕ} (big : 17<n) : Win n 4 (4,3) (1,2) (5,1) := by
  exact checkMove (k:=3) big (4,3) (1,2) (5,1) (4,3) (6,7) [(4,0),(4,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_524 big),⟨(cornerNode100_525 big),⟨(liftBudget (cornerNode100_526 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_528 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (1,2) (4,1) := by
  exact checkMove (k:=4) big (4,4) (1,2) (4,1) (4,3) (1,2) [(3,1),(4,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_521 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_147 big) (by decide : 3≤4)),⟨(cornerNode100_523 big),⟨(cornerNode100_527 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_529 {n : ℕ} (big : 17<n) : Win n 6 (4,4) (1,5) (3,2) := by
  exact checkMove (k:=5) big (4,4) (1,5) (3,2) (4,4) (1,2) [(3,1),(4,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_386 big) (by decide : 4≤5)),⟨(cornerNode100_528 big),True.intro⟩⟩
theorem cornerNode100_530 {n : ℕ} (big : 17<n) : Win n 7 (5,5) (1,5) (2,3) := by
  exact checkMove (k:=6) big (5,5) (1,5) (2,3) (4,4) (1,5) [(2,2),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_520 big),⟨(cornerNode100_529 big),True.intro⟩⟩
theorem cornerNode100_531 {n : ℕ} (big : 17<n) : Win n 5 (5,5) (1,2) (2,0) := by
  exact checkMove (k:=4) big (5,5) (1,2) (2,0) (4,4) (1,2) [(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_386 big),True.intro⟩
theorem cornerNode100_532 {n : ℕ} (big : 17<n) : Win n 3 (5,4) (2,1) (4,0) := by
  exact checkMove (k:=2) big (5,4) (2,1) (4,0) (4,3) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_152 big),True.intro⟩
theorem cornerNode100_533 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (2,1) (5,0) := by
  simpa [Prod.swap] using (swapWin (p1621 big))
theorem cornerNode100_534 {n : ℕ} (big : 17<n) : Win n 1 (7,2) (2,1) (6,0) := by
  exact checkMove (k:=0) big (7,2) (2,1) (6,0) (7,2) (6,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_535 {n : ℕ} (big : 17<n) : Win n 1 (7,2) (2,1) (8,0) := by
  exact checkMove (k:=0) big (7,2) (2,1) (8,0) (7,2) (8,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_536 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (2,1) (7,0) := by
  exact checkMove (k:=1) big (6,3) (2,1) (7,0) (7,2) (2,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_534 big),⟨(cornerNode100_535 big),True.intro⟩⟩
theorem cornerNode100_537 {n : ℕ} (big : 17<n) : Win n 3 (5,4) (2,1) (6,0) := by
  exact checkMove (k:=2) big (5,4) (2,1) (6,0) (6,3) (2,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_533 big),⟨(cornerNode100_536 big),True.intro⟩⟩
theorem cornerNode100_538 {n : ℕ} (big : 17<n) : Win n 4 (5,5) (2,1) (5,0) := by
  exact checkMove (k:=3) big (5,5) (2,1) (5,0) (5,4) (2,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_532 big),⟨(cornerNode100_537 big),True.intro⟩⟩
theorem cornerNode100_539 {n : ℕ} (big : 17<n) : Win n 5 (5,5) (1,2) (4,0) := by
  exact checkMove (k:=4) big (5,5) (1,2) (4,0) (5,5) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_538 big),True.intro⟩
theorem cornerNode100_540 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (2,1) (4,0) := by
  simpa [Prod.swap] using (p974 big)
theorem cornerNode100_541 {n : ℕ} (big : 17<n) : Win n 1 (6,2) (2,1) (5,0) := by
  simpa [Prod.swap] using (p975 big)
theorem cornerNode100_542 {n : ℕ} (big : 17<n) : Win n 1 (6,2) (2,1) (7,0) := by
  simpa [Prod.swap] using (p976 big)
theorem cornerNode100_543 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (2,1) (6,0) := by
  simpa [Prod.swap] using (p977 big)
theorem cornerNode100_544 {n : ℕ} (big : 17<n) : Win n 3 (4,4) (2,1) (5,0) := by
  exact checkMove (k:=2) big (4,4) (2,1) (5,0) (5,3) (2,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_540 big),⟨(cornerNode100_543 big),True.intro⟩⟩
theorem cornerNode100_545 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (1,2) (4,0) := by
  exact checkMove (k:=3) big (4,4) (1,2) (4,0) (4,4) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_544 big),True.intro⟩
theorem cornerNode100_546 {n : ℕ} (big : 17<n) : Win n 1 (3,2) (1,7) (3,0) := by
  exact checkMove (k:=0) big (3,2) (1,7) (3,0) (3,2) (1,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_547 {n : ℕ} (big : 17<n) : Win n 2 (3,2) (6,2) (2,0) := by
  exact checkMove (k:=1) big (3,2) (6,2) (2,0) (3,2) (1,7) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_546 big),True.intro⟩
theorem cornerNode100_548 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (6,2) (3,0) := by
  exact checkMove (k:=2) big (3,3) (6,2) (3,0) (3,2) (6,2) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_547 big),True.intro⟩
theorem cornerNode100_549 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (5,1) (2,0) := by
  exact checkMove (k:=0) big (2,2) (5,1) (2,0) (2,2) (2,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_550 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (5,1) (3,0) := by
  exact checkMove (k:=1) big (3,3) (5,1) (3,0) (2,2) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_549 big),True.intro⟩
theorem cornerNode100_551 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (6,2) (3,1) := by
  exact checkMove (k:=2) big (3,3) (6,2) (3,1) (3,3) (5,1) [(2,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_378 big),⟨(cornerNode100_550 big),True.intro⟩⟩
theorem cornerNode100_552 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (7,1) (4,0) := by
  exact checkMove (k:=1) big (3,3) (7,1) (4,0) (4,2) (7,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_447 big),⟨(cornerNode100_448 big),True.intro⟩⟩
theorem cornerNode100_553 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (6,2) (5,0) := by
  exact checkMove (k:=2) big (3,3) (6,2) (5,0) (3,3) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_552 big),True.intro⟩
theorem cornerNode100_554 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (6,2) (4,1) := by
  exact checkMove (k:=3) big (4,4) (6,2) (4,1) (3,3) (6,2) [(3,0),(3,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_548 big),⟨(cornerNode100_551 big),⟨(cornerNode100_553 big),True.intro⟩⟩⟩
theorem cornerNode100_555 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (1,2) (5,0) := by
  exact checkMove (k:=4) big (4,4) (1,2) (5,0) (4,4) (6,2) [(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_554 big),True.intro⟩
theorem cornerNode100_556 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (1,2) (4,0) := by
  exact checkMove (k:=2) big (5,3) (1,2) (4,0) (4,2) (1,2) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_146 big),True.intro⟩
theorem cornerNode100_557 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (2,1) (5,0) := by
  exact checkMove (k:=1) big (5,3) (2,1) (5,0) (5,2) (2,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_150 big),⟨(cornerNode100_151 big),True.intro⟩⟩
theorem cornerNode100_558 {n : ℕ} (big : 17<n) : Win n 4 (5,3) (1,2) (4,1) := by
  exact checkMove (k:=3) big (5,3) (1,2) (4,1) (5,3) (2,1) [(4,0),(5,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_540 big) (by decide : 2≤3)),⟨(liftBudget (cornerNode100_557 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_559 {n : ℕ} (big : 17<n) : Win n 1 (5,2) (2,1) (5,0) := by
  exact checkMove (k:=0) big (5,2) (2,1) (5,0) (5,2) (1,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_560 {n : ℕ} (big : 17<n) : Win n 2 (5,2) (1,2) (4,0) := by
  exact checkMove (k:=1) big (5,2) (1,2) (4,0) (5,2) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_559 big),True.intro⟩
theorem cornerNode100_561 {n : ℕ} (big : 17<n) : Win n 1 (5,2) (7,8) (5,0) := by
  exact checkMove (k:=0) big (5,2) (7,8) (5,0) (5,2) (7,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_562 {n : ℕ} (big : 17<n) : Win n 2 (5,2) (1,2) (6,0) := by
  exact checkMove (k:=1) big (5,2) (1,2) (6,0) (5,2) (7,8) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_561 big),True.intro⟩
theorem cornerNode100_563 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (1,2) (5,0) := by
  exact checkMove (k:=2) big (5,3) (1,2) (5,0) (5,2) (1,2) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_560 big),⟨(cornerNode100_562 big),True.intro⟩⟩
theorem cornerNode100_564 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (7,2) (5,1) := by
  exact checkMove (k:=2) big (5,3) (7,2) (5,1) (5,3) (7,1) [(4,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_449 big),⟨(cornerNode100_452 big),True.intro⟩⟩
theorem cornerNode100_565 {n : ℕ} (big : 17<n) : Win n 4 (5,3) (1,2) (6,0) := by
  exact checkMove (k:=3) big (5,3) (1,2) (6,0) (5,3) (7,2) [(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_564 big),True.intro⟩
theorem cornerNode100_566 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (7,8) (5,0) := by
  exact checkMove (k:=2) big (5,3) (7,8) (5,0) (5,3) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_449 big),True.intro⟩
theorem cornerNode100_567 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (7,8) (5,1) := by
  exact checkMove (k:=2) big (5,3) (7,8) (5,1) (5,3) (7,1) [(4,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_449 big),⟨(cornerNode100_452 big),True.intro⟩⟩
theorem cornerNode100_568 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (7,8) (6,0) := by
  exact checkMove (k:=1) big (5,3) (7,8) (6,0) (5,2) (7,8) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_561 big),True.intro⟩
theorem cornerNode100_569 {n : ℕ} (big : 17<n) : Win n 4 (5,3) (1,2) (6,1) := by
  exact checkMove (k:=3) big (5,3) (1,2) (6,1) (5,3) (7,8) [(5,0),(5,1),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_566 big),⟨(cornerNode100_567 big),⟨(liftBudget (cornerNode100_568 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_570 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (1,2) (5,1) := by
  exact checkMove (k:=4) big (4,4) (1,2) (5,1) (5,3) (1,2) [(4,0),(4,1),(5,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_556 big) (by decide : 3≤4)),⟨(cornerNode100_558 big),⟨(liftBudget (cornerNode100_563 big) (by decide : 3≤4)),⟨(cornerNode100_565 big),⟨(cornerNode100_569 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_571 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (1,2) (4,1) := by
  exact checkMove (k:=5) big (5,5) (1,2) (4,1) (4,4) (1,2) [(3,1),(4,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_386 big) (by decide : 4≤5)),⟨(liftBudget (cornerNode100_545 big) (by decide : 4≤5)),⟨(cornerNode100_555 big),⟨(cornerNode100_570 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_572 {n : ℕ} (big : 17<n) : Win n 7 (5,5) (1,5) (3,1) := by
  exact checkMove (k:=6) big (5,5) (1,5) (3,1) (5,5) (1,2) [(2,0),(4,0),(4,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_531 big) (by decide : 5≤6)),⟨(liftBudget (cornerNode100_539 big) (by decide : 5≤6)),⟨(cornerNode100_571 big),True.intro⟩⟩⟩
theorem cornerNode100_573 {n : ℕ} (big : 17<n) : Win n 7 (5,5) (1,5) (3,2) := by
  exact checkMove (k:=6) big (5,5) (1,5) (3,2) (5,5) (1,3) [(2,1),(4,1),(4,2)]
    (by decide) (by decide) ⟨(cornerNode100_398 big),⟨(cornerNode100_471 big),⟨(cornerNode100_487 big),True.intro⟩⟩⟩
theorem cornerNode100_574 {n : ℕ} (big : 17<n) : Win n 8 (6,6) (1,5) (2,2) := by
  exact checkMove (k:=7) big (6,6) (1,5) (2,2) (5,5) (1,5) [(2,1),(2,3),(3,1),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_509 big),⟨(cornerNode100_530 big),⟨(cornerNode100_572 big),⟨(cornerNode100_573 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_575 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (1,5) (2,0) := by
  exact checkMove (k:=1) big (3,3) (1,5) (2,0) (3,2) (1,5) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_156 big),True.intro⟩
theorem cornerNode100_576 {n : ℕ} (big : 17<n) : Win n 4 (3,3) (1,5) (3,0) := by
  exact checkMove (k:=3) big (3,3) (1,5) (3,0) (3,3) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_191 big) (by decide : 2≤3)),True.intro⟩
theorem cornerNode100_577 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (5,4) (3,0) := by
  exact checkMove (k:=2) big (3,3) (5,4) (3,0) (3,3) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_378 big),True.intro⟩
theorem cornerNode100_578 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (5,4) (3,1) := by
  exact checkMove (k:=2) big (3,3) (5,4) (3,1) (3,3) (5,1) [(2,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_378 big),⟨(cornerNode100_550 big),True.intro⟩⟩
theorem cornerNode100_579 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (5,4) (4,0) := by
  exact checkMove (k:=1) big (3,3) (5,4) (4,0) (3,2) (5,4) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_458 big),True.intro⟩
theorem cornerNode100_580 {n : ℕ} (big : 17<n) : Win n 4 (3,3) (1,0) (4,1) := by
  exact checkMove (k:=3) big (3,3) (1,0) (4,1) (3,3) (5,4) [(3,0),(3,1),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_577 big),⟨(cornerNode100_578 big),⟨(liftBudget (cornerNode100_579 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_581 {n : ℕ} (big : 17<n) : Win n 5 (3,3) (1,5) (3,1) := by
  exact checkMove (k:=4) big (3,3) (1,5) (3,1) (3,3) (1,0) [(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_580 big),True.intro⟩
theorem cornerNode100_582 {n : ℕ} (big : 17<n) : Win n 6 (4,4) (1,5) (2,1) := by
  exact checkMove (k:=5) big (4,4) (1,5) (2,1) (3,3) (1,5) [(2,0),(3,0),(3,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_575 big) (by decide : 2≤5)),⟨(liftBudget (cornerNode100_576 big) (by decide : 4≤5)),⟨(cornerNode100_581 big),True.intro⟩⟩⟩
theorem cornerNode100_583 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (1,3) (2,0) := by
  exact checkMove (k:=1) big (4,3) (1,3) (2,0) (3,2) (1,3) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_390 big),True.intro⟩
theorem cornerNode100_584 {n : ℕ} (big : 17<n) : Win n 4 (4,3) (1,4) (2,1) := by
  exact checkMove (k:=3) big (4,3) (1,4) (2,1) (4,3) (1,3) [(2,0),(3,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_583 big) (by decide : 2≤3)),⟨(cornerNode100_474 big),True.intro⟩⟩
theorem cornerNode100_585 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (1,4) (3,1) := by
  exact checkMove (k:=2) big (4,3) (1,4) (3,1) (4,3) (1,1) [(3,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_176 big),⟨(cornerNode100_196 big),True.intro⟩⟩
theorem cornerNode100_586 {n : ℕ} (big : 17<n) : Win n 5 (4,3) (1,5) (2,2) := by
  exact checkMove (k:=4) big (4,3) (1,5) (2,2) (4,3) (1,4) [(2,1),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_584 big),⟨(liftBudget (cornerNode100_585 big) (by decide : 3≤4)),True.intro⟩⟩
theorem cornerNode100_587 {n : ℕ} (big : 17<n) : Win n 6 (4,4) (1,5) (2,3) := by
  exact checkMove (k:=5) big (4,4) (1,5) (2,3) (4,3) (1,5) [(2,2)]
    (by decide) (by decide) ⟨(cornerNode100_586 big),True.intro⟩
theorem cornerNode100_588 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (1,2) (3,1) := by
  exact checkMove (k:=2) big (3,3) (1,2) (3,1) (3,3) (1,1) [(3,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_513 big),⟨(cornerNode100_191 big),True.intro⟩⟩
theorem cornerNode100_589 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (1,2) (2,0) := by
  exact checkMove (k:=4) big (4,4) (1,2) (2,0) (3,3) (1,2) [(3,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_588 big) (by decide : 3≤4)),True.intro⟩
theorem cornerNode100_590 {n : ℕ} (big : 17<n) : Win n 6 (4,4) (1,5) (3,1) := by
  exact checkMove (k:=5) big (4,4) (1,5) (3,1) (4,4) (1,2) [(2,0),(4,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_589 big),⟨(liftBudget (cornerNode100_545 big) (by decide : 4≤5)),⟨(cornerNode100_528 big),True.intro⟩⟩⟩
theorem cornerNode100_591 {n : ℕ} (big : 17<n) : Win n 7 (5,5) (1,5) (2,2) := by
  exact checkMove (k:=6) big (5,5) (1,5) (2,2) (4,4) (1,5) [(2,1),(2,3),(3,1),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_582 big),⟨(cornerNode100_587 big),⟨(cornerNode100_590 big),⟨(cornerNode100_529 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_592 {n : ℕ} (big : 17<n) : Win n 6 (5,4) (1,5) (2,3) := by
  exact checkMove (k:=5) big (5,4) (1,5) (2,3) (4,3) (1,5) [(2,2)]
    (by decide) (by decide) ⟨(cornerNode100_586 big),True.intro⟩
theorem cornerNode100_593 {n : ℕ} (big : 17<n) : Win n 7 (5,5) (1,5) (3,4) := by
  exact checkMove (k:=6) big (5,5) (1,5) (3,4) (5,4) (1,5) [(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_592 big),True.intro⟩
theorem cornerNode100_594 {n : ℕ} (big : 17<n) : Win n 8 (6,6) (1,5) (2,3) := by
  exact checkMove (k:=7) big (6,6) (1,5) (2,3) (5,5) (1,5) [(2,2),(3,2),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_591 big),⟨(cornerNode100_573 big),⟨(cornerNode100_593 big),True.intro⟩⟩⟩
theorem cornerNode100_595 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (5,1) (0,0) := by
  exact checkMove (k:=0) big (2,2) (5,1) (0,0) (2,2) (1,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_596 {n : ℕ} (big : 17<n) : Win n 2 (3,2) (5,1) (1,0) := by
  exact checkMove (k:=1) big (3,2) (5,1) (1,0) (2,2) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_595 big),⟨(cornerNode100_549 big),True.intro⟩⟩
theorem cornerNode100_597 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (5,1) (0,0) := by
  exact checkMove (k:=2) big (4,3) (5,1) (0,0) (3,2) (5,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_596 big),True.intro⟩
theorem cornerNode100_598 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (5,1) (2,0) := by
  exact checkMove (k:=2) big (4,3) (5,1) (2,0) (4,3) (0,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_143 big),True.intro⟩
theorem cornerNode100_599 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (5,1) (1,0) := by
  exact checkMove (k:=3) big (5,4) (5,1) (1,0) (4,3) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_597 big),⟨(cornerNode100_598 big),True.intro⟩⟩
theorem cornerNode100_600 {n : ℕ} (big : 17<n) : Win n 5 (6,5) (5,1) (0,0) := by
  exact checkMove (k:=4) big (6,5) (5,1) (0,0) (5,4) (5,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_599 big),True.intro⟩
theorem cornerNode100_601 {n : ℕ} (big : 17<n) : Win n 3 (5,4) (0,1) (2,0) := by
  exact checkMove (k:=2) big (5,4) (0,1) (2,0) (4,3) (0,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_143 big),True.intro⟩
theorem cornerNode100_602 {n : ℕ} (big : 17<n) : Win n 1 (5,2) (0,1) (4,0) := by
  exact checkMove (k:=0) big (5,2) (0,1) (4,0) (5,2) (4,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_603 {n : ℕ} (big : 17<n) : Win n 1 (5,2) (0,1) (6,0) := by
  exact checkMove (k:=0) big (5,2) (0,1) (6,0) (5,2) (6,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_604 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (0,1) (5,0) := by
  exact checkMove (k:=1) big (4,3) (0,1) (5,0) (5,2) (0,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_602 big),⟨(cornerNode100_603 big),True.intro⟩⟩
theorem cornerNode100_605 {n : ℕ} (big : 17<n) : Win n 3 (5,4) (0,1) (4,0) := by
  exact checkMove (k:=2) big (5,4) (0,1) (4,0) (4,3) (0,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_143 big),⟨(cornerNode100_604 big),True.intro⟩⟩
theorem cornerNode100_606 {n : ℕ} (big : 17<n) : Win n 4 (6,5) (0,1) (3,0) := by
  exact checkMove (k:=3) big (6,5) (0,1) (3,0) (5,4) (0,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_601 big),⟨(cornerNode100_605 big),True.intro⟩⟩
theorem cornerNode100_607 {n : ℕ} (big : 17<n) : Win n 5 (6,5) (5,1) (2,0) := by
  exact checkMove (k:=4) big (6,5) (5,1) (2,0) (6,5) (0,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_606 big),True.intro⟩
theorem cornerNode100_608 {n : ℕ} (big : 17<n) : Win n 6 (7,6) (5,1) (1,0) := by
  exact checkMove (k:=5) big (7,6) (5,1) (1,0) (6,5) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_600 big),⟨(cornerNode100_607 big),True.intro⟩⟩
theorem cornerNode100_609 {n : ℕ} (big : 17<n) : Win n 6 (7,6) (5,1) (3,0) := by
  exact checkMove (k:=5) big (7,6) (5,1) (3,0) (6,5) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_607 big),True.intro⟩
theorem cornerNode100_610 {n : ℕ} (big : 17<n) : Win n 7 (7,6) (1,5) (2,0) := by
  exact checkMove (k:=6) big (7,6) (1,5) (2,0) (7,6) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_608 big),⟨(cornerNode100_609 big),True.intro⟩⟩
theorem cornerNode100_611 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (1,2) (3,1) := by
  exact checkMove (k:=3) big (5,4) (1,2) (3,1) (4,3) (1,2) [(2,0),(4,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_144 big),⟨(cornerNode100_147 big),⟨(cornerNode100_153 big),True.intro⟩⟩⟩
theorem cornerNode100_612 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (1,3) (2,0) := by
  exact checkMove (k:=4) big (5,4) (1,3) (2,0) (5,4) (1,2) [(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_611 big),True.intro⟩
theorem cornerNode100_613 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (1,3) (2,1) := by
  exact checkMove (k:=5) big (6,5) (1,3) (2,1) (5,4) (1,3) [(2,0),(3,0),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_612 big),⟨(cornerNode100_418 big),⟨(cornerNode100_419 big),True.intro⟩⟩⟩
theorem cornerNode100_614 {n : ℕ} (big : 17<n) : Win n 4 (6,5) (2,1) (5,0) := by
  exact checkMove (k:=3) big (6,5) (2,1) (5,0) (5,4) (2,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_532 big),⟨(cornerNode100_537 big),True.intro⟩⟩
theorem cornerNode100_615 {n : ℕ} (big : 17<n) : Win n 5 (6,5) (1,1) (4,0) := by
  exact checkMove (k:=4) big (6,5) (1,1) (4,0) (6,5) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_614 big),True.intro⟩
theorem cornerNode100_616 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (1,3) (3,0) := by
  exact checkMove (k:=5) big (6,5) (1,3) (3,0) (6,5) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_615 big),True.intro⟩
theorem cornerNode100_617 {n : ℕ} (big : 17<n) : Win n 7 (7,6) (1,3) (2,0) := by
  exact checkMove (k:=6) big (7,6) (1,3) (2,0) (6,5) (1,3) [(2,1),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_613 big),⟨(cornerNode100_616 big),True.intro⟩⟩
theorem cornerNode100_618 {n : ℕ} (big : 17<n) : Win n 4 (6,5) (1,1) (3,0) := by
  exact checkMove (k:=3) big (6,5) (1,1) (3,0) (5,4) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_409 big),True.intro⟩
theorem cornerNode100_619 {n : ℕ} (big : 17<n) : Win n 4 (6,5) (1,1) (5,0) := by
  exact checkMove (k:=3) big (6,5) (1,1) (5,0) (5,4) (1,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_409 big),⟨(cornerNode100_414 big),True.intro⟩⟩
theorem cornerNode100_620 {n : ℕ} (big : 17<n) : Win n 5 (7,6) (1,1) (4,0) := by
  exact checkMove (k:=4) big (7,6) (1,1) (4,0) (6,5) (1,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_618 big),⟨(cornerNode100_619 big),True.intro⟩⟩
theorem cornerNode100_621 {n : ℕ} (big : 17<n) : Win n 7 (7,6) (1,3) (3,0) := by
  exact checkMove (k:=6) big (7,6) (1,3) (3,0) (7,6) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_620 big) (by decide : 5≤6)),True.intro⟩
theorem cornerNode100_622 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (1,3) (4,1) := by
  exact checkMove (k:=5) big (6,5) (1,3) (4,1) (5,4) (1,3) [(3,0),(3,2),(4,2),(5,0),(5,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_418 big),⟨(cornerNode100_419 big),⟨(cornerNode100_433 big),⟨(cornerNode100_438 big),⟨(cornerNode100_457 big),⟨(cornerNode100_470 big),True.intro⟩⟩⟩⟩⟩⟩
theorem cornerNode100_623 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (1,3) (4,2) := by
  exact checkMove (k:=5) big (6,5) (1,3) (4,2) (5,4) (1,3) [(3,2),(4,1),(5,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_419 big),⟨(cornerNode100_486 big),⟨(cornerNode100_457 big),⟨(cornerNode100_470 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_624 {n : ℕ} (big : 17<n) : Win n 7 (7,6) (1,3) (3,2) := by
  exact checkMove (k:=6) big (7,6) (1,3) (3,2) (6,5) (1,3) [(2,1),(4,1),(4,2)]
    (by decide) (by decide) ⟨(cornerNode100_613 big),⟨(cornerNode100_622 big),⟨(cornerNode100_623 big),True.intro⟩⟩⟩
theorem cornerNode100_625 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (1,5) (2,1) := by
  exact checkMove (k:=7) big (7,6) (1,5) (2,1) (7,6) (1,3) [(2,0),(3,0),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_617 big),⟨(cornerNode100_621 big),⟨(cornerNode100_624 big),True.intro⟩⟩⟩
theorem cornerNode100_626 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (1,4) (2,1) := by
  exact checkMove (k:=7) big (7,6) (1,4) (2,1) (7,6) (1,3) [(2,0),(3,0),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_617 big),⟨(cornerNode100_621 big),⟨(cornerNode100_624 big),True.intro⟩⟩⟩
theorem cornerNode100_627 {n : ℕ} (big : 17<n) : Win n 6 (7,6) (0,1) (3,0) := by
  exact checkMove (k:=5) big (7,6) (0,1) (3,0) (7,6) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_620 big),True.intro⟩
theorem cornerNode100_628 {n : ℕ} (big : 17<n) : Win n 7 (7,6) (1,2) (2,0) := by
  exact checkMove (k:=6) big (7,6) (1,2) (2,0) (7,6) (0,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_627 big),True.intro⟩
theorem cornerNode100_629 {n : ℕ} (big : 17<n) : Win n 3 (5,4) (2,1) (5,0) := by
  simpa [Prod.swap] using (swapWin (p1253 big))
theorem cornerNode100_630 {n : ℕ} (big : 17<n) : Win n 4 (6,5) (2,1) (4,0) := by
  exact checkMove (k:=3) big (6,5) (2,1) (4,0) (5,4) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_629 big),True.intro⟩
theorem cornerNode100_631 {n : ℕ} (big : 17<n) : Win n 3 (6,4) (2,1) (5,0) := by
  simpa [Prod.swap] using (p978 big)
theorem cornerNode100_632 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (2,1) (6,0) := by
  exact checkMove (k:=1) big (7,3) (2,1) (6,0) (6,2) (2,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_541 big),⟨(cornerNode100_542 big),True.intro⟩⟩
theorem cornerNode100_633 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (2,1) (7,0) := by
  exact checkMove (k:=0) big (8,2) (2,1) (7,0) (8,2) (7,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_634 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (2,1) (9,0) := by
  exact checkMove (k:=0) big (8,2) (2,1) (9,0) (8,2) (9,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_635 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (2,1) (8,0) := by
  exact checkMove (k:=1) big (7,3) (2,1) (8,0) (8,2) (2,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_633 big),⟨(cornerNode100_634 big),True.intro⟩⟩
theorem cornerNode100_636 {n : ℕ} (big : 17<n) : Win n 3 (6,4) (2,1) (7,0) := by
  exact checkMove (k:=2) big (6,4) (2,1) (7,0) (7,3) (2,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_632 big),⟨(cornerNode100_635 big),True.intro⟩⟩
theorem cornerNode100_637 {n : ℕ} (big : 17<n) : Win n 4 (6,5) (2,1) (6,0) := by
  exact checkMove (k:=3) big (6,5) (2,1) (6,0) (6,4) (2,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_631 big),⟨(cornerNode100_636 big),True.intro⟩⟩
theorem cornerNode100_638 {n : ℕ} (big : 17<n) : Win n 5 (7,6) (2,1) (5,0) := by
  exact checkMove (k:=4) big (7,6) (2,1) (5,0) (6,5) (2,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_630 big),⟨(cornerNode100_637 big),True.intro⟩⟩
theorem cornerNode100_639 {n : ℕ} (big : 17<n) : Win n 6 (7,6) (1,2) (4,0) := by
  exact checkMove (k:=5) big (7,6) (1,2) (4,0) (7,6) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_638 big),True.intro⟩
theorem cornerNode100_640 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (1,2) (2,0) := by
  exact checkMove (k:=3) big (5,4) (1,2) (2,0) (4,3) (1,2) [(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_521 big),True.intro⟩
theorem cornerNode100_641 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (1,2) (4,0) := by
  exact checkMove (k:=3) big (5,4) (1,2) (4,0) (5,4) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_629 big),True.intro⟩
theorem cornerNode100_642 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (1,2) (4,1) := by
  exact checkMove (k:=4) big (5,4) (1,2) (4,1) (4,3) (1,2) [(3,1),(4,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_521 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_147 big) (by decide : 3≤4)),⟨(cornerNode100_523 big),⟨(cornerNode100_527 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_643 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (1,2) (3,1) := by
  exact checkMove (k:=5) big (6,5) (1,2) (3,1) (5,4) (1,2) [(2,0),(4,0),(4,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_640 big) (by decide : 4≤5)),⟨(liftBudget (cornerNode100_641 big) (by decide : 4≤5)),⟨(cornerNode100_642 big),True.intro⟩⟩⟩
theorem cornerNode100_644 {n : ℕ} (big : 17<n) : Win n 5 (6,5) (1,2) (4,0) := by
  exact checkMove (k:=4) big (6,5) (1,2) (4,0) (6,5) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_614 big),True.intro⟩
theorem cornerNode100_645 {n : ℕ} (big : 17<n) : Win n 5 (6,5) (0,1) (4,0) := by
  exact checkMove (k:=4) big (6,5) (0,1) (4,0) (6,5) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_614 big),True.intro⟩
theorem cornerNode100_646 {n : ℕ} (big : 17<n) : Win n 3 (7,4) (4,1) (6,0) := by
  exact checkMove (k:=2) big (7,4) (4,1) (6,0) (6,3) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_430 big),True.intro⟩
theorem cornerNode100_647 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (4,1) (7,0) := by
  exact checkMove (k:=1) big (8,3) (4,1) (7,0) (7,2) (4,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_428 big),⟨(cornerNode100_429 big),True.intro⟩⟩
theorem cornerNode100_648 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (4,1) (8,0) := by
  exact checkMove (k:=0) big (9,2) (4,1) (8,0) (9,2) (8,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_649 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (4,1) (10,0) := by
  exact checkMove (k:=0) big (9,2) (4,1) (10,0) (9,2) (10,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_650 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (4,1) (9,0) := by
  exact checkMove (k:=1) big (8,3) (4,1) (9,0) (9,2) (4,1) [(8,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_648 big),⟨(cornerNode100_649 big),True.intro⟩⟩
theorem cornerNode100_651 {n : ℕ} (big : 17<n) : Win n 3 (7,4) (4,1) (8,0) := by
  exact checkMove (k:=2) big (7,4) (4,1) (8,0) (8,3) (4,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_647 big),⟨(cornerNode100_650 big),True.intro⟩⟩
theorem cornerNode100_652 {n : ℕ} (big : 17<n) : Win n 4 (6,5) (4,1) (7,0) := by
  exact checkMove (k:=3) big (6,5) (4,1) (7,0) (7,4) (4,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_646 big),⟨(cornerNode100_651 big),True.intro⟩⟩
theorem cornerNode100_653 {n : ℕ} (big : 17<n) : Win n 5 (6,5) (0,1) (6,0) := by
  exact checkMove (k:=4) big (6,5) (0,1) (6,0) (6,5) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_652 big),True.intro⟩
theorem cornerNode100_654 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (1,2) (5,0) := by
  exact checkMove (k:=5) big (6,5) (1,2) (5,0) (6,5) (0,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_645 big),⟨(cornerNode100_653 big),True.intro⟩⟩
theorem cornerNode100_655 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (0,1) (5,0) := by
  exact checkMove (k:=1) big (6,3) (0,1) (5,0) (5,2) (0,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_602 big),⟨(cornerNode100_603 big),True.intro⟩⟩
theorem cornerNode100_656 {n : ℕ} (big : 17<n) : Win n 1 (7,2) (0,1) (6,0) := by
  exact checkMove (k:=0) big (7,2) (0,1) (6,0) (7,2) (6,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_657 {n : ℕ} (big : 17<n) : Win n 1 (7,2) (0,1) (8,0) := by
  exact checkMove (k:=0) big (7,2) (0,1) (8,0) (7,2) (8,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_658 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (0,1) (7,0) := by
  exact checkMove (k:=1) big (6,3) (0,1) (7,0) (7,2) (0,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_656 big),⟨(cornerNode100_657 big),True.intro⟩⟩
theorem cornerNode100_659 {n : ℕ} (big : 17<n) : Win n 3 (5,4) (0,1) (6,0) := by
  exact checkMove (k:=2) big (5,4) (0,1) (6,0) (6,3) (0,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_655 big),⟨(cornerNode100_658 big),True.intro⟩⟩
theorem cornerNode100_660 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (1,2) (5,0) := by
  exact checkMove (k:=4) big (5,4) (1,2) (5,0) (5,4) (0,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_605 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_659 big) (by decide : 3≤4)),True.intro⟩⟩
theorem cornerNode100_662 {n : ℕ} (big : 17<n) : Win n 2 (4,2) (7,2) (3,0) := by
  simpa [Prod.swap] using (p174 big)
theorem cornerNode100_663 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (7,2) (4,0) := by
  exact checkMove (k:=2) big (4,3) (7,2) (4,0) (4,2) (7,2) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_662 big),True.intro⟩
theorem cornerNode100_664 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (7,2) (4,1) := by
  exact checkMove (k:=2) big (4,3) (7,2) (4,1) (4,3) (6,1) [(3,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_478 big),⟨(cornerNode100_481 big),True.intro⟩⟩
theorem cornerNode100_665 {n : ℕ} (big : 17<n) : Win n 1 (5,2) (8,1) (4,0) := by
  simpa [Prod.swap] using (p15 big)
theorem cornerNode100_666 {n : ℕ} (big : 17<n) : Win n 1 (5,2) (8,1) (6,0) := by
  simpa [Prod.swap] using (p16 big)
theorem cornerNode100_667 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (8,1) (5,0) := by
  exact checkMove (k:=1) big (4,3) (8,1) (5,0) (5,2) (8,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_665 big),⟨(cornerNode100_666 big),True.intro⟩⟩
theorem cornerNode100_668 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (7,2) (6,0) := by
  exact checkMove (k:=2) big (4,3) (7,2) (6,0) (4,3) (8,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_667 big),True.intro⟩
theorem cornerNode100_669 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (7,2) (5,1) := by
  exact checkMove (k:=3) big (5,4) (7,2) (5,1) (4,3) (7,2) [(4,0),(4,1),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_663 big),⟨(cornerNode100_664 big),⟨(cornerNode100_668 big),True.intro⟩⟩⟩
theorem cornerNode100_670 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (1,2) (6,0) := by
  exact checkMove (k:=4) big (5,4) (1,2) (6,0) (5,4) (7,2) [(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_669 big),True.intro⟩
theorem cornerNode100_672 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (4,1) (6,0) := by
  simpa [Prod.swap] using (p1084 big)
theorem cornerNode100_673 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (4,2) (6,1) := by
  exact checkMove (k:=2) big (6,3) (4,2) (6,1) (6,3) (4,1) [(6,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_672 big),⟨(cornerNode100_430 big),True.intro⟩⟩
theorem cornerNode100_674 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (1,2) (5,0) := by
  exact checkMove (k:=3) big (6,3) (1,2) (5,0) (6,3) (4,2) [(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_673 big),True.intro⟩
theorem cornerNode100_675 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (3,2) (4,0) := by
  simpa [Prod.swap] using (swapWin (p1622 big))
theorem cornerNode100_676 {n : ℕ} (big : 17<n) : Win n 1 (6,2) (8,7) (6,0) := by
  simpa [Prod.swap] using (swapWin (p1623 big))
theorem cornerNode100_677 {n : ℕ} (big : 17<n) : Win n 2 (6,2) (3,2) (7,0) := by
  simpa [Prod.swap] using (swapWin (p1624 big))
theorem cornerNode100_678 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (3,2) (6,0) := by
  simpa [Prod.swap] using (swapWin (p1625 big))
theorem cornerNode100_679 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (3,2) (6,1) := by
  simpa [Prod.swap] using (swapWin (p1620 big))
theorem cornerNode100_680 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (1,2) (5,1) := by
  exact checkMove (k:=3) big (6,3) (1,2) (5,1) (6,3) (3,2) [(4,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_675 big),⟨(cornerNode100_678 big),⟨(cornerNode100_679 big),True.intro⟩⟩⟩
theorem cornerNode100_681 {n : ℕ} (big : 17<n) : Win n 1 (6,2) (1,2) (5,0) := by
  exact checkMove (k:=0) big (6,2) (1,2) (5,0) (6,2) (3,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_682 {n : ℕ} (big : 17<n) : Win n 1 (6,2) (8,9) (6,0) := by
  exact checkMove (k:=0) big (6,2) (8,9) (6,0) (6,2) (8,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_683 {n : ℕ} (big : 17<n) : Win n 2 (6,2) (1,2) (7,0) := by
  exact checkMove (k:=1) big (6,2) (1,2) (7,0) (6,2) (8,9) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_682 big),True.intro⟩
theorem cornerNode100_684 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (1,2) (6,0) := by
  exact checkMove (k:=2) big (6,3) (1,2) (6,0) (6,2) (1,2) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_681 big) (by decide : 1≤2)),⟨(cornerNode100_683 big),True.intro⟩⟩
theorem cornerNode100_685 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (8,1) (5,0) := by
  exact checkMove (k:=1) big (6,3) (8,1) (5,0) (5,2) (8,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_665 big),⟨(cornerNode100_666 big),True.intro⟩⟩
theorem cornerNode100_687 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (8,1) (6,0) := by
  simpa [Prod.swap] using (p988 big)
theorem cornerNode100_688 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (8,2) (6,1) := by
  exact checkMove (k:=2) big (6,3) (8,2) (6,1) (6,3) (8,1) [(5,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_685 big),⟨(cornerNode100_687 big),True.intro⟩⟩
theorem cornerNode100_689 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (1,2) (7,0) := by
  exact checkMove (k:=3) big (6,3) (1,2) (7,0) (6,3) (8,2) [(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_688 big),True.intro⟩
theorem cornerNode100_690 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (8,9) (6,0) := by
  exact checkMove (k:=2) big (6,3) (8,9) (6,0) (6,3) (8,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_685 big),True.intro⟩
theorem cornerNode100_691 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (8,9) (6,1) := by
  exact checkMove (k:=2) big (6,3) (8,9) (6,1) (6,3) (8,1) [(5,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_685 big),⟨(cornerNode100_687 big),True.intro⟩⟩
theorem cornerNode100_692 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (8,9) (7,0) := by
  exact checkMove (k:=1) big (6,3) (8,9) (7,0) (6,2) (8,9) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_682 big),True.intro⟩
theorem cornerNode100_693 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (1,2) (7,1) := by
  exact checkMove (k:=3) big (6,3) (1,2) (7,1) (6,3) (8,9) [(6,0),(6,1),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_690 big),⟨(cornerNode100_691 big),⟨(liftBudget (cornerNode100_692 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_694 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (1,2) (6,1) := by
  exact checkMove (k:=4) big (5,4) (1,2) (6,1) (6,3) (1,2) [(5,0),(5,1),(6,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_674 big),⟨(cornerNode100_680 big),⟨(liftBudget (cornerNode100_684 big) (by decide : 3≤4)),⟨(cornerNode100_689 big),⟨(cornerNode100_693 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_695 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (1,2) (5,1) := by
  exact checkMove (k:=5) big (6,5) (1,2) (5,1) (5,4) (1,2) [(4,0),(4,1),(5,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_641 big) (by decide : 4≤5)),⟨(cornerNode100_642 big),⟨(cornerNode100_660 big),⟨(cornerNode100_670 big),⟨(cornerNode100_694 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_696 {n : ℕ} (big : 17<n) : Win n 7 (7,6) (1,2) (4,1) := by
  exact checkMove (k:=6) big (7,6) (1,2) (4,1) (6,5) (1,2) [(3,1),(4,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_643 big),⟨(liftBudget (cornerNode100_644 big) (by decide : 5≤6)),⟨(cornerNode100_654 big),⟨(cornerNode100_695 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_697 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (1,4) (3,1) := by
  exact checkMove (k:=7) big (7,6) (1,4) (3,1) (7,6) (1,2) [(2,0),(4,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_628 big),⟨(liftBudget (cornerNode100_639 big) (by decide : 6≤7)),⟨(cornerNode100_696 big),True.intro⟩⟩⟩
theorem cornerNode100_698 {n : ℕ} (big : 17<n) : Win n 6 (5,4) (1,4) (2,1) := by
  exact checkMove (k:=5) big (5,4) (1,4) (2,1) (5,4) (1,3) [(2,0),(3,0),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_612 big),⟨(cornerNode100_418 big),⟨(cornerNode100_419 big),True.intro⟩⟩⟩
theorem cornerNode100_699 {n : ℕ} (big : 17<n) : Win n 6 (5,4) (1,4) (3,1) := by
  exact checkMove (k:=5) big (5,4) (1,4) (3,1) (5,4) (1,2) [(2,0),(4,0),(4,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_640 big) (by decide : 4≤5)),⟨(liftBudget (cornerNode100_641 big) (by decide : 4≤5)),⟨(cornerNode100_642 big),True.intro⟩⟩⟩
theorem cornerNode100_700 {n : ℕ} (big : 17<n) : Win n 3 (4,2) (1,4) (2,1) := by
  exact checkMove (k:=2) big (4,2) (1,4) (2,1) (4,2) (1,3) [(2,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_391 big),⟨(liftBudget (cornerNode100_392 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_701 {n : ℕ} (big : 17<n) : Win n 4 (5,3) (1,4) (2,2) := by
  exact checkMove (k:=3) big (5,3) (1,4) (2,2) (4,2) (1,4) [(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_700 big),True.intro⟩
theorem cornerNode100_702 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (1,4) (3,3) := by
  exact checkMove (k:=4) big (5,4) (1,4) (3,3) (5,3) (1,4) [(2,2)]
    (by decide) (by decide) ⟨(cornerNode100_701 big),True.intro⟩
theorem cornerNode100_703 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (1,4) (2,2) := by
  exact checkMove (k:=6) big (6,5) (1,4) (2,2) (5,4) (1,4) [(2,1),(3,1),(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_698 big),⟨(cornerNode100_699 big),⟨(liftBudget (cornerNode100_702 big) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem cornerNode100_704 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (2,2) (3,0) := by
  simpa [Prod.swap] using (p961 big)
theorem cornerNode100_705 {n : ℕ} (big : 17<n) : Win n 1 (5,2) (7,7) (5,0) := by
  simpa [Prod.swap] using (p962 big)
theorem cornerNode100_706 {n : ℕ} (big : 17<n) : Win n 2 (5,2) (2,2) (6,0) := by
  simpa [Prod.swap] using (p963 big)
theorem cornerNode100_707 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (2,2) (5,0) := by
  simpa [Prod.swap] using (p964 big)
theorem cornerNode100_708 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (3,1) (5,0) := by
  simpa [Prod.swap] using (p921 big)
theorem cornerNode100_711 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (3,1) (6,0) := by
  simpa [Prod.swap] using (p922 big)
theorem cornerNode100_712 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (2,2) (5,1) := by
  simpa [Prod.swap] using (p957 big)
theorem cornerNode100_713 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (2,2) (4,1) := by
  exact checkMove (k:=3) big (5,4) (2,2) (4,1) (5,3) (2,2) [(3,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_704 big),⟨(cornerNode100_707 big),⟨(cornerNode100_712 big),True.intro⟩⟩⟩
theorem cornerNode100_714 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (2,3) (3,0) := by
  exact checkMove (k:=4) big (5,4) (2,3) (3,0) (5,4) (2,2) [(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_713 big),True.intro⟩
theorem cornerNode100_715 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (2,3) (4,0) := by
  exact checkMove (k:=3) big (5,4) (2,3) (4,0) (5,4) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_629 big),True.intro⟩
theorem cornerNode100_716 {n : ℕ} (big : 17<n) : Win n 1 (4,2) (2,3) (4,0) := by
  simpa [Prod.swap] using (p914 big)
theorem cornerNode100_717 {n : ℕ} (big : 17<n) : Win n 2 (5,2) (2,3) (3,0) := by
  exact checkMove (k:=1) big (5,2) (2,3) (3,0) (4,2) (2,3) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_716 big),True.intro⟩
theorem cornerNode100_718 {n : ℕ} (big : 17<n) : Win n 1 (5,2) (2,3) (4,0) := by
  exact checkMove (k:=0) big (5,2) (2,3) (4,0) (5,2) (2,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_719 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (2,3) (3,1) := by
  exact checkMove (k:=2) big (6,3) (2,3) (3,1) (5,2) (2,3) [(3,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_717 big),⟨(liftBudget (cornerNode100_718 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_720 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (4,3) (5,0) := by
  exact checkMove (k:=1) big (6,3) (4,3) (5,0) (6,2) (4,3) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_501 big),True.intro⟩
theorem cornerNode100_721 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (4,3) (6,0) := by
  exact checkMove (k:=2) big (6,3) (4,3) (6,0) (6,2) (4,3) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_504 big),True.intro⟩
theorem cornerNode100_722 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (2,3) (5,1) := by
  exact checkMove (k:=3) big (6,3) (2,3) (5,1) (6,3) (4,3) [(5,0),(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_720 big) (by decide : 2≤3)),⟨(cornerNode100_721 big),True.intro⟩⟩
theorem cornerNode100_723 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (2,3) (4,2) := by
  exact checkMove (k:=4) big (5,4) (2,3) (4,2) (6,3) (2,3) [(3,1),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_719 big) (by decide : 3≤4)),⟨(cornerNode100_722 big),True.intro⟩⟩
theorem cornerNode100_724 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (2,3) (3,1) := by
  exact checkMove (k:=5) big (6,5) (2,3) (3,1) (5,4) (2,3) [(3,0),(4,0),(4,2)]
    (by decide) (by decide) ⟨(cornerNode100_714 big),⟨(liftBudget (cornerNode100_715 big) (by decide : 4≤5)),⟨(cornerNode100_723 big),True.intro⟩⟩⟩
theorem cornerNode100_725 {n : ℕ} (big : 17<n) : Win n 4 (6,4) (2,3) (4,0) := by
  exact checkMove (k:=3) big (6,4) (2,3) (4,0) (6,4) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_631 big),True.intro⟩
theorem cornerNode100_726 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (2,3) (4,2) := by
  exact checkMove (k:=4) big (6,4) (2,3) (4,2) (6,3) (2,3) [(3,1),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_719 big) (by decide : 3≤4)),⟨(cornerNode100_722 big),True.intro⟩⟩
theorem cornerNode100_727 {n : ℕ} (big : 17<n) : Win n 2 (5,1) (2,3) (3,0) := by
  exact checkMove (k:=1) big (5,1) (2,3) (3,0) (4,2) (2,3) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_716 big),True.intro⟩
theorem cornerNode100_728 {n : ℕ} (big : 17<n) : Win n 3 (6,2) (2,3) (3,1) := by
  exact checkMove (k:=2) big (6,2) (2,3) (3,1) (5,1) (2,3) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_727 big),True.intro⟩
theorem cornerNode100_729 {n : ℕ} (big : 17<n) : Win n 4 (7,3) (2,3) (4,2) := by
  exact checkMove (k:=3) big (7,3) (2,3) (4,2) (6,2) (2,3) [(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_728 big),True.intro⟩
theorem cornerNode100_730 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (4,3) (5,0) := by
  exact checkMove (k:=1) big (7,3) (4,3) (5,0) (6,2) (4,3) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_501 big),True.intro⟩
theorem cornerNode100_731 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (4,3) (6,0) := by
  exact checkMove (k:=2) big (7,3) (4,3) (6,0) (6,2) (4,3) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_504 big),True.intro⟩
theorem cornerNode100_732 {n : ℕ} (big : 17<n) : Win n 4 (7,3) (2,3) (5,1) := by
  exact checkMove (k:=3) big (7,3) (2,3) (5,1) (7,3) (4,3) [(5,0),(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_730 big) (by decide : 2≤3)),⟨(cornerNode100_731 big),True.intro⟩⟩
theorem cornerNode100_733 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (4,1) (6,0) := by
  simpa [Prod.swap] using (p1148 big)
theorem cornerNode100_734 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (4,1) (7,0) := by
  simpa [Prod.swap] using (swapWin (p1211 big))
theorem cornerNode100_735 {n : ℕ} (big : 17<n) : Win n 4 (7,3) (2,3) (6,1) := by
  exact checkMove (k:=3) big (7,3) (2,3) (6,1) (7,3) (4,1) [(6,0),(7,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_733 big) (by decide : 2≤3)),⟨(liftBudget (cornerNode100_734 big) (by decide : 2≤3)),True.intro⟩⟩

#print axioms cornerNode100_735
end OMA.S_oeis_a225551.SolUpper100
