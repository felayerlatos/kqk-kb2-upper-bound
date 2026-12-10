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
import U100CornerPart12
import U100CornerPart13
import U100Track

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolHandoff.RingCert
set_option maxHeartbeats 3000000
set_option linter.unnecessarySeqFocus false

theorem cornerNode100_3519 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (6,3) (5,1) := by
  exact checkMove (k:=3) big (2,4) (6,3) (5,1) (3,3) (6,3) [(4,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2792 big),⟨(liftBudget (cornerNode100_2793 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_3520 {n : ℕ} (big : 17<n) : Win n 5 (2,5) (6,3) (5,0) := by
  exact checkMove (k:=4) big (2,5) (6,3) (5,0) (2,4) (6,3) [(4,0),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_3518 big),⟨(cornerNode100_3519 big),True.intro⟩⟩
theorem cornerNode100_3521 {n : ℕ} (big : 17<n) : Win n 7 (3,6) (6,3) (5,1) := by
  exact checkMove (k:=6) big (3,6) (6,3) (5,1) (2,5) (6,3) [(4,0),(4,2),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3517 big),⟨(cornerNode100_3514 big),⟨(liftBudget (cornerNode100_3520 big) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem cornerNode100_3522 {n : ℕ} (big : 17<n) : Win n 8 (4,7) (6,3) (4,2) := by
  exact checkMove (k:=7) big (4,7) (6,3) (4,2) (3,6) (6,3) [(3,1),(3,2),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_3498 big),⟨(cornerNode100_3515 big),⟨(cornerNode100_3521 big),True.intro⟩⟩⟩
theorem cornerNode100_3523 {n : ℕ} (big : 17<n) : Win n 7 (4,7) (8,1) (4,0) := by
  exact checkMove (k:=6) big (4,7) (8,1) (4,0) (4,7) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3475 big),True.intro⟩
theorem cornerNode100_3524 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (8,1) (5,0) := by
  exact checkMove (k:=5) big (3,6) (8,1) (5,0) (3,6) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_892 big),True.intro⟩
theorem cornerNode100_3525 {n : ℕ} (big : 17<n) : Win n 7 (4,7) (8,1) (6,0) := by
  exact checkMove (k:=6) big (4,7) (8,1) (6,0) (3,6) (8,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3524 big),True.intro⟩
theorem cornerNode100_3526 {n : ℕ} (big : 17<n) : Win n 8 (4,7) (6,3) (5,0) := by
  exact checkMove (k:=7) big (4,7) (6,3) (5,0) (4,7) (8,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_3523 big),⟨(cornerNode100_3525 big),True.intro⟩⟩
theorem cornerNode100_3527 {n : ℕ} (big : 17<n) : Win n 9 (4,7) (2,3) (5,1) := by
  exact checkMove (k:=8) big (4,7) (2,3) (5,1) (4,7) (6,3) [(4,0),(4,2),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3497 big),⟨(cornerNode100_3522 big),⟨(cornerNode100_3526 big),True.intro⟩⟩⟩
theorem cornerNode100_3528 {n : ℕ} (big : 17<n) : Win n 8 (4,7) (7,3) (4,1) := by
  exact checkMove (k:=7) big (4,7) (7,3) (4,1) (4,7) (6,2) [(3,0),(3,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3478 big),⟨(cornerNode100_3492 big),⟨(cornerNode100_3493 big),True.intro⟩⟩⟩
theorem cornerNode100_3529 {n : ℕ} (big : 17<n) : Win n 7 (3,6) (7,3) (3,1) := by
  exact checkMove (k:=6) big (3,6) (7,3) (3,1) (3,6) (4,3) [(2,0),(2,2),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1829 big),⟨(cornerNode100_1830 big),⟨(cornerNode100_1839 big),True.intro⟩⟩⟩
theorem cornerNode100_3530 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (3,0) (0,1) := by
  exact checkMove (k:=3) big (2,5) (3,0) (0,1) (2,4) (3,0) [(0,2),(1,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_836 big) (by decide : 2≤3)),⟨(cornerNode100_837 big),True.intro⟩⟩
theorem cornerNode100_3531 {n : ℕ} (big : 17<n) : Win n 3 (2,5) (3,0) (0,2) := by
  exact checkMove (k:=2) big (2,5) (3,0) (0,2) (2,5) (1,0) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_861 big),True.intro⟩
theorem cornerNode100_3532 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (3,0) (2,2) := by
  exact checkMove (k:=3) big (2,5) (3,0) (2,2) (1,4) (3,0) [(1,1)]
    (by decide) (by decide) ⟨(cornerNode100_844 big),True.intro⟩
theorem cornerNode100_3533 {n : ℕ} (big : 17<n) : Win n 5 (2,5) (4,0) (1,1) := by
  exact checkMove (k:=4) big (2,5) (4,0) (1,1) (2,5) (3,0) [(0,1),(0,2),(2,2)]
    (by decide) (by decide) ⟨(cornerNode100_3530 big),⟨(liftBudget (cornerNode100_3531 big) (by decide : 3≤4)),⟨(cornerNode100_3532 big),True.intro⟩⟩⟩
theorem cornerNode100_3534 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (4,0) (2,1) := by
  exact checkMove (k:=5) big (3,6) (4,0) (2,1) (2,5) (4,0) [(1,1),(1,2),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_3533 big),⟨(cornerNode100_866 big),⟨(cornerNode100_867 big),True.intro⟩⟩⟩
theorem cornerNode100_3535 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (4,0) (2,3) := by
  exact checkMove (k:=5) big (3,6) (4,0) (2,3) (2,5) (4,0) [(1,2),(3,2),(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_866 big),⟨(cornerNode100_867 big),⟨(cornerNode100_868 big),True.intro⟩⟩⟩
theorem cornerNode100_3536 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (4,0) (3,3) := by
  exact checkMove (k:=5) big (3,6) (4,0) (3,3) (2,5) (4,0) [(2,3),(3,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_870 big) (by decide : 4≤5)),⟨(cornerNode100_867 big),True.intro⟩⟩
theorem cornerNode100_3537 {n : ℕ} (big : 17<n) : Win n 7 (3,6) (7,3) (3,2) := by
  exact checkMove (k:=6) big (3,6) (7,3) (3,2) (3,6) (4,0) [(2,1),(2,3),(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_3534 big),⟨(cornerNode100_3535 big),⟨(cornerNode100_3536 big),True.intro⟩⟩⟩
theorem cornerNode100_3538 {n : ℕ} (big : 17<n) : Win n 5 (2,5) (7,3) (3,0) := by
  exact checkMove (k:=4) big (2,5) (7,3) (3,0) (2,5) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_226 big),True.intro⟩
theorem cornerNode100_3539 {n : ℕ} (big : 17<n) : Win n 6 (2,5) (7,3) (3,1) := by
  exact checkMove (k:=5) big (2,5) (7,3) (3,1) (2,4) (7,3) [(2,0),(2,1),(2,2),(3,0),(3,2),(4,1),(4,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3393 big) (by decide : 4≤5)),⟨(cornerNode100_3394 big),⟨(cornerNode100_3399 big),⟨(liftBudget (cornerNode100_3400 big) (by decide : 4≤5)),⟨(cornerNode100_3401 big),⟨(cornerNode100_3408 big),⟨(cornerNode100_3414 big),True.intro⟩⟩⟩⟩⟩⟩⟩
theorem cornerNode100_3540 {n : ℕ} (big : 17<n) : Win n 6 (2,5) (7,3) (3,2) := by
  exact checkMove (k:=5) big (2,5) (7,3) (3,2) (2,4) (7,3) [(2,1),(2,2),(3,1),(4,1),(4,2)]
    (by decide) (by decide) ⟨(cornerNode100_3394 big),⟨(cornerNode100_3399 big),⟨(cornerNode100_3420 big),⟨(cornerNode100_3408 big),⟨(cornerNode100_3414 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3541 {n : ℕ} (big : 17<n) : Win n 6 (2,5) (7,3) (4,2) := by
  exact checkMove (k:=5) big (2,5) (7,3) (4,2) (2,4) (7,3) [(3,1),(3,2),(4,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_3420 big),⟨(cornerNode100_3401 big),⟨(cornerNode100_3408 big),⟨(cornerNode100_3426 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3542 {n : ℕ} (big : 17<n) : Win n 5 (2,5) (7,3) (5,0) := by
  exact checkMove (k:=4) big (2,5) (7,3) (5,0) (2,5) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1980 big),True.intro⟩
theorem cornerNode100_3543 {n : ℕ} (big : 17<n) : Win n 6 (2,5) (7,3) (5,2) := by
  exact checkMove (k:=5) big (2,5) (7,3) (5,2) (2,4) (7,3) [(4,1),(4,2),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_3408 big),⟨(cornerNode100_3414 big),⟨(cornerNode100_3433 big),True.intro⟩⟩⟩
theorem cornerNode100_3544 {n : ℕ} (big : 17<n) : Win n 7 (3,6) (7,3) (4,1) := by
  exact checkMove (k:=6) big (3,6) (7,3) (4,1) (2,5) (7,3) [(3,0),(3,1),(3,2),(4,2),(5,0),(5,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3538 big) (by decide : 5≤6)),⟨(cornerNode100_3539 big),⟨(cornerNode100_3540 big),⟨(cornerNode100_3541 big),⟨(liftBudget (cornerNode100_3542 big) (by decide : 5≤6)),⟨(cornerNode100_3543 big),True.intro⟩⟩⟩⟩⟩⟩
theorem cornerNode100_3545 {n : ℕ} (big : 17<n) : Win n 6 (2,5) (7,3) (4,1) := by
  exact checkMove (k:=5) big (2,5) (7,3) (4,1) (2,5) (6,2) [(3,0),(3,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3485 big),⟨(cornerNode100_3486 big),⟨(cornerNode100_3490 big),True.intro⟩⟩⟩
theorem cornerNode100_3546 {n : ℕ} (big : 17<n) : Win n 6 (2,5) (7,3) (6,1) := by
  exact checkMove (k:=5) big (2,5) (7,3) (6,1) (2,4) (7,3) [(5,0),(5,2),(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3438 big) (by decide : 4≤5)),⟨(cornerNode100_3426 big),⟨(liftBudget (cornerNode100_3439 big) (by decide : 4≤5)),True.intro⟩⟩⟩
theorem cornerNode100_3547 {n : ℕ} (big : 17<n) : Win n 7 (3,6) (7,3) (5,2) := by
  exact checkMove (k:=6) big (3,6) (7,3) (5,2) (2,5) (7,3) [(4,1),(4,2),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_3545 big),⟨(cornerNode100_3541 big),⟨(cornerNode100_3546 big),True.intro⟩⟩⟩
theorem cornerNode100_3548 {n : ℕ} (big : 17<n) : Win n 8 (4,7) (7,3) (4,2) := by
  exact checkMove (k:=7) big (4,7) (7,3) (4,2) (3,6) (7,3) [(3,1),(3,2),(4,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_3529 big),⟨(cornerNode100_3537 big),⟨(cornerNode100_3544 big),⟨(cornerNode100_3547 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3549 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (7,3) (5,0) := by
  exact checkMove (k:=5) big (3,6) (7,3) (5,0) (3,6) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_892 big),True.intro⟩
theorem cornerNode100_3550 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (9,1) (5,0) := by
  exact checkMove (k:=5) big (3,6) (9,1) (5,0) (3,6) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_892 big),True.intro⟩
theorem cornerNode100_3551 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (9,1) (7,0) := by
  exact checkMove (k:=5) big (3,6) (9,1) (7,0) (3,5) (9,1) [(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3445 big) (by decide : 4≤5)),True.intro⟩
theorem cornerNode100_3552 {n : ℕ} (big : 17<n) : Win n 7 (3,6) (7,3) (6,0) := by
  exact checkMove (k:=6) big (3,6) (7,3) (6,0) (3,6) (9,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_3550 big),⟨(cornerNode100_3551 big),True.intro⟩⟩
theorem cornerNode100_3553 {n : ℕ} (big : 17<n) : Win n 8 (4,7) (7,3) (6,1) := by
  exact checkMove (k:=7) big (4,7) (7,3) (6,1) (3,6) (7,3) [(5,0),(5,2),(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3549 big) (by decide : 6≤7)),⟨(cornerNode100_3547 big),⟨(cornerNode100_3552 big),True.intro⟩⟩⟩
theorem cornerNode100_3554 {n : ℕ} (big : 17<n) : Win n 9 (4,7) (2,3) (5,2) := by
  exact checkMove (k:=8) big (4,7) (2,3) (5,2) (4,7) (7,3) [(4,1),(4,2),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_3528 big),⟨(cornerNode100_3548 big),⟨(cornerNode100_3553 big),True.intro⟩⟩⟩
theorem cornerNode100_3555 {n : ℕ} (big : 17<n) : Win n 10 (4,7) (2,6) (4,2) := by
  exact checkMove (k:=9) big (4,7) (2,6) (4,2) (4,7) (2,3) [(3,1),(5,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_3495 big),⟨(cornerNode100_3527 big),⟨(cornerNode100_3554 big),True.intro⟩⟩⟩
theorem cornerNode100_3556 {n : ℕ} (big : 17<n) : Win n 7 (4,7) (5,2) (2,3) := by
  exact checkMove (k:=6) big (4,7) (5,2) (2,3) (4,7) (4,2) [(1,3),(1,4),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_2017 big),⟨(cornerNode100_2033 big),⟨(liftBudget (cornerNode100_2034 big) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem cornerNode100_3557 {n : ℕ} (big : 17<n) : Win n 6 (4,7) (5,2) (2,4) := by
  exact checkMove (k:=5) big (4,7) (5,2) (2,4) (4,7) (3,2) [(1,3),(1,5),(2,5)]
    (by decide) (by decide) ⟨(cornerNode100_2075 big),⟨(cornerNode100_2079 big),⟨(cornerNode100_2082 big),True.intro⟩⟩⟩
theorem cornerNode100_3558 {n : ℕ} (big : 17<n) : Win n 7 (4,7) (5,2) (4,4) := by
  exact checkMove (k:=6) big (4,7) (5,2) (4,4) (3,6) (5,2) [(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_3460 big),True.intro⟩
theorem cornerNode100_3559 {n : ℕ} (big : 17<n) : Win n 8 (4,7) (6,2) (3,3) := by
  exact checkMove (k:=7) big (4,7) (6,2) (3,3) (4,7) (5,2) [(2,3),(2,4),(4,4)]
    (by decide) (by decide) ⟨(cornerNode100_3556 big),⟨(liftBudget (cornerNode100_3557 big) (by decide : 6≤7)),⟨(cornerNode100_3558 big),True.intro⟩⟩⟩
theorem cornerNode100_3560 {n : ℕ} (big : 17<n) : Win n 6 (4,7) (4,2) (2,3) := by
  exact checkMove (k:=5) big (4,7) (4,2) (2,3) (3,6) (4,2) [(1,3),(1,4),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_248 big),⟨(liftBudget (cornerNode100_253 big) (by decide : 4≤5)),⟨(cornerNode100_254 big),True.intro⟩⟩⟩
theorem cornerNode100_3561 {n : ℕ} (big : 17<n) : Win n 7 (4,7) (4,2) (2,5) := by
  exact checkMove (k:=6) big (4,7) (4,2) (2,5) (4,7) (4,4) [(1,5),(1,6)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2052 big) (by decide : 5≤6)),⟨(cornerNode100_2072 big),True.intro⟩⟩
theorem cornerNode100_3562 {n : ℕ} (big : 17<n) : Win n 6 (4,7) (4,2) (3,5) := by
  exact checkMove (k:=5) big (4,7) (4,2) (3,5) (3,7) (4,2) [(2,5),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_3464 big),⟨(cornerNode100_1809 big),True.intro⟩⟩
theorem cornerNode100_3563 {n : ℕ} (big : 17<n) : Win n 8 (4,7) (6,2) (3,4) := by
  exact checkMove (k:=7) big (4,7) (6,2) (3,4) (4,7) (4,2) [(2,3),(2,5),(3,5)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3560 big) (by decide : 6≤7)),⟨(cornerNode100_3561 big),⟨(liftBudget (cornerNode100_3562 big) (by decide : 6≤7)),True.intro⟩⟩⟩
theorem cornerNode100_3564 {n : ℕ} (big : 17<n) : Win n 9 (4,7) (6,2) (5,4) := by
  exact checkMove (k:=8) big (4,7) (6,2) (5,4) (4,6) (6,2) [(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_3470 big),True.intro⟩
theorem cornerNode100_3565 {n : ℕ} (big : 17<n) : Win n 10 (4,7) (2,6) (4,3) := by
  exact checkMove (k:=9) big (4,7) (2,6) (4,3) (4,7) (6,2) [(3,3),(3,4),(5,4)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3559 big) (by decide : 8≤9)),⟨(liftBudget (cornerNode100_3563 big) (by decide : 8≤9)),⟨(cornerNode100_3564 big),True.intro⟩⟩⟩
theorem cornerNode100_3566 {n : ℕ} (big : 17<n) : Win n 7 (4,7) (2,6) (4,5) := by
  exact checkMove (k:=6) big (4,7) (2,6) (4,5) (4,7) (5,3) [(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_2256 big),True.intro⟩
theorem cornerNode100_3567 {n : ℕ} (big : 17<n) : Win n 7 (5,7) (2,6) (4,0) := by
  exact checkMove (k:=6) big (5,7) (2,6) (4,0) (5,7) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2120 big),True.intro⟩
theorem cornerNode100_3568 {n : ℕ} (big : 17<n) : Win n 6 (5,7) (5,1) (2,0) := by
  exact checkMove (k:=5) big (5,7) (5,1) (2,0) (4,6) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_260 big),⟨(cornerNode100_261 big),True.intro⟩⟩
theorem cornerNode100_3569 {n : ℕ} (big : 17<n) : Win n 7 (5,7) (6,2) (3,0) := by
  exact checkMove (k:=6) big (5,7) (6,2) (3,0) (5,7) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_3568 big),True.intro⟩
theorem cornerNode100_3570 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (6,2) (2,0) := by
  exact checkMove (k:=5) big (4,6) (6,2) (2,0) (4,6) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_260 big),⟨(cornerNode100_261 big),True.intro⟩⟩
theorem cornerNode100_3571 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (6,2) (1,0) := by
  exact checkMove (k:=4) big (3,5) (6,2) (1,0) (3,5) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_257 big),⟨(cornerNode100_259 big),True.intro⟩⟩
theorem cornerNode100_3572 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (1,7) (1,0) := by
  exact checkMove (k:=0) big (1,2) (1,7) (1,0) (1,2) (8,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3573 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (1,7) (0,0) := by
  exact checkMove (k:=1) big (2,3) (1,7) (0,0) (1,2) (1,7) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_3572 big),True.intro⟩
theorem cornerNode100_3574 {n : ℕ} (big : 17<n) : Win n 1 (2,3) (1,7) (0,2) := by
  simpa [Prod.swap] using (p1232 big)
theorem cornerNode100_3575 {n : ℕ} (big : 17<n) : Win n 3 (2,4) (1,7) (0,1) := by
  exact checkMove (k:=2) big (2,4) (1,7) (0,1) (2,3) (1,7) [(0,0),(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_3573 big),⟨(liftBudget (cornerNode100_3574 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_3576 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (6,2) (0,0) := by
  exact checkMove (k:=3) big (2,4) (6,2) (0,0) (2,4) (1,7) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_3575 big),True.intro⟩
theorem cornerNode100_3577 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (1,7) (0,0) := by
  exact checkMove (k:=0) big (2,2) (1,7) (0,0) (2,2) (1,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3578 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (1,7) (0,2) := by
  exact checkMove (k:=0) big (2,2) (1,7) (0,2) (2,2) (0,6) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3579 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (1,7) (0,1) := by
  exact checkMove (k:=1) big (2,3) (1,7) (0,1) (2,2) (1,7) [(0,0),(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_3577 big),⟨(cornerNode100_3578 big),True.intro⟩⟩
theorem cornerNode100_3580 {n : ℕ} (big : 17<n) : Win n 3 (2,4) (1,7) (0,0) := by
  exact checkMove (k:=2) big (2,4) (1,7) (0,0) (2,3) (1,7) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_3579 big),True.intro⟩
theorem cornerNode100_3581 {n : ℕ} (big : 17<n) : Win n 2 (2,4) (1,7) (0,2) := by
  exact checkMove (k:=1) big (2,4) (1,7) (0,2) (2,4) (1,0) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_835 big),True.intro⟩
theorem cornerNode100_3582 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (6,2) (0,1) := by
  exact checkMove (k:=3) big (2,4) (6,2) (0,1) (2,4) (1,7) [(0,0),(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_3580 big),⟨(liftBudget (cornerNode100_3581 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_3583 {n : ℕ} (big : 17<n) : Win n 3 (2,4) (5,1) (0,0) := by
  exact checkMove (k:=2) big (2,4) (5,1) (0,0) (1,3) (5,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_3306 big),True.intro⟩
theorem cornerNode100_3584 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (6,2) (1,0) := by
  exact checkMove (k:=3) big (2,4) (6,2) (1,0) (2,4) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_3583 big),⟨(cornerNode100_3320 big),True.intro⟩⟩
theorem cornerNode100_3585 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (6,2) (1,1) := by
  exact checkMove (k:=4) big (3,5) (6,2) (1,1) (2,4) (6,2) [(0,0),(0,1),(1,0),(2,0),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_3576 big),⟨(cornerNode100_3582 big),⟨(cornerNode100_3584 big),⟨(cornerNode100_3317 big),⟨(cornerNode100_3318 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3586 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (5,1) (1,0) := by
  exact checkMove (k:=3) big (3,5) (5,1) (1,0) (2,4) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_3583 big),⟨(cornerNode100_3320 big),True.intro⟩⟩
theorem cornerNode100_3587 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (5,1) (3,0) := by
  exact checkMove (k:=3) big (3,5) (5,1) (3,0) (2,4) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_3320 big),True.intro⟩
theorem cornerNode100_3588 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (6,2) (2,0) := by
  exact checkMove (k:=4) big (3,5) (6,2) (2,0) (3,5) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_3586 big),⟨(cornerNode100_3587 big),True.intro⟩⟩
theorem cornerNode100_3589 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (6,2) (3,0) := by
  exact checkMove (k:=4) big (3,5) (6,2) (3,0) (3,5) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_259 big),True.intro⟩
theorem cornerNode100_3590 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (6,2) (3,1) := by
  exact checkMove (k:=4) big (3,5) (6,2) (3,1) (2,4) (6,2) [(2,0),(2,1),(3,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_3317 big),⟨(cornerNode100_3318 big),⟨(cornerNode100_3321 big),⟨(cornerNode100_3322 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3591 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (6,2) (2,1) := by
  exact checkMove (k:=5) big (4,6) (6,2) (2,1) (3,5) (6,2) [(1,0),(1,1),(2,0),(3,0),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_3571 big),⟨(cornerNode100_3585 big),⟨(cornerNode100_3588 big),⟨(cornerNode100_3589 big),⟨(cornerNode100_3590 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3592 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (5,1) (2,0) := by
  exact checkMove (k:=4) big (4,6) (5,1) (2,0) (3,5) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_3586 big),⟨(cornerNode100_3587 big),True.intro⟩⟩
theorem cornerNode100_3593 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (6,2) (3,0) := by
  exact checkMove (k:=5) big (4,6) (6,2) (3,0) (4,6) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_3592 big),True.intro⟩
theorem cornerNode100_3594 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (6,2) (5,0) := by
  exact checkMove (k:=4) big (3,5) (6,2) (5,0) (2,4) (6,2) [(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_3322 big),True.intro⟩
theorem cornerNode100_3595 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (6,2) (4,1) := by
  exact checkMove (k:=5) big (4,6) (6,2) (4,1) (3,5) (6,2) [(3,0),(3,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3589 big),⟨(cornerNode100_3590 big),⟨(cornerNode100_3594 big),True.intro⟩⟩⟩
theorem cornerNode100_3596 {n : ℕ} (big : 17<n) : Win n 7 (5,7) (6,2) (3,1) := by
  exact checkMove (k:=6) big (5,7) (6,2) (3,1) (4,6) (6,2) [(2,0),(2,1),(3,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_3570 big),⟨(cornerNode100_3591 big),⟨(cornerNode100_3593 big),⟨(cornerNode100_3595 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3597 {n : ℕ} (big : 17<n) : Win n 7 (5,7) (6,2) (5,0) := by
  exact checkMove (k:=6) big (5,7) (6,2) (5,0) (4,6) (6,2) [(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_3595 big),True.intro⟩
theorem cornerNode100_3598 {n : ℕ} (big : 17<n) : Win n 8 (5,7) (2,6) (4,1) := by
  exact checkMove (k:=7) big (5,7) (2,6) (4,1) (5,7) (6,2) [(3,0),(3,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3569 big),⟨(cornerNode100_3596 big),⟨(cornerNode100_3597 big),True.intro⟩⟩⟩
theorem cornerNode100_3599 {n : ℕ} (big : 17<n) : Win n 9 (5,7) (2,3) (3,1) := by
  exact checkMove (k:=8) big (5,7) (2,3) (3,1) (4,6) (2,3) [(3,0),(4,0),(4,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3334 big) (by decide : 7≤8)),⟨(liftBudget (cornerNode100_3335 big) (by decide : 7≤8)),⟨(liftBudget (cornerNode100_3336 big) (by decide : 7≤8)),True.intro⟩⟩⟩
theorem cornerNode100_3600 {n : ℕ} (big : 17<n) : Win n 7 (5,7) (3,2) (4,0) := by
  exact checkMove (k:=6) big (5,7) (3,2) (4,0) (5,7) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2120 big),True.intro⟩
theorem cornerNode100_3601 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (9,1) (1,0) := by
  exact checkMove (k:=0) big (2,2) (9,1) (1,0) (2,2) (1,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3602 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (9,1) (3,0) := by
  exact checkMove (k:=0) big (2,2) (9,1) (3,0) (2,2) (3,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3603 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (9,1) (2,0) := by
  exact checkMove (k:=1) big (3,3) (9,1) (2,0) (2,2) (9,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_3601 big),⟨(cornerNode100_3602 big),True.intro⟩⟩
theorem cornerNode100_3604 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (9,1) (4,0) := by
  exact checkMove (k:=1) big (3,3) (9,1) (4,0) (4,2) (9,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1276 big),⟨(cornerNode100_1277 big),True.intro⟩⟩
theorem cornerNode100_3605 {n : ℕ} (big : 17<n) : Win n 3 (4,4) (9,1) (3,0) := by
  exact checkMove (k:=2) big (4,4) (9,1) (3,0) (3,3) (9,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_3603 big),⟨(cornerNode100_3604 big),True.intro⟩⟩
theorem cornerNode100_3606 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (9,1) (4,0) := by
  exact checkMove (k:=3) big (3,5) (9,1) (4,0) (4,4) (9,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3605 big),⟨(cornerNode100_1282 big),True.intro⟩⟩
theorem cornerNode100_3607 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (9,1) (5,0) := by
  exact checkMove (k:=4) big (4,6) (9,1) (5,0) (3,5) (9,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_3606 big),⟨(cornerNode100_3445 big),True.intro⟩⟩
theorem cornerNode100_3608 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (9,1) (7,0) := by
  exact checkMove (k:=4) big (4,6) (9,1) (7,0) (3,5) (9,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_3445 big),True.intro⟩
theorem cornerNode100_3609 {n : ℕ} (big : 17<n) : Win n 6 (5,7) (9,1) (6,0) := by
  exact checkMove (k:=5) big (5,7) (9,1) (6,0) (4,6) (9,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_3607 big),⟨(cornerNode100_3608 big),True.intro⟩⟩
theorem cornerNode100_3610 {n : ℕ} (big : 17<n) : Win n 7 (5,7) (4,1) (7,0) := by
  exact checkMove (k:=6) big (5,7) (4,1) (7,0) (5,7) (9,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_3609 big),True.intro⟩
theorem cornerNode100_3611 {n : ℕ} (big : 17<n) : Win n 8 (5,7) (3,2) (6,0) := by
  exact checkMove (k:=7) big (5,7) (3,2) (6,0) (5,7) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_3610 big),True.intro⟩
theorem cornerNode100_3612 {n : ℕ} (big : 17<n) : Win n 5 (5,5) (3,2) (4,0) := by
  exact checkMove (k:=4) big (5,5) (3,2) (4,0) (5,4) (3,2) [(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_1449 big),True.intro⟩
theorem cornerNode100_3613 {n : ℕ} (big : 17<n) : Win n 5 (5,5) (4,1) (7,0) := by
  exact checkMove (k:=4) big (5,5) (4,1) (7,0) (5,5) (9,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1284 big),True.intro⟩
theorem cornerNode100_3614 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (3,2) (6,0) := by
  exact checkMove (k:=5) big (5,5) (3,2) (6,0) (5,5) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_3613 big),True.intro⟩
theorem cornerNode100_3615 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (3,2) (6,1) := by
  exact checkMove (k:=5) big (5,5) (3,2) (6,1) (6,4) (3,2) [(5,1),(6,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_784 big) (by decide : 4≤5)),⟨(liftBudget (cornerNode100_2919 big) (by decide : 4≤5)),⟨(cornerNode100_2920 big),⟨(cornerNode100_2928 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3616 {n : ℕ} (big : 17<n) : Win n 7 (6,6) (3,2) (5,1) := by
  exact checkMove (k:=6) big (6,6) (3,2) (5,1) (5,5) (3,2) [(4,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3612 big) (by decide : 5≤6)),⟨(cornerNode100_3614 big),⟨(cornerNode100_3615 big),True.intro⟩⟩⟩
theorem cornerNode100_3617 {n : ℕ} (big : 17<n) : Win n 3 (4,4) (10,1) (5,0) := by
  exact checkMove (k:=2) big (4,4) (10,1) (5,0) (5,3) (10,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_2933 big),⟨(cornerNode100_2664 big),True.intro⟩⟩
theorem cornerNode100_3618 {n : ℕ} (big : 17<n) : Win n 3 (4,4) (10,1) (7,0) := by
  simpa [Prod.swap] using (p160 big)
theorem cornerNode100_3619 {n : ℕ} (big : 17<n) : Win n 4 (5,5) (10,1) (6,0) := by
  exact checkMove (k:=3) big (5,5) (10,1) (6,0) (4,4) (10,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_3617 big),⟨(cornerNode100_3618 big),True.intro⟩⟩
theorem cornerNode100_3620 {n : ℕ} (big : 17<n) : Win n 4 (5,5) (10,1) (8,0) := by
  exact checkMove (k:=3) big (5,5) (10,1) (8,0) (4,4) (10,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_3618 big),True.intro⟩
theorem cornerNode100_3621 {n : ℕ} (big : 17<n) : Win n 5 (6,6) (10,1) (7,0) := by
  exact checkMove (k:=4) big (6,6) (10,1) (7,0) (5,5) (10,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_3619 big),⟨(cornerNode100_3620 big),True.intro⟩⟩
theorem cornerNode100_3622 {n : ℕ} (big : 17<n) : Win n 6 (6,6) (2,1) (8,0) := by
  exact checkMove (k:=5) big (6,6) (2,1) (8,0) (6,6) (10,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_3621 big),True.intro⟩
theorem cornerNode100_3623 {n : ℕ} (big : 17<n) : Win n 7 (6,6) (3,2) (7,0) := by
  exact checkMove (k:=6) big (6,6) (3,2) (7,0) (6,6) (2,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2479 big) (by decide : 5≤6)),⟨(cornerNode100_3622 big),True.intro⟩⟩
theorem cornerNode100_3624 {n : ℕ} (big : 17<n) : Win n 7 (6,6) (3,2) (7,1) := by
  exact checkMove (k:=6) big (6,6) (3,2) (7,1) (7,5) (3,2) [(6,0),(6,1),(7,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_2942 big),⟨(cornerNode100_2943 big),⟨(cornerNode100_2949 big),⟨(cornerNode100_2968 big),⟨(cornerNode100_3014 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3625 {n : ℕ} (big : 17<n) : Win n 8 (5,7) (3,2) (6,1) := by
  exact checkMove (k:=7) big (5,7) (3,2) (6,1) (6,6) (3,2) [(5,1),(6,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_3616 big),⟨(liftBudget (cornerNode100_2734 big) (by decide : 6≤7)),⟨(cornerNode100_3623 big),⟨(cornerNode100_3624 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3626 {n : ℕ} (big : 17<n) : Win n 9 (5,7) (2,3) (5,1) := by
  exact checkMove (k:=8) big (5,7) (2,3) (5,1) (5,7) (3,2) [(4,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3600 big) (by decide : 7≤8)),⟨(cornerNode100_3611 big),⟨(cornerNode100_3625 big),True.intro⟩⟩⟩
theorem cornerNode100_3627 {n : ℕ} (big : 17<n) : Win n 8 (5,7) (7,3) (4,1) := by
  exact checkMove (k:=7) big (5,7) (7,3) (4,1) (5,7) (6,2) [(3,0),(3,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3569 big),⟨(cornerNode100_3596 big),⟨(cornerNode100_3597 big),True.intro⟩⟩⟩
theorem cornerNode100_3628 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (7,3) (3,1) := by
  exact checkMove (k:=6) big (4,6) (7,3) (3,1) (4,6) (6,2) [(2,0),(2,1),(3,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_3570 big),⟨(cornerNode100_3591 big),⟨(cornerNode100_3593 big),⟨(cornerNode100_3595 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3629 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (4,0) (1,1) := by
  exact checkMove (k:=4) big (3,5) (4,0) (1,1) (3,5) (3,0) [(0,1),(0,2),(2,2)]
    (by decide) (by decide) ⟨(cornerNode100_2173 big),⟨(cornerNode100_2175 big),⟨(cornerNode100_2176 big),True.intro⟩⟩⟩
theorem cornerNode100_3630 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (4,0) (1,2) := by
  exact checkMove (k:=4) big (3,5) (4,0) (1,2) (3,5) (3,1) [(0,2),(0,3),(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_981 big),⟨(cornerNode100_275 big),⟨(cornerNode100_982 big),True.intro⟩⟩⟩
theorem cornerNode100_3631 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (4,0) (3,2) := by
  exact checkMove (k:=4) big (3,5) (4,0) (3,2) (2,4) (4,0) [(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_855 big),True.intro⟩
theorem cornerNode100_3632 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (4,0) (2,1) := by
  exact checkMove (k:=5) big (4,6) (4,0) (2,1) (3,5) (4,0) [(1,1),(1,2),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_3629 big),⟨(cornerNode100_3630 big),⟨(cornerNode100_3631 big),True.intro⟩⟩⟩
theorem cornerNode100_3633 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (4,0) (2,3) := by
  exact checkMove (k:=5) big (4,6) (4,0) (2,3) (4,6) (3,1) [(1,2),(1,4),(2,4)]
    (by decide) (by decide) ⟨(cornerNode100_983 big),⟨(cornerNode100_990 big),⟨(cornerNode100_994 big),True.intro⟩⟩⟩
theorem cornerNode100_3634 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (4,0) (2,3) := by
  exact checkMove (k:=4) big (3,5) (4,0) (2,3) (3,5) (3,1) [(1,2),(1,4)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_276 big) (by decide : 3≤4)),⟨(cornerNode100_949 big),True.intro⟩⟩
theorem cornerNode100_3635 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (4,0) (3,3) := by
  exact checkMove (k:=5) big (4,6) (4,0) (3,3) (3,5) (4,0) [(2,3),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_3634 big),⟨(cornerNode100_3631 big),True.intro⟩⟩
theorem cornerNode100_3636 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (7,3) (3,2) := by
  exact checkMove (k:=6) big (4,6) (7,3) (3,2) (4,6) (4,0) [(2,1),(2,3),(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_3632 big),⟨(cornerNode100_3633 big),⟨(cornerNode100_3635 big),True.intro⟩⟩⟩
theorem cornerNode100_3637 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (7,3) (3,0) := by
  exact checkMove (k:=4) big (3,5) (7,3) (3,0) (3,5) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_259 big),True.intro⟩
theorem cornerNode100_3638 {n : ℕ} (big : 17<n) : Win n 6 (3,5) (7,3) (3,1) := by
  exact checkMove (k:=5) big (3,5) (7,3) (3,1) (2,4) (7,3) [(2,0),(2,1),(2,2),(3,0),(3,2),(4,1),(4,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3393 big) (by decide : 4≤5)),⟨(cornerNode100_3394 big),⟨(cornerNode100_3399 big),⟨(liftBudget (cornerNode100_3400 big) (by decide : 4≤5)),⟨(cornerNode100_3401 big),⟨(cornerNode100_3408 big),⟨(cornerNode100_3414 big),True.intro⟩⟩⟩⟩⟩⟩⟩
theorem cornerNode100_3639 {n : ℕ} (big : 17<n) : Win n 6 (3,5) (7,3) (3,2) := by
  exact checkMove (k:=5) big (3,5) (7,3) (3,2) (2,4) (7,3) [(2,1),(2,2),(3,1),(4,1),(4,2)]
    (by decide) (by decide) ⟨(cornerNode100_3394 big),⟨(cornerNode100_3399 big),⟨(cornerNode100_3420 big),⟨(cornerNode100_3408 big),⟨(cornerNode100_3414 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3640 {n : ℕ} (big : 17<n) : Win n 6 (3,5) (7,3) (4,2) := by
  exact checkMove (k:=5) big (3,5) (7,3) (4,2) (2,4) (7,3) [(3,1),(3,2),(4,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_3420 big),⟨(cornerNode100_3401 big),⟨(cornerNode100_3408 big),⟨(cornerNode100_3426 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3641 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (7,3) (5,0) := by
  exact checkMove (k:=4) big (3,5) (7,3) (5,0) (3,5) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2091 big),True.intro⟩
theorem cornerNode100_3642 {n : ℕ} (big : 17<n) : Win n 6 (3,5) (7,3) (5,2) := by
  exact checkMove (k:=5) big (3,5) (7,3) (5,2) (2,4) (7,3) [(4,1),(4,2),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_3408 big),⟨(cornerNode100_3414 big),⟨(cornerNode100_3433 big),True.intro⟩⟩⟩
theorem cornerNode100_3643 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (7,3) (4,1) := by
  exact checkMove (k:=6) big (4,6) (7,3) (4,1) (3,5) (7,3) [(3,0),(3,1),(3,2),(4,2),(5,0),(5,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3637 big) (by decide : 5≤6)),⟨(cornerNode100_3638 big),⟨(cornerNode100_3639 big),⟨(cornerNode100_3640 big),⟨(liftBudget (cornerNode100_3641 big) (by decide : 5≤6)),⟨(cornerNode100_3642 big),True.intro⟩⟩⟩⟩⟩⟩
theorem cornerNode100_3644 {n : ℕ} (big : 17<n) : Win n 6 (3,5) (7,3) (4,1) := by
  exact checkMove (k:=5) big (3,5) (7,3) (4,1) (3,5) (6,2) [(3,0),(3,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3589 big),⟨(cornerNode100_3590 big),⟨(cornerNode100_3594 big),True.intro⟩⟩⟩
theorem cornerNode100_3645 {n : ℕ} (big : 17<n) : Win n 6 (3,5) (7,3) (6,1) := by
  exact checkMove (k:=5) big (3,5) (7,3) (6,1) (2,4) (7,3) [(5,0),(5,2),(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3438 big) (by decide : 4≤5)),⟨(cornerNode100_3426 big),⟨(liftBudget (cornerNode100_3439 big) (by decide : 4≤5)),True.intro⟩⟩⟩
theorem cornerNode100_3646 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (7,3) (5,2) := by
  exact checkMove (k:=6) big (4,6) (7,3) (5,2) (3,5) (7,3) [(4,1),(4,2),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_3644 big),⟨(cornerNode100_3640 big),⟨(cornerNode100_3645 big),True.intro⟩⟩⟩
theorem cornerNode100_3647 {n : ℕ} (big : 17<n) : Win n 8 (5,7) (7,3) (4,2) := by
  exact checkMove (k:=7) big (5,7) (7,3) (4,2) (4,6) (7,3) [(3,1),(3,2),(4,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_3628 big),⟨(cornerNode100_3636 big),⟨(cornerNode100_3643 big),⟨(cornerNode100_3646 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3648 {n : ℕ} (big : 17<n) : Win n 3 (2,4) (7,1) (2,0) := by
  exact checkMove (k:=2) big (2,4) (7,1) (2,0) (2,3) (7,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_68 big),⟨(cornerNode100_71 big),True.intro⟩⟩
theorem cornerNode100_3649 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (7,1) (3,0) := by
  exact checkMove (k:=3) big (3,5) (7,1) (3,0) (2,4) (7,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_3648 big),⟨(cornerNode100_3437 big),True.intro⟩⟩
theorem cornerNode100_3650 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (7,1) (5,0) := by
  exact checkMove (k:=3) big (3,5) (7,1) (5,0) (2,4) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_3437 big),True.intro⟩
theorem cornerNode100_3651 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (7,1) (4,0) := by
  exact checkMove (k:=4) big (4,6) (7,1) (4,0) (3,5) (7,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3649 big),⟨(cornerNode100_3650 big),True.intro⟩⟩
theorem cornerNode100_3652 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (7,3) (5,0) := by
  exact checkMove (k:=5) big (4,6) (7,3) (5,0) (4,6) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_3651 big),True.intro⟩
theorem cornerNode100_3653 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (7,3) (6,0) := by
  exact checkMove (k:=5) big (4,6) (7,3) (6,0) (4,6) (9,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_3607 big),⟨(cornerNode100_3608 big),True.intro⟩⟩
theorem cornerNode100_3654 {n : ℕ} (big : 17<n) : Win n 8 (5,7) (7,3) (6,1) := by
  exact checkMove (k:=7) big (5,7) (7,3) (6,1) (4,6) (7,3) [(5,0),(5,2),(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3652 big) (by decide : 6≤7)),⟨(cornerNode100_3646 big),⟨(liftBudget (cornerNode100_3653 big) (by decide : 6≤7)),True.intro⟩⟩⟩
theorem cornerNode100_3655 {n : ℕ} (big : 17<n) : Win n 9 (5,7) (2,3) (5,2) := by
  exact checkMove (k:=8) big (5,7) (2,3) (5,2) (5,7) (7,3) [(4,1),(4,2),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_3627 big),⟨(cornerNode100_3647 big),⟨(cornerNode100_3654 big),True.intro⟩⟩⟩
theorem cornerNode100_3656 {n : ℕ} (big : 17<n) : Win n 10 (5,7) (2,6) (4,2) := by
  exact checkMove (k:=9) big (5,7) (2,6) (4,2) (5,7) (2,3) [(3,1),(5,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_3599 big),⟨(cornerNode100_3626 big),⟨(cornerNode100_3655 big),True.intro⟩⟩⟩
theorem cornerNode100_3657 {n : ℕ} (big : 17<n) : Win n 8 (4,6) (2,4) (3,1) := by
  exact checkMove (k:=7) big (4,6) (2,4) (3,1) (4,6) (2,3) [(3,0),(4,0),(4,2)]
    (by decide) (by decide) ⟨(cornerNode100_3334 big),⟨(cornerNode100_3335 big),⟨(cornerNode100_3336 big),True.intro⟩⟩⟩
theorem cornerNode100_3658 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (2,2) (3,0) := by
  exact checkMove (k:=5) big (4,6) (2,2) (3,0) (4,6) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_931 big),True.intro⟩
theorem cornerNode100_3659 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (8,1) (1,0) := by
  exact checkMove (k:=0) big (2,2) (8,1) (1,0) (2,2) (1,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3660 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (8,1) (3,0) := by
  exact checkMove (k:=0) big (2,2) (8,1) (3,0) (2,2) (3,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3661 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (8,1) (2,0) := by
  exact checkMove (k:=1) big (3,3) (8,1) (2,0) (2,2) (8,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_3659 big),⟨(cornerNode100_3660 big),True.intro⟩⟩
theorem cornerNode100_3662 {n : ℕ} (big : 17<n) : Win n 3 (2,4) (8,1) (3,0) := by
  exact checkMove (k:=2) big (2,4) (8,1) (3,0) (3,3) (8,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_3661 big),⟨(cornerNode100_1261 big),True.intro⟩⟩
theorem cornerNode100_3663 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (8,1) (4,0) := by
  exact checkMove (k:=3) big (3,5) (8,1) (4,0) (2,4) (8,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3662 big),⟨(cornerNode100_3379 big),True.intro⟩⟩
theorem cornerNode100_3664 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (8,1) (6,0) := by
  exact checkMove (k:=3) big (3,5) (8,1) (6,0) (2,4) (8,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3379 big),True.intro⟩
theorem cornerNode100_3665 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (8,1) (5,0) := by
  exact checkMove (k:=4) big (4,6) (8,1) (5,0) (3,5) (8,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_3663 big),⟨(cornerNode100_3664 big),True.intro⟩⟩
theorem cornerNode100_3666 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (3,1) (6,0) := by
  exact checkMove (k:=5) big (4,6) (3,1) (6,0) (4,6) (8,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3665 big),True.intro⟩
theorem cornerNode100_3667 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (2,2) (5,0) := by
  exact checkMove (k:=6) big (4,6) (2,2) (5,0) (4,6) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_3666 big),True.intro⟩
theorem cornerNode100_3668 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (2,2) (5,1) := by
  exact checkMove (k:=6) big (4,6) (2,2) (5,1) (5,5) (2,2) [(4,1),(5,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_1273 big),⟨(cornerNode100_1275 big),⟨(cornerNode100_1286 big),⟨(cornerNode100_1332 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3669 {n : ℕ} (big : 17<n) : Win n 8 (4,6) (2,4) (4,1) := by
  exact checkMove (k:=7) big (4,6) (2,4) (4,1) (4,6) (2,2) [(3,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3658 big) (by decide : 6≤7)),⟨(cornerNode100_3667 big),⟨(cornerNode100_3668 big),True.intro⟩⟩⟩
theorem cornerNode100_3670 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (5,1) (3,2) := by
  exact checkMove (k:=6) big (4,6) (5,1) (3,2) (4,6) (4,0) [(2,1),(2,3),(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_3632 big),⟨(cornerNode100_3633 big),⟨(cornerNode100_3635 big),True.intro⟩⟩⟩
theorem cornerNode100_3671 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (5,1) (3,4) := by
  exact checkMove (k:=6) big (4,6) (5,1) (3,4) (4,6) (4,2) [(2,3),(2,5)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_998 big) (by decide : 5≤6)),⟨(cornerNode100_1018 big),True.intro⟩⟩
theorem cornerNode100_3672 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (5,2) (3,3) := by
  exact checkMove (k:=5) big (4,6) (5,2) (3,3) (3,5) (5,2) [(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_3459 big),True.intro⟩
theorem cornerNode100_3673 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (5,1) (4,4) := by
  exact checkMove (k:=6) big (4,6) (5,1) (4,4) (4,6) (5,2) [(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_3672 big),True.intro⟩
theorem cornerNode100_3674 {n : ℕ} (big : 17<n) : Win n 8 (4,6) (2,4) (4,3) := by
  exact checkMove (k:=7) big (4,6) (2,4) (4,3) (4,6) (5,1) [(3,2),(3,4),(4,4)]
    (by decide) (by decide) ⟨(cornerNode100_3670 big),⟨(cornerNode100_3671 big),⟨(cornerNode100_3673 big),True.intro⟩⟩⟩
theorem cornerNode100_3675 {n : ℕ} (big : 17<n) : Win n 9 (5,7) (2,4) (3,2) := by
  exact checkMove (k:=8) big (5,7) (2,4) (3,2) (4,6) (2,4) [(3,1),(4,1),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_3657 big),⟨(cornerNode100_3669 big),⟨(cornerNode100_3674 big),True.intro⟩⟩⟩
theorem cornerNode100_3676 {n : ℕ} (big : 17<n) : Win n 6 (6,6) (4,2) (5,0) := by
  exact checkMove (k:=5) big (6,6) (4,2) (5,0) (6,6) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1255 big),True.intro⟩
theorem cornerNode100_3677 {n : ℕ} (big : 17<n) : Win n 6 (6,6) (5,1) (8,0) := by
  exact checkMove (k:=5) big (6,6) (5,1) (8,0) (6,6) (10,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_3621 big),True.intro⟩
theorem cornerNode100_3678 {n : ℕ} (big : 17<n) : Win n 7 (6,6) (4,2) (7,0) := by
  exact checkMove (k:=6) big (6,6) (4,2) (7,0) (6,6) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_3677 big),True.intro⟩
theorem cornerNode100_3679 {n : ℕ} (big : 17<n) : Win n 6 (7,5) (4,2) (6,1) := by
  exact checkMove (k:=5) big (7,5) (4,2) (6,1) (6,4) (4,2) [(5,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3265 big) (by decide : 4≤5)),⟨(cornerNode100_3266 big),⟨(cornerNode100_3273 big),True.intro⟩⟩⟩
theorem cornerNode100_3680 {n : ℕ} (big : 17<n) : Win n 5 (7,5) (4,2) (7,0) := by
  exact checkMove (k:=4) big (7,5) (4,2) (7,0) (7,5) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2956 big),True.intro⟩
theorem cornerNode100_3681 {n : ℕ} (big : 17<n) : Win n 5 (7,5) (3,1) (7,0) := by
  exact checkMove (k:=4) big (7,5) (3,1) (7,0) (7,5) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2956 big),True.intro⟩
theorem cornerNode100_3682 {n : ℕ} (big : 17<n) : Win n 5 (7,5) (3,1) (9,0) := by
  exact checkMove (k:=4) big (7,5) (3,1) (9,0) (7,5) (11,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2966 big),True.intro⟩
theorem cornerNode100_3683 {n : ℕ} (big : 17<n) : Win n 6 (7,5) (4,2) (8,0) := by
  exact checkMove (k:=5) big (7,5) (4,2) (8,0) (7,5) (3,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3681 big),⟨(cornerNode100_3682 big),True.intro⟩⟩
theorem cornerNode100_3684 {n : ℕ} (big : 17<n) : Win n 4 (8,4) (4,2) (7,0) := by
  exact checkMove (k:=3) big (8,4) (4,2) (7,0) (8,4) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2982 big),True.intro⟩
theorem cornerNode100_3685 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (4,2) (7,1) := by
  exact checkMove (k:=4) big (8,4) (4,2) (7,1) (7,3) (4,2) [(6,1),(7,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_3267 big),⟨(liftBudget (cornerNode100_1315 big) (by decide : 3≤4)),⟨(cornerNode100_3268 big),⟨(cornerNode100_3272 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3686 {n : ℕ} (big : 17<n) : Win n 4 (8,4) (3,1) (7,0) := by
  exact checkMove (k:=3) big (8,4) (3,1) (7,0) (8,4) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2982 big),True.intro⟩
theorem cornerNode100_3687 {n : ℕ} (big : 17<n) : Win n 4 (8,4) (3,1) (9,0) := by
  exact checkMove (k:=3) big (8,4) (3,1) (9,0) (8,4) (11,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2986 big),True.intro⟩
theorem cornerNode100_3688 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (4,2) (8,0) := by
  exact checkMove (k:=4) big (8,4) (4,2) (8,0) (8,4) (3,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3686 big),⟨(cornerNode100_3687 big),True.intro⟩⟩
theorem cornerNode100_3689 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (4,2) (9,0) := by
  exact checkMove (k:=4) big (8,4) (4,2) (9,0) (8,4) (10,2) [(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_2994 big),True.intro⟩
theorem cornerNode100_3690 {n : ℕ} (big : 17<n) : Win n 4 (9,3) (4,2) (8,0) := by
  exact checkMove (k:=3) big (9,3) (4,2) (8,0) (9,3) (7,2) [(9,1)]
    (by decide) (by decide) ⟨(cornerNode100_2996 big),True.intro⟩
theorem cornerNode100_3691 {n : ℕ} (big : 17<n) : Win n 4 (9,3) (4,2) (8,1) := by
  exact checkMove (k:=3) big (9,3) (4,2) (8,1) (9,3) (6,2) [(7,0),(9,0),(9,1)]
    (by decide) (by decide) ⟨(cornerNode100_2969 big),⟨(cornerNode100_2972 big),⟨(cornerNode100_2978 big),True.intro⟩⟩⟩
theorem cornerNode100_3692 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (4,2) (8,0) := by
  exact checkMove (k:=0) big (9,2) (4,2) (8,0) (9,2) (6,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3693 {n : ℕ} (big : 17<n) : Win n 2 (9,2) (4,2) (10,0) := by
  exact checkMove (k:=1) big (9,2) (4,2) (10,0) (9,2) (11,9) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3059 big),True.intro⟩
theorem cornerNode100_3694 {n : ℕ} (big : 17<n) : Win n 3 (9,3) (4,2) (9,0) := by
  exact checkMove (k:=2) big (9,3) (4,2) (9,0) (9,2) (4,2) [(8,0),(10,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3692 big) (by decide : 1≤2)),⟨(cornerNode100_3693 big),True.intro⟩⟩
theorem cornerNode100_3695 {n : ℕ} (big : 17<n) : Win n 4 (9,3) (4,2) (10,0) := by
  exact checkMove (k:=3) big (9,3) (4,2) (10,0) (9,3) (11,2) [(9,1)]
    (by decide) (by decide) ⟨(cornerNode100_3007 big),True.intro⟩
theorem cornerNode100_3696 {n : ℕ} (big : 17<n) : Win n 4 (9,3) (4,2) (10,1) := by
  exact checkMove (k:=3) big (9,3) (4,2) (10,1) (9,3) (11,9) [(9,0),(9,1),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_3057 big),⟨(cornerNode100_3058 big),⟨(liftBudget (cornerNode100_3060 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_3697 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (4,2) (9,1) := by
  exact checkMove (k:=4) big (8,4) (4,2) (9,1) (9,3) (4,2) [(8,0),(8,1),(9,0),(10,0),(10,1)]
    (by decide) (by decide) ⟨(cornerNode100_3690 big),⟨(cornerNode100_3691 big),⟨(liftBudget (cornerNode100_3694 big) (by decide : 3≤4)),⟨(cornerNode100_3695 big),⟨(cornerNode100_3696 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3698 {n : ℕ} (big : 17<n) : Win n 6 (7,5) (4,2) (8,1) := by
  exact checkMove (k:=5) big (7,5) (4,2) (8,1) (8,4) (4,2) [(7,0),(7,1),(8,0),(9,0),(9,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3684 big) (by decide : 4≤5)),⟨(cornerNode100_3685 big),⟨(cornerNode100_3688 big),⟨(cornerNode100_3689 big),⟨(cornerNode100_3697 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3699 {n : ℕ} (big : 17<n) : Win n 7 (6,6) (4,2) (7,1) := by
  exact checkMove (k:=6) big (6,6) (4,2) (7,1) (7,5) (4,2) [(6,1),(7,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_3679 big),⟨(liftBudget (cornerNode100_3680 big) (by decide : 5≤6)),⟨(cornerNode100_3683 big),⟨(cornerNode100_3698 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3700 {n : ℕ} (big : 17<n) : Win n 8 (6,6) (2,4) (6,1) := by
  exact checkMove (k:=7) big (6,6) (2,4) (6,1) (6,6) (4,2) [(5,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3676 big) (by decide : 6≤7)),⟨(cornerNode100_3678 big),⟨(cornerNode100_3699 big),True.intro⟩⟩⟩
theorem cornerNode100_3701 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (3,3) (4,0) := by
  exact checkMove (k:=4) big (6,4) (3,3) (4,0) (6,4) (3,2) [(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_784 big),True.intro⟩
theorem cornerNode100_3702 {n : ℕ} (big : 17<n) : Win n 4 (6,4) (3,3) (5,0) := by
  exact checkMove (k:=3) big (6,4) (3,3) (5,0) (6,4) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1287 big),True.intro⟩
theorem cornerNode100_3703 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (3,3) (5,2) := by
  exact checkMove (k:=4) big (6,4) (3,3) (5,2) (7,3) (3,3) [(4,1),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1457 big) (by decide : 3≤4)),⟨(cornerNode100_1460 big),True.intro⟩⟩
theorem cornerNode100_3704 {n : ℕ} (big : 17<n) : Win n 6 (7,5) (3,3) (4,1) := by
  exact checkMove (k:=5) big (7,5) (3,3) (4,1) (6,4) (3,3) [(4,0),(5,0),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_3701 big),⟨(liftBudget (cornerNode100_3702 big) (by decide : 4≤5)),⟨(cornerNode100_3703 big),True.intro⟩⟩⟩
theorem cornerNode100_3705 {n : ℕ} (big : 17<n) : Win n 6 (7,5) (3,3) (6,1) := by
  exact checkMove (k:=5) big (7,5) (3,3) (6,1) (7,4) (3,3) [(5,0),(5,2),(6,2),(7,0),(7,1),(7,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1454 big) (by decide : 4≤5)),⟨(cornerNode100_1461 big),⟨(cornerNode100_1474 big),⟨(cornerNode100_1479 big),⟨(cornerNode100_1487 big),⟨(cornerNode100_1488 big),True.intro⟩⟩⟩⟩⟩⟩
theorem cornerNode100_3706 {n : ℕ} (big : 17<n) : Win n 6 (7,5) (3,3) (6,2) := by
  exact checkMove (k:=5) big (7,5) (3,3) (6,2) (7,4) (3,3) [(5,2),(6,1),(7,1),(7,2)]
    (by decide) (by decide) ⟨(cornerNode100_1461 big),⟨(cornerNode100_1496 big),⟨(cornerNode100_1487 big),⟨(cornerNode100_1488 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3707 {n : ℕ} (big : 17<n) : Win n 7 (7,5) (2,4) (5,2) := by
  exact checkMove (k:=6) big (7,5) (2,4) (5,2) (7,5) (3,3) [(4,1),(6,1),(6,2)]
    (by decide) (by decide) ⟨(cornerNode100_3704 big),⟨(cornerNode100_3705 big),⟨(cornerNode100_3706 big),True.intro⟩⟩⟩
theorem cornerNode100_3708 {n : ℕ} (big : 17<n) : Win n 3 (5,2) (2,4) (3,1) := by
  exact checkMove (k:=2) big (5,2) (2,4) (3,1) (5,2) (2,3) [(3,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_717 big),⟨(liftBudget (cornerNode100_718 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_3709 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (2,4) (3,2) := by
  exact checkMove (k:=3) big (6,3) (2,4) (3,2) (5,2) (2,4) [(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_3708 big),True.intro⟩
theorem cornerNode100_3710 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (2,4) (4,3) := by
  exact checkMove (k:=4) big (7,4) (2,4) (4,3) (6,3) (2,4) [(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_3709 big),True.intro⟩
theorem cornerNode100_3711 {n : ℕ} (big : 17<n) : Win n 4 (7,4) (4,4) (5,1) := by
  exact checkMove (k:=3) big (7,4) (4,4) (5,1) (6,3) (4,4) [(5,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1521 big) (by decide : 2≤3)),⟨(cornerNode100_1522 big),⟨(cornerNode100_1523 big),True.intro⟩⟩⟩
theorem cornerNode100_3712 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (4,4) (6,1) := by
  exact checkMove (k:=4) big (7,4) (4,4) (6,1) (6,3) (4,4) [(5,0),(5,1),(6,0),(7,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1521 big) (by decide : 2≤4)),⟨(cornerNode100_1525 big),⟨(liftBudget (cornerNode100_1522 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_1527 big) (by decide : 2≤4)),True.intro⟩⟩⟩⟩
theorem cornerNode100_3713 {n : ℕ} (big : 17<n) : Win n 6 (7,4) (2,4) (5,2) := by
  exact checkMove (k:=5) big (7,4) (2,4) (5,2) (7,4) (4,4) [(5,1),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3711 big) (by decide : 4≤5)),⟨(cornerNode100_3712 big),True.intro⟩⟩
theorem cornerNode100_3714 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (4,2) (7,1) := by
  exact checkMove (k:=4) big (7,4) (4,2) (7,1) (7,3) (4,2) [(6,1),(7,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_3267 big),⟨(liftBudget (cornerNode100_1315 big) (by decide : 3≤4)),⟨(cornerNode100_3268 big),⟨(cornerNode100_3272 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3715 {n : ℕ} (big : 17<n) : Win n 6 (7,4) (2,4) (6,2) := by
  exact checkMove (k:=5) big (7,4) (2,4) (6,2) (7,4) (4,2) [(6,1),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2580 big) (by decide : 4≤5)),⟨(cornerNode100_3714 big),True.intro⟩⟩
theorem cornerNode100_3716 {n : ℕ} (big : 17<n) : Win n 7 (7,5) (2,4) (5,3) := by
  exact checkMove (k:=6) big (7,5) (2,4) (5,3) (7,4) (2,4) [(4,3),(5,2),(6,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3710 big) (by decide : 5≤6)),⟨(cornerNode100_3713 big),⟨(cornerNode100_3715 big),True.intro⟩⟩⟩
theorem cornerNode100_3717 {n : ℕ} (big : 17<n) : Win n 5 (7,5) (4,2) (5,0) := by
  exact checkMove (k:=4) big (7,5) (4,2) (5,0) (6,4) (4,2) [(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_1339 big),True.intro⟩
theorem cornerNode100_3718 {n : ℕ} (big : 17<n) : Win n 6 (7,5) (4,2) (7,1) := by
  exact checkMove (k:=5) big (7,5) (4,2) (7,1) (7,4) (4,2) [(6,1),(7,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2580 big) (by decide : 4≤5)),⟨(cornerNode100_2581 big),⟨(cornerNode100_2582 big),⟨(cornerNode100_2594 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3719 {n : ℕ} (big : 17<n) : Win n 7 (7,5) (2,4) (6,1) := by
  exact checkMove (k:=6) big (7,5) (2,4) (6,1) (7,5) (4,2) [(5,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3717 big) (by decide : 5≤6)),⟨(liftBudget (cornerNode100_3680 big) (by decide : 5≤6)),⟨(cornerNode100_3718 big),True.intro⟩⟩⟩
theorem cornerNode100_3720 {n : ℕ} (big : 17<n) : Win n 3 (6,2) (3,3) (4,1) := by
  exact checkMove (k:=2) big (6,2) (3,3) (4,1) (6,1) (3,3) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1462 big),True.intro⟩
theorem cornerNode100_3721 {n : ℕ} (big : 17<n) : Win n 4 (7,3) (3,3) (4,0) := by
  exact checkMove (k:=3) big (7,3) (3,3) (4,0) (6,2) (3,3) [(4,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3720 big),⟨(liftBudget (cornerNode100_1456 big) (by decide : 1≤3)),True.intro⟩⟩
theorem cornerNode100_3722 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (3,3) (5,0) := by
  exact checkMove (k:=2) big (7,3) (3,3) (5,0) (7,3) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1311 big),True.intro⟩
theorem cornerNode100_3723 {n : ℕ} (big : 17<n) : Win n 4 (7,3) (3,3) (5,2) := by
  exact checkMove (k:=3) big (7,3) (3,3) (5,2) (7,2) (3,3) [(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_1463 big),True.intro⟩
theorem cornerNode100_3724 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (3,3) (4,1) := by
  exact checkMove (k:=4) big (8,4) (3,3) (4,1) (7,3) (3,3) [(4,0),(5,0),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_3721 big),⟨(liftBudget (cornerNode100_3722 big) (by decide : 3≤4)),⟨(cornerNode100_3723 big),True.intro⟩⟩⟩
theorem cornerNode100_3725 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (3,3) (7,1) := by
  exact checkMove (k:=2) big (7,3) (3,3) (7,1) (7,3) (5,1) [(7,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1305 big),⟨(cornerNode100_1308 big),True.intro⟩⟩
theorem cornerNode100_3726 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (3,3) (6,1) := by
  exact checkMove (k:=4) big (8,4) (3,3) (6,1) (7,3) (3,3) [(5,0),(5,2),(7,0),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3722 big) (by decide : 3≤4)),⟨(cornerNode100_3723 big),⟨(liftBudget (cornerNode100_1481 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_3725 big) (by decide : 3≤4)),True.intro⟩⟩⟩⟩
theorem cornerNode100_3727 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (3,3) (6,2) := by
  exact checkMove (k:=4) big (8,4) (3,3) (6,2) (8,3) (3,3) [(5,2),(6,1),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_1464 big),⟨(cornerNode100_1467 big),⟨(cornerNode100_1473 big),True.intro⟩⟩⟩
theorem cornerNode100_3728 {n : ℕ} (big : 17<n) : Win n 6 (8,4) (2,4) (5,2) := by
  exact checkMove (k:=5) big (8,4) (2,4) (5,2) (8,4) (3,3) [(4,1),(6,1),(6,2)]
    (by decide) (by decide) ⟨(cornerNode100_3724 big),⟨(cornerNode100_3726 big),⟨(cornerNode100_3727 big),True.intro⟩⟩⟩
theorem cornerNode100_3729 {n : ℕ} (big : 17<n) : Win n 4 (6,2) (2,4) (3,2) := by
  exact checkMove (k:=3) big (6,2) (2,4) (3,2) (5,2) (2,4) [(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_3708 big),True.intro⟩
theorem cornerNode100_3730 {n : ℕ} (big : 17<n) : Win n 5 (7,3) (2,4) (4,3) := by
  exact checkMove (k:=4) big (7,3) (2,4) (4,3) (6,2) (2,4) [(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_3729 big),True.intro⟩
theorem cornerNode100_3731 {n : ℕ} (big : 17<n) : Win n 5 (7,3) (2,4) (5,2) := by
  exact checkMove (k:=4) big (7,3) (2,4) (5,2) (7,3) (3,3) [(4,1),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1457 big) (by decide : 3≤4)),⟨(cornerNode100_1460 big),True.intro⟩⟩
theorem cornerNode100_3732 {n : ℕ} (big : 17<n) : Win n 6 (8,4) (2,4) (5,3) := by
  exact checkMove (k:=5) big (8,4) (2,4) (5,3) (7,3) (2,4) [(4,3),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_3730 big),⟨(cornerNode100_3731 big),True.intro⟩⟩
theorem cornerNode100_3733 {n : ℕ} (big : 17<n) : Win n 4 (8,4) (5,4) (6,1) := by
  exact checkMove (k:=3) big (8,4) (5,4) (6,1) (7,3) (5,4) [(6,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2670 big) (by decide : 2≤3)),⟨(cornerNode100_2672 big),⟨(cornerNode100_2677 big),True.intro⟩⟩⟩
theorem cornerNode100_3734 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (5,4) (7,1) := by
  exact checkMove (k:=4) big (8,4) (5,4) (7,1) (7,3) (5,4) [(6,0),(6,1),(7,0),(8,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2670 big) (by decide : 2≤4)),⟨(cornerNode100_2671 big),⟨(liftBudget (cornerNode100_2672 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_2674 big) (by decide : 2≤4)),True.intro⟩⟩⟩⟩
theorem cornerNode100_3735 {n : ℕ} (big : 17<n) : Win n 6 (8,4) (2,4) (6,2) := by
  exact checkMove (k:=5) big (8,4) (2,4) (6,2) (8,4) (5,4) [(6,1),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3733 big) (by decide : 4≤5)),⟨(cornerNode100_3734 big),True.intro⟩⟩
theorem cornerNode100_3736 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (10,4) (8,0) := by
  simpa [Prod.swap] using (p220 big)
theorem cornerNode100_3737 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (10,4) (8,1) := by
  exact checkMove (k:=2) big (8,3) (10,4) (8,1) (8,3) (10,1) [(7,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2555 big),⟨(cornerNode100_2557 big),True.intro⟩⟩
theorem cornerNode100_3738 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (10,4) (8,0) := by
  simpa [Prod.swap] using (p6 big)
theorem cornerNode100_3739 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (10,4) (9,0) := by
  simpa [Prod.swap] using (p221 big)
theorem cornerNode100_3740 {n : ℕ} (big : 17<n) : Win n 4 (8,3) (6,0) (9,1) := by
  exact checkMove (k:=3) big (8,3) (6,0) (9,1) (8,3) (10,4) [(8,0),(8,1),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3736 big),⟨(cornerNode100_3737 big),⟨(liftBudget (cornerNode100_3739 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_3741 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (6,0) (8,1) := by
  exact checkMove (k:=4) big (8,4) (6,0) (8,1) (8,3) (6,0) [(9,1)]
    (by decide) (by decide) ⟨(cornerNode100_3740 big),True.intro⟩
theorem cornerNode100_3742 {n : ℕ} (big : 17<n) : Win n 6 (8,4) (2,4) (7,2) := by
  exact checkMove (k:=5) big (8,4) (2,4) (7,2) (8,4) (6,0) [(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_3741 big),True.intro⟩
theorem cornerNode100_3743 {n : ℕ} (big : 17<n) : Win n 7 (7,5) (2,4) (6,3) := by
  exact checkMove (k:=6) big (7,5) (2,4) (6,3) (8,4) (2,4) [(5,2),(5,3),(6,2),(7,2)]
    (by decide) (by decide) ⟨(cornerNode100_3728 big),⟨(cornerNode100_3732 big),⟨(cornerNode100_3735 big),⟨(cornerNode100_3742 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3744 {n : ℕ} (big : 17<n) : Win n 7 (7,5) (2,4) (7,1) := by
  exact checkMove (k:=6) big (7,5) (2,4) (7,1) (7,5) (4,2) [(6,1),(7,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_3679 big),⟨(liftBudget (cornerNode100_3680 big) (by decide : 5≤6)),⟨(cornerNode100_3683 big),⟨(cornerNode100_3698 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3745 {n : ℕ} (big : 17<n) : Win n 7 (7,5) (2,4) (7,2) := by
  exact checkMove (k:=6) big (7,5) (2,4) (7,2) (7,5) (7,4) [(6,1),(6,2),(8,1),(8,2)]
    (by decide) (by decide) ⟨(cornerNode100_3219 big),⟨(cornerNode100_3221 big),⟨(cornerNode100_3237 big),⟨(cornerNode100_3240 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3746 {n : ℕ} (big : 17<n) : Win n 7 (7,5) (2,4) (7,3) := by
  exact checkMove (k:=6) big (7,5) (2,4) (7,3) (7,5) (7,4) [(6,2),(8,2)]
    (by decide) (by decide) ⟨(cornerNode100_3221 big),⟨(cornerNode100_3240 big),True.intro⟩⟩
theorem cornerNode100_3747 {n : ℕ} (big : 17<n) : Win n 8 (6,6) (2,4) (6,2) := by
  exact checkMove (k:=7) big (6,6) (2,4) (6,2) (7,5) (2,4) [(5,2),(5,3),(6,1),(6,3),(7,1),(7,2),(7,3)]
    (by decide) (by decide) ⟨(cornerNode100_3707 big),⟨(cornerNode100_3716 big),⟨(cornerNode100_3719 big),⟨(cornerNode100_3743 big),⟨(cornerNode100_3744 big),⟨(cornerNode100_3745 big),⟨(cornerNode100_3746 big),True.intro⟩⟩⟩⟩⟩⟩⟩
theorem cornerNode100_3748 {n : ℕ} (big : 17<n) : Win n 6 (7,4) (2,4) (5,3) := by
  exact checkMove (k:=5) big (7,4) (2,4) (5,3) (7,3) (2,4) [(4,3),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_3730 big),⟨(cornerNode100_3731 big),True.intro⟩⟩
theorem cornerNode100_3749 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (2,4) (5,0) := by
  exact checkMove (k:=1) big (6,3) (2,4) (5,0) (5,2) (2,4) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_806 big),True.intro⟩
theorem cornerNode100_3750 {n : ℕ} (big : 17<n) : Win n 2 (7,2) (2,4) (8,0) := by
  exact checkMove (k:=1) big (7,2) (2,4) (8,0) (7,2) (9,4) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_3063 big),True.intro⟩
theorem cornerNode100_3751 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (2,4) (7,0) := by
  exact checkMove (k:=2) big (6,3) (2,4) (7,0) (7,2) (2,4) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_3750 big),True.intro⟩
theorem cornerNode100_3752 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (8,4) (6,0) := by
  exact checkMove (k:=2) big (6,3) (8,4) (6,0) (6,3) (8,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_685 big),True.intro⟩
theorem cornerNode100_3753 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (8,4) (6,1) := by
  exact checkMove (k:=2) big (6,3) (8,4) (6,1) (6,3) (8,1) [(5,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_685 big),⟨(cornerNode100_687 big),True.intro⟩⟩
theorem cornerNode100_3754 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (8,4) (7,0) := by
  simpa [Prod.swap] using (p247 big)
theorem cornerNode100_3755 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (2,4) (7,1) := by
  exact checkMove (k:=3) big (6,3) (2,4) (7,1) (6,3) (8,4) [(6,0),(6,1),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_3752 big),⟨(cornerNode100_3753 big),⟨(liftBudget (cornerNode100_3754 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_3756 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (2,4) (6,1) := by
  exact checkMove (k:=4) big (7,4) (2,4) (6,1) (6,3) (2,4) [(5,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3749 big) (by decide : 2≤4)),⟨(liftBudget (cornerNode100_3751 big) (by decide : 3≤4)),⟨(cornerNode100_3755 big),True.intro⟩⟩⟩
theorem cornerNode100_3757 {n : ℕ} (big : 17<n) : Win n 4 (7,3) (2,4) (6,1) := by
  exact checkMove (k:=3) big (7,3) (2,4) (6,1) (7,3) (4,2) [(5,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_1312 big),⟨(cornerNode100_1315 big),⟨(cornerNode100_1316 big),True.intro⟩⟩⟩
theorem cornerNode100_3758 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (2,4) (7,0) := by
  exact checkMove (k:=2) big (7,3) (2,4) (7,0) (7,2) (2,4) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_3750 big),True.intro⟩

#print axioms cornerNode100_3758
end OMA.S_oeis_a225551.SolUpper100
