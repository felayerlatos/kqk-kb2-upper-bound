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
import U100Track

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolHandoff.RingCert
set_option maxHeartbeats 3000000
set_option linter.unnecessarySeqFocus false

theorem cornerNode100_2484 {n : ℕ} (big : 17<n) : Win n 4 (8,5) (4,1) (7,0) := by
  exact checkMove (k:=3) big (8,5) (4,1) (7,0) (7,4) (4,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_646 big),⟨(cornerNode100_651 big),True.intro⟩⟩
theorem cornerNode100_2485 {n : ℕ} (big : 17<n) : Win n 3 (9,4) (4,1) (8,0) := by
  exact checkMove (k:=2) big (9,4) (4,1) (8,0) (8,3) (4,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_647 big),⟨(cornerNode100_650 big),True.intro⟩⟩
theorem cornerNode100_2486 {n : ℕ} (big : 17<n) : Win n 2 (10,3) (4,1) (9,0) := by
  exact checkMove (k:=1) big (10,3) (4,1) (9,0) (9,2) (4,1) [(8,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_648 big),⟨(cornerNode100_649 big),True.intro⟩⟩
theorem cornerNode100_2487 {n : ℕ} (big : 17<n) : Win n 1 (11,2) (4,1) (10,0) := by
  exact checkMove (k:=0) big (11,2) (4,1) (10,0) (11,2) (10,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2488 {n : ℕ} (big : 17<n) : Win n 1 (11,2) (4,1) (12,0) := by
  exact checkMove (k:=0) big (11,2) (4,1) (12,0) (11,2) (12,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2489 {n : ℕ} (big : 17<n) : Win n 2 (10,3) (4,1) (11,0) := by
  exact checkMove (k:=1) big (10,3) (4,1) (11,0) (11,2) (4,1) [(10,0),(12,0)]
    (by decide) (by decide) ⟨(cornerNode100_2487 big),⟨(cornerNode100_2488 big),True.intro⟩⟩
theorem cornerNode100_2490 {n : ℕ} (big : 17<n) : Win n 3 (9,4) (4,1) (10,0) := by
  exact checkMove (k:=2) big (9,4) (4,1) (10,0) (10,3) (4,1) [(9,0),(11,0)]
    (by decide) (by decide) ⟨(cornerNode100_2486 big),⟨(cornerNode100_2489 big),True.intro⟩⟩
theorem cornerNode100_2491 {n : ℕ} (big : 17<n) : Win n 4 (8,5) (4,1) (9,0) := by
  exact checkMove (k:=3) big (8,5) (4,1) (9,0) (9,4) (4,1) [(8,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_2485 big),⟨(cornerNode100_2490 big),True.intro⟩⟩
theorem cornerNode100_2492 {n : ℕ} (big : 17<n) : Win n 5 (7,6) (4,1) (8,0) := by
  exact checkMove (k:=4) big (7,6) (4,1) (8,0) (8,5) (4,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2484 big),⟨(cornerNode100_2491 big),True.intro⟩⟩
theorem cornerNode100_2493 {n : ℕ} (big : 17<n) : Win n 6 (7,7) (4,1) (7,0) := by
  exact checkMove (k:=5) big (7,7) (4,1) (7,0) (7,6) (4,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2483 big),⟨(cornerNode100_2492 big),True.intro⟩⟩
theorem cornerNode100_2494 {n : ℕ} (big : 17<n) : Win n 7 (7,7) (3,1) (6,0) := by
  exact checkMove (k:=6) big (7,7) (3,1) (6,0) (7,7) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2493 big),True.intro⟩
theorem cornerNode100_2495 {n : ℕ} (big : 17<n) : Win n 8 (7,7) (2,2) (5,0) := by
  exact checkMove (k:=7) big (7,7) (2,2) (5,0) (7,7) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_2494 big),True.intro⟩
theorem cornerNode100_2496 {n : ℕ} (big : 17<n) : Win n 7 (6,6) (2,2) (4,1) := by
  exact checkMove (k:=6) big (6,6) (2,2) (4,1) (5,5) (2,2) [(3,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2460 big) (by decide : 5≤6)),⟨(cornerNode100_1275 big),⟨(cornerNode100_2470 big),True.intro⟩⟩⟩
theorem cornerNode100_2497 {n : ℕ} (big : 17<n) : Win n 6 (6,6) (1,1) (5,0) := by
  exact checkMove (k:=5) big (6,6) (1,1) (5,0) (6,6) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1255 big),True.intro⟩
theorem cornerNode100_2498 {n : ℕ} (big : 17<n) : Win n 1 (3,2) (9,1) (2,0) := by
  exact checkMove (k:=0) big (3,2) (9,1) (2,0) (3,2) (2,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2499 {n : ℕ} (big : 17<n) : Win n 1 (3,2) (9,1) (4,0) := by
  exact checkMove (k:=0) big (3,2) (9,1) (4,0) (3,2) (4,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2500 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (9,1) (3,0) := by
  exact checkMove (k:=1) big (4,3) (9,1) (3,0) (3,2) (9,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2498 big),⟨(cornerNode100_2499 big),True.intro⟩⟩
theorem cornerNode100_2501 {n : ℕ} (big : 17<n) : Win n 3 (4,4) (9,1) (4,0) := by
  exact checkMove (k:=2) big (4,4) (9,1) (4,0) (4,3) (9,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2500 big),⟨(cornerNode100_1367 big),True.intro⟩⟩
theorem cornerNode100_2502 {n : ℕ} (big : 17<n) : Win n 3 (4,4) (9,1) (6,0) := by
  simpa [Prod.swap] using (swapWin (p1726 big))
theorem cornerNode100_2503 {n : ℕ} (big : 17<n) : Win n 4 (5,5) (9,1) (5,0) := by
  exact checkMove (k:=3) big (5,5) (9,1) (5,0) (4,4) (9,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_2501 big),⟨(cornerNode100_2502 big),True.intro⟩⟩
theorem cornerNode100_2504 {n : ℕ} (big : 17<n) : Win n 4 (5,5) (9,1) (7,0) := by
  exact checkMove (k:=3) big (5,5) (9,1) (7,0) (4,4) (9,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_2502 big),True.intro⟩
theorem cornerNode100_2505 {n : ℕ} (big : 17<n) : Win n 5 (6,6) (9,1) (6,0) := by
  exact checkMove (k:=4) big (6,6) (9,1) (6,0) (5,5) (9,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2503 big),⟨(cornerNode100_2504 big),True.intro⟩⟩
theorem cornerNode100_2506 {n : ℕ} (big : 17<n) : Win n 6 (6,6) (1,1) (7,0) := by
  exact checkMove (k:=5) big (6,6) (1,1) (7,0) (6,6) (9,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_2505 big),True.intro⟩
theorem cornerNode100_2507 {n : ℕ} (big : 17<n) : Win n 7 (6,6) (2,2) (6,0) := by
  exact checkMove (k:=6) big (6,6) (2,2) (6,0) (6,6) (1,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2497 big),⟨(cornerNode100_2506 big),True.intro⟩⟩
theorem cornerNode100_2508 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (2,2) (5,1) := by
  exact checkMove (k:=5) big (6,5) (2,2) (5,1) (5,4) (2,2) [(4,1),(5,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_713 big) (by decide : 4≤5)),⟨(liftBudget (cornerNode100_1405 big) (by decide : 4≤5)),⟨(cornerNode100_2461 big),⟨(cornerNode100_2469 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2509 {n : ℕ} (big : 17<n) : Win n 5 (6,5) (1,1) (6,0) := by
  exact checkMove (k:=4) big (6,5) (1,1) (6,0) (6,5) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_652 big),True.intro⟩
theorem cornerNode100_2510 {n : ℕ} (big : 17<n) : Win n 1 (5,2) (10,1) (4,0) := by
  exact checkMove (k:=0) big (5,2) (10,1) (4,0) (5,2) (4,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2511 {n : ℕ} (big : 17<n) : Win n 1 (5,2) (10,1) (6,0) := by
  simpa [Prod.swap] using (p948 big)
theorem cornerNode100_2512 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (10,1) (5,0) := by
  exact checkMove (k:=1) big (6,3) (10,1) (5,0) (5,2) (10,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_2510 big),⟨(cornerNode100_2511 big),True.intro⟩⟩
theorem cornerNode100_2515 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (10,1) (7,0) := by
  simpa [Prod.swap] using (swapWin (p1464 big))
theorem cornerNode100_2516 {n : ℕ} (big : 17<n) : Win n 3 (5,4) (10,1) (6,0) := by
  exact checkMove (k:=2) big (5,4) (10,1) (6,0) (6,3) (10,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2512 big),⟨(cornerNode100_2515 big),True.intro⟩⟩
theorem cornerNode100_2517 {n : ℕ} (big : 17<n) : Win n 3 (5,4) (10,1) (8,0) := by
  exact checkMove (k:=2) big (5,4) (10,1) (8,0) (6,3) (10,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2515 big),True.intro⟩
theorem cornerNode100_2518 {n : ℕ} (big : 17<n) : Win n 4 (6,5) (10,1) (7,0) := by
  exact checkMove (k:=3) big (6,5) (10,1) (7,0) (5,4) (10,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2516 big),⟨(cornerNode100_2517 big),True.intro⟩⟩
theorem cornerNode100_2519 {n : ℕ} (big : 17<n) : Win n 5 (6,5) (1,1) (8,0) := by
  exact checkMove (k:=4) big (6,5) (1,1) (8,0) (6,5) (10,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2518 big),True.intro⟩
theorem cornerNode100_2520 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (2,2) (7,0) := by
  exact checkMove (k:=5) big (6,5) (2,2) (7,0) (6,5) (1,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2509 big),⟨(cornerNode100_2519 big),True.intro⟩⟩
theorem cornerNode100_2521 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (5,2) (6,0) := by
  exact checkMove (k:=2) big (8,3) (5,2) (6,0) (8,3) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_647 big),True.intro⟩
theorem cornerNode100_2522 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (10,7) (8,0) := by
  exact checkMove (k:=0) big (8,2) (10,7) (8,0) (8,2) (3,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2523 {n : ℕ} (big : 17<n) : Win n 2 (8,2) (5,2) (9,0) := by
  exact checkMove (k:=1) big (8,2) (5,2) (9,0) (8,2) (10,7) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2522 big),True.intro⟩
theorem cornerNode100_2524 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (5,2) (8,0) := by
  exact checkMove (k:=2) big (8,3) (5,2) (8,0) (8,2) (5,2) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2523 big),True.intro⟩
theorem cornerNode100_2525 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (6,1) (9,0) := by
  exact checkMove (k:=0) big (8,2) (6,1) (9,0) (8,2) (9,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2526 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (6,1) (8,0) := by
  exact checkMove (k:=1) big (8,3) (6,1) (8,0) (8,2) (6,1) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2525 big),True.intro⟩
theorem cornerNode100_2527 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (5,2) (8,1) := by
  exact checkMove (k:=2) big (8,3) (5,2) (8,1) (8,3) (6,1) [(8,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2526 big),⟨(cornerNode100_1471 big),True.intro⟩⟩
theorem cornerNode100_2528 {n : ℕ} (big : 17<n) : Win n 4 (7,4) (5,2) (7,1) := by
  exact checkMove (k:=3) big (7,4) (5,2) (7,1) (8,3) (5,2) [(6,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_2521 big),⟨(cornerNode100_2524 big),⟨(cornerNode100_2527 big),True.intro⟩⟩⟩
theorem cornerNode100_2529 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (2,2) (6,0) := by
  exact checkMove (k:=4) big (7,4) (2,2) (6,0) (7,4) (5,2) [(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_2528 big),True.intro⟩
theorem cornerNode100_2530 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (2,2) (6,1) := by
  exact checkMove (k:=4) big (7,4) (2,2) (6,1) (6,3) (2,2) [(5,0),(5,1),(6,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2462 big) (by decide : 3≤4)),⟨(cornerNode100_2463 big),⟨(liftBudget (cornerNode100_2466 big) (by decide : 3≤4)),⟨(cornerNode100_2467 big),⟨(cornerNode100_2468 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_2531 {n : ℕ} (big : 17<n) : Win n 3 (7,4) (4,1) (7,0) := by
  exact checkMove (k:=2) big (7,4) (4,1) (7,0) (7,3) (4,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_733 big),⟨(cornerNode100_739 big),True.intro⟩⟩
theorem cornerNode100_2532 {n : ℕ} (big : 17<n) : Win n 4 (7,4) (1,1) (6,0) := by
  exact checkMove (k:=3) big (7,4) (1,1) (6,0) (7,4) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2531 big),True.intro⟩
theorem cornerNode100_2533 {n : ℕ} (big : 17<n) : Win n 1 (6,2) (10,1) (5,0) := by
  simpa [Prod.swap] using (p105 big)
theorem cornerNode100_2534 {n : ℕ} (big : 17<n) : Win n 1 (6,2) (10,1) (7,0) := by
  simpa [Prod.swap] using (p3 big)
theorem cornerNode100_2535 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (10,1) (6,0) := by
  exact checkMove (k:=1) big (6,3) (10,1) (6,0) (6,2) (10,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2533 big),⟨(cornerNode100_2534 big),True.intro⟩⟩
theorem cornerNode100_2536 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (10,1) (8,0) := by
  exact checkMove (k:=1) big (6,3) (10,1) (8,0) (6,2) (10,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2534 big),True.intro⟩
theorem cornerNode100_2537 {n : ℕ} (big : 17<n) : Win n 3 (7,4) (10,1) (7,0) := by
  exact checkMove (k:=2) big (7,4) (10,1) (7,0) (6,3) (10,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2535 big),⟨(cornerNode100_2536 big),True.intro⟩⟩
theorem cornerNode100_2538 {n : ℕ} (big : 17<n) : Win n 4 (7,4) (1,1) (8,0) := by
  exact checkMove (k:=3) big (7,4) (1,1) (8,0) (7,4) (10,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2537 big),True.intro⟩
theorem cornerNode100_2539 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (2,2) (7,0) := by
  exact checkMove (k:=4) big (7,4) (2,2) (7,0) (7,4) (1,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2532 big),⟨(cornerNode100_2538 big),True.intro⟩⟩
theorem cornerNode100_2542 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (9,2) (6,0) := by
  simpa [Prod.swap] using (swapWin (p1636 big))
theorem cornerNode100_2543 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (9,2) (6,1) := by
  exact checkMove (k:=2) big (6,3) (9,2) (6,1) (6,3) (8,1) [(5,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_685 big),⟨(cornerNode100_687 big),True.intro⟩⟩
theorem cornerNode100_2544 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (9,2) (8,0) := by
  exact checkMove (k:=2) big (6,3) (9,2) (8,0) (6,3) (10,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2515 big),True.intro⟩
theorem cornerNode100_2545 {n : ℕ} (big : 17<n) : Win n 4 (7,4) (9,2) (7,1) := by
  exact checkMove (k:=3) big (7,4) (9,2) (7,1) (6,3) (9,2) [(6,0),(6,1),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2542 big),⟨(cornerNode100_2543 big),⟨(cornerNode100_2544 big),True.intro⟩⟩⟩
theorem cornerNode100_2546 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (2,2) (8,0) := by
  exact checkMove (k:=4) big (7,4) (2,2) (8,0) (7,4) (9,2) [(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_2545 big),True.intro⟩
theorem cornerNode100_2547 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (6,2) (8,1) := by
  exact checkMove (k:=2) big (8,3) (6,2) (8,1) (8,3) (6,1) [(8,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2526 big),⟨(cornerNode100_1471 big),True.intro⟩⟩
theorem cornerNode100_2548 {n : ℕ} (big : 17<n) : Win n 4 (8,3) (2,2) (7,0) := by
  exact checkMove (k:=3) big (8,3) (2,2) (7,0) (8,3) (6,2) [(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_2547 big),True.intro⟩
theorem cornerNode100_2549 {n : ℕ} (big : 17<n) : Win n 4 (8,3) (2,2) (7,1) := by
  exact checkMove (k:=3) big (8,3) (2,2) (7,1) (8,3) (5,2) [(6,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_2521 big),⟨(cornerNode100_2524 big),⟨(cornerNode100_2527 big),True.intro⟩⟩⟩
theorem cornerNode100_2550 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (6,6) (8,0) := by
  exact checkMove (k:=0) big (8,2) (6,6) (8,0) (8,2) (0,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2551 {n : ℕ} (big : 17<n) : Win n 2 (8,2) (2,2) (7,0) := by
  exact checkMove (k:=1) big (8,2) (2,2) (7,0) (8,2) (6,6) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2550 big),True.intro⟩
theorem cornerNode100_2552 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (10,10) (8,0) := by
  exact checkMove (k:=0) big (8,2) (10,10) (8,0) (8,2) (0,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2553 {n : ℕ} (big : 17<n) : Win n 2 (8,2) (2,2) (9,0) := by
  exact checkMove (k:=1) big (8,2) (2,2) (9,0) (8,2) (10,10) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2552 big),True.intro⟩
theorem cornerNode100_2554 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (2,2) (8,0) := by
  exact checkMove (k:=2) big (8,3) (2,2) (8,0) (8,2) (2,2) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2551 big),⟨(cornerNode100_2553 big),True.intro⟩⟩
theorem cornerNode100_2555 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (10,1) (7,0) := by
  simpa [Prod.swap] using (p219 big)
theorem cornerNode100_2557 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (10,1) (8,0) := by
  simpa [Prod.swap] using (p1161 big)
theorem cornerNode100_2558 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (10,2) (8,1) := by
  exact checkMove (k:=2) big (8,3) (10,2) (8,1) (8,3) (10,1) [(7,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2555 big),⟨(cornerNode100_2557 big),True.intro⟩⟩
theorem cornerNode100_2559 {n : ℕ} (big : 17<n) : Win n 4 (8,3) (2,2) (9,0) := by
  exact checkMove (k:=3) big (8,3) (2,2) (9,0) (8,3) (10,2) [(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_2558 big),True.intro⟩
theorem cornerNode100_2560 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (10,10) (8,0) := by
  exact checkMove (k:=2) big (8,3) (10,10) (8,0) (8,3) (10,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2555 big),True.intro⟩
theorem cornerNode100_2561 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (10,10) (8,1) := by
  exact checkMove (k:=2) big (8,3) (10,10) (8,1) (8,3) (10,1) [(7,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2555 big),⟨(cornerNode100_2557 big),True.intro⟩⟩
theorem cornerNode100_2562 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (10,10) (9,0) := by
  exact checkMove (k:=1) big (8,3) (10,10) (9,0) (8,2) (10,10) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2552 big),True.intro⟩
theorem cornerNode100_2563 {n : ℕ} (big : 17<n) : Win n 4 (8,3) (2,2) (9,1) := by
  exact checkMove (k:=3) big (8,3) (2,2) (9,1) (8,3) (10,10) [(8,0),(8,1),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2560 big),⟨(cornerNode100_2561 big),⟨(liftBudget (cornerNode100_2562 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_2564 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (2,2) (8,1) := by
  exact checkMove (k:=4) big (7,4) (2,2) (8,1) (8,3) (2,2) [(7,0),(7,1),(8,0),(9,0),(9,1)]
    (by decide) (by decide) ⟨(cornerNode100_2548 big),⟨(cornerNode100_2549 big),⟨(liftBudget (cornerNode100_2554 big) (by decide : 3≤4)),⟨(cornerNode100_2559 big),⟨(cornerNode100_2563 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_2565 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (2,2) (7,1) := by
  exact checkMove (k:=5) big (6,5) (2,2) (7,1) (7,4) (2,2) [(6,0),(6,1),(7,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_2529 big),⟨(cornerNode100_2530 big),⟨(cornerNode100_2539 big),⟨(cornerNode100_2546 big),⟨(cornerNode100_2564 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_2566 {n : ℕ} (big : 17<n) : Win n 7 (6,6) (2,2) (6,1) := by
  exact checkMove (k:=6) big (6,6) (2,2) (6,1) (6,5) (2,2) [(5,0),(5,1),(6,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_1414 big),⟨(cornerNode100_2508 big),⟨(cornerNode100_1419 big),⟨(cornerNode100_2520 big),⟨(cornerNode100_2565 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_2567 {n : ℕ} (big : 17<n) : Win n 8 (7,7) (2,2) (5,1) := by
  exact checkMove (k:=7) big (7,7) (2,2) (5,1) (6,6) (2,2) [(4,1),(5,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_2496 big),⟨(cornerNode100_1256 big),⟨(cornerNode100_2507 big),⟨(cornerNode100_2566 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2568 {n : ℕ} (big : 17<n) : Win n 9 (7,7) (2,4) (4,1) := by
  exact checkMove (k:=8) big (7,7) (2,4) (4,1) (7,7) (2,2) [(3,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_2482 big),⟨(cornerNode100_2495 big),⟨(cornerNode100_2567 big),True.intro⟩⟩⟩
theorem cornerNode100_2569 {n : ℕ} (big : 17<n) : Win n 5 (6,5) (2,2) (3,0) := by
  exact checkMove (k:=4) big (6,5) (2,2) (3,0) (5,4) (2,2) [(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_713 big),True.intro⟩
theorem cornerNode100_2570 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (2,4) (4,1) := by
  exact checkMove (k:=6) big (6,5) (2,4) (4,1) (6,5) (2,2) [(3,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2569 big) (by decide : 5≤6)),⟨(cornerNode100_1414 big),⟨(cornerNode100_2508 big),True.intro⟩⟩⟩
theorem cornerNode100_2571 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (2,4) (4,3) := by
  exact checkMove (k:=6) big (6,5) (2,4) (4,3) (6,4) (2,4) [(3,2),(5,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1519 big) (by decide : 5≤6)),⟨(cornerNode100_1529 big),True.intro⟩⟩
theorem cornerNode100_2572 {n : ℕ} (big : 17<n) : Win n 4 (6,4) (3,3) (4,1) := by
  exact checkMove (k:=3) big (6,4) (3,3) (4,1) (5,3) (3,3) [(4,0),(5,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_394 big) (by decide : 2≤3)),⟨(cornerNode100_395 big),True.intro⟩⟩
theorem cornerNode100_2573 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (3,3) (6,1) := by
  exact checkMove (k:=4) big (6,4) (3,3) (6,1) (6,3) (3,3) [(5,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_424 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_1490 big) (by decide : 3≤4)),⟨(cornerNode100_1495 big),True.intro⟩⟩⟩
theorem cornerNode100_2574 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (3,3) (6,2) := by
  exact checkMove (k:=4) big (6,4) (3,3) (6,2) (6,4) (6,3) [(5,1),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_756 big),⟨(cornerNode100_762 big),True.intro⟩⟩
theorem cornerNode100_2575 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (3,3) (5,2) := by
  exact checkMove (k:=5) big (6,5) (3,3) (5,2) (6,4) (3,3) [(4,1),(6,1),(6,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2572 big) (by decide : 4≤5)),⟨(cornerNode100_2573 big),⟨(cornerNode100_2574 big),True.intro⟩⟩⟩
theorem cornerNode100_2576 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (2,4) (5,3) := by
  exact checkMove (k:=6) big (6,5) (2,4) (5,3) (6,5) (3,3) [(5,2),(6,2)]
    (by decide) (by decide) ⟨(cornerNode100_2575 big),⟨(cornerNode100_1497 big),True.intro⟩⟩
theorem cornerNode100_2577 {n : ℕ} (big : 17<n) : Win n 5 (6,5) (4,2) (5,0) := by
  exact checkMove (k:=4) big (6,5) (4,2) (5,0) (6,4) (4,2) [(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_1339 big),True.intro⟩
theorem cornerNode100_2578 {n : ℕ} (big : 17<n) : Win n 5 (6,5) (5,1) (8,0) := by
  exact checkMove (k:=4) big (6,5) (5,1) (8,0) (6,5) (10,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2518 big),True.intro⟩
theorem cornerNode100_2579 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (4,2) (7,0) := by
  exact checkMove (k:=5) big (6,5) (4,2) (7,0) (6,5) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2578 big),True.intro⟩
theorem cornerNode100_2580 {n : ℕ} (big : 17<n) : Win n 4 (7,4) (4,2) (6,1) := by
  exact checkMove (k:=3) big (7,4) (4,2) (6,1) (7,3) (4,2) [(5,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_1312 big),⟨(cornerNode100_1315 big),⟨(cornerNode100_1316 big),True.intro⟩⟩⟩
theorem cornerNode100_2581 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (4,2) (7,0) := by
  exact checkMove (k:=4) big (7,4) (4,2) (7,0) (7,4) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1478 big) (by decide : 3≤4)),True.intro⟩
theorem cornerNode100_2582 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (4,2) (8,0) := by
  exact checkMove (k:=4) big (7,4) (4,2) (8,0) (7,4) (9,2) [(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_2545 big),True.intro⟩
theorem cornerNode100_2583 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (4,2) (7,0) := by
  exact checkMove (k:=2) big (8,3) (4,2) (7,0) (7,2) (4,2) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1314 big),True.intro⟩
theorem cornerNode100_2584 {n : ℕ} (big : 17<n) : Win n 4 (8,3) (4,2) (7,1) := by
  exact checkMove (k:=3) big (8,3) (4,2) (7,1) (8,3) (5,1) [(7,0),(8,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1468 big) (by decide : 2≤3)),⟨(cornerNode100_1472 big),True.intro⟩⟩
theorem cornerNode100_2585 {n : ℕ} (big : 17<n) : Win n 2 (8,2) (4,2) (7,0) := by
  exact checkMove (k:=1) big (8,2) (4,2) (7,0) (8,2) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1482 big),True.intro⟩
theorem cornerNode100_2586 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (10,8) (8,0) := by
  exact checkMove (k:=0) big (8,2) (10,8) (8,0) (8,2) (2,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2587 {n : ℕ} (big : 17<n) : Win n 2 (8,2) (4,2) (9,0) := by
  exact checkMove (k:=1) big (8,2) (4,2) (9,0) (8,2) (10,8) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2586 big),True.intro⟩
theorem cornerNode100_2588 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (4,2) (8,0) := by
  exact checkMove (k:=2) big (8,3) (4,2) (8,0) (8,2) (4,2) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2585 big),⟨(cornerNode100_2587 big),True.intro⟩⟩
theorem cornerNode100_2589 {n : ℕ} (big : 17<n) : Win n 4 (8,3) (4,2) (9,0) := by
  exact checkMove (k:=3) big (8,3) (4,2) (9,0) (8,3) (10,2) [(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_2558 big),True.intro⟩
theorem cornerNode100_2590 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (10,8) (8,0) := by
  exact checkMove (k:=2) big (8,3) (10,8) (8,0) (8,3) (10,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2555 big),True.intro⟩
theorem cornerNode100_2591 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (10,8) (8,1) := by
  exact checkMove (k:=2) big (8,3) (10,8) (8,1) (8,3) (10,1) [(7,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2555 big),⟨(cornerNode100_2557 big),True.intro⟩⟩
theorem cornerNode100_2592 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (10,8) (9,0) := by
  exact checkMove (k:=1) big (8,3) (10,8) (9,0) (8,2) (10,8) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2586 big),True.intro⟩
theorem cornerNode100_2593 {n : ℕ} (big : 17<n) : Win n 4 (8,3) (4,2) (9,1) := by
  exact checkMove (k:=3) big (8,3) (4,2) (9,1) (8,3) (10,8) [(8,0),(8,1),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2590 big),⟨(cornerNode100_2591 big),⟨(liftBudget (cornerNode100_2592 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_2594 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (4,2) (8,1) := by
  exact checkMove (k:=4) big (7,4) (4,2) (8,1) (8,3) (4,2) [(7,0),(7,1),(8,0),(9,0),(9,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2583 big) (by decide : 3≤4)),⟨(cornerNode100_2584 big),⟨(liftBudget (cornerNode100_2588 big) (by decide : 3≤4)),⟨(cornerNode100_2589 big),⟨(cornerNode100_2593 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_2595 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (4,2) (7,1) := by
  exact checkMove (k:=5) big (6,5) (4,2) (7,1) (7,4) (4,2) [(6,1),(7,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2580 big) (by decide : 4≤5)),⟨(cornerNode100_2581 big),⟨(cornerNode100_2582 big),⟨(cornerNode100_2594 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2596 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (2,4) (6,1) := by
  exact checkMove (k:=6) big (6,5) (2,4) (6,1) (6,5) (4,2) [(5,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2577 big) (by decide : 5≤6)),⟨(cornerNode100_2579 big),⟨(cornerNode100_2595 big),True.intro⟩⟩⟩
theorem cornerNode100_2597 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (6,1) (3,0) := by
  exact checkMove (k:=3) big (5,4) (6,1) (3,0) (5,4) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_409 big),True.intro⟩
theorem cornerNode100_2598 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (6,4) (4,0) := by
  exact checkMove (k:=4) big (5,4) (6,4) (4,0) (5,4) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_2597 big),True.intro⟩
theorem cornerNode100_2600 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (6,4) (3,0) := by
  simpa [Prod.swap] using (p121 big)
theorem cornerNode100_2603 {n : ℕ} (big : 17<n) : Win n 4 (4,3) (6,4) (5,1) := by
  simpa [Prod.swap] using (p119 big)
theorem cornerNode100_2604 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (6,4) (4,1) := by
  exact checkMove (k:=4) big (5,4) (6,4) (4,1) (4,3) (6,4) [(3,0),(4,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2600 big) (by decide : 2≤4)),⟨(liftBudget (cornerNode100_1860 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_1862 big) (by decide : 2≤4)),⟨(cornerNode100_2603 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2605 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (6,4) (5,0) := by
  exact checkMove (k:=3) big (5,4) (6,4) (5,0) (5,4) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_437 big),True.intro⟩
theorem cornerNode100_2606 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (6,4) (5,2) := by
  exact checkMove (k:=4) big (5,4) (6,4) (5,2) (5,4) (5,3) [(4,1),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_463 big),⟨(cornerNode100_469 big),True.intro⟩⟩
theorem cornerNode100_2607 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (6,4) (5,1) := by
  exact checkMove (k:=5) big (6,5) (6,4) (5,1) (5,4) (6,4) [(4,0),(4,1),(5,0),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_2598 big),⟨(cornerNode100_2604 big),⟨(liftBudget (cornerNode100_2605 big) (by decide : 4≤5)),⟨(cornerNode100_2606 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2608 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (6,4) (5,1) := by
  exact checkMove (k:=3) big (5,4) (6,4) (5,1) (4,3) (6,4) [(4,0),(4,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1860 big),⟨(cornerNode100_1861 big),⟨(liftBudget (cornerNode100_1862 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_2609 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (6,4) (5,2) := by
  exact checkMove (k:=5) big (6,5) (6,4) (5,2) (5,4) (6,4) [(4,1),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_2604 big),⟨(liftBudget (cornerNode100_2608 big) (by decide : 4≤5)),True.intro⟩⟩
theorem cornerNode100_2610 {n : ℕ} (big : 17<n) : Win n 4 (7,4) (9,1) (6,0) := by
  simpa [Prod.swap] using (liftBudget (swapWin (p1645 big)) (by decide : 3≤4))
theorem cornerNode100_2611 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (6,4) (7,0) := by
  exact checkMove (k:=4) big (7,4) (6,4) (7,0) (7,4) (9,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_2610 big),True.intro⟩
theorem cornerNode100_2612 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (6,4) (7,2) := by
  exact checkMove (k:=4) big (7,4) (6,4) (7,2) (7,4) (7,3) [(6,1),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_1439 big),⟨(cornerNode100_1445 big),True.intro⟩⟩
theorem cornerNode100_2613 {n : ℕ} (big : 17<n) : Win n 1 (7,2) (11,1) (6,0) := by
  exact checkMove (k:=0) big (7,2) (11,1) (6,0) (7,2) (6,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2614 {n : ℕ} (big : 17<n) : Win n 1 (7,2) (11,1) (8,0) := by
  simpa [Prod.swap] using (p71 big)
theorem cornerNode100_2615 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (11,1) (7,0) := by
  exact checkMove (k:=1) big (6,3) (11,1) (7,0) (7,2) (11,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2613 big),⟨(cornerNode100_2614 big),True.intro⟩⟩
theorem cornerNode100_2616 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (11,1) (9,0) := by
  exact checkMove (k:=1) big (6,3) (11,1) (9,0) (7,2) (11,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2614 big),True.intro⟩
theorem cornerNode100_2617 {n : ℕ} (big : 17<n) : Win n 3 (7,4) (11,1) (8,0) := by
  exact checkMove (k:=2) big (7,4) (11,1) (8,0) (6,3) (11,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2615 big),⟨(cornerNode100_2616 big),True.intro⟩⟩
theorem cornerNode100_2618 {n : ℕ} (big : 17<n) : Win n 4 (7,4) (6,1) (9,0) := by
  exact checkMove (k:=3) big (7,4) (6,1) (9,0) (7,4) (11,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2617 big),True.intro⟩
theorem cornerNode100_2619 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (6,4) (8,0) := by
  exact checkMove (k:=4) big (7,4) (6,4) (8,0) (7,4) (6,1) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2618 big),True.intro⟩
theorem cornerNode100_2620 {n : ℕ} (big : 17<n) : Win n 1 (7,2) (6,4) (8,0) := by
  exact checkMove (k:=0) big (7,2) (6,4) (8,0) (7,2) (10,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2621 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (6,4) (7,0) := by
  exact checkMove (k:=1) big (8,3) (6,4) (7,0) (7,2) (6,4) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2620 big),True.intro⟩
theorem cornerNode100_2622 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (6,3) (7,0) := by
  exact checkMove (k:=1) big (8,3) (6,3) (7,0) (8,2) (6,3) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_757 big),True.intro⟩
theorem cornerNode100_2623 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (6,3) (8,0) := by
  exact checkMove (k:=2) big (8,3) (6,3) (8,0) (8,2) (6,3) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_760 big),True.intro⟩
theorem cornerNode100_2624 {n : ℕ} (big : 17<n) : Win n 4 (8,3) (6,4) (7,1) := by
  exact checkMove (k:=3) big (8,3) (6,4) (7,1) (8,3) (6,3) [(7,0),(8,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2622 big) (by decide : 2≤3)),⟨(cornerNode100_2623 big),True.intro⟩⟩
theorem cornerNode100_2625 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (6,4) (8,0) := by
  exact checkMove (k:=2) big (8,3) (6,4) (8,0) (8,3) (6,1) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_1471 big),True.intro⟩
theorem cornerNode100_2626 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (6,4) (8,0) := by
  exact checkMove (k:=0) big (9,2) (6,4) (8,0) (9,2) (6,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2627 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (6,4) (9,0) := by
  exact checkMove (k:=1) big (8,3) (6,4) (9,0) (9,2) (6,4) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2626 big),True.intro⟩
theorem cornerNode100_2628 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (6,4) (8,1) := by
  exact checkMove (k:=4) big (7,4) (6,4) (8,1) (8,3) (6,4) [(7,0),(7,1),(8,0),(9,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2621 big) (by decide : 2≤4)),⟨(cornerNode100_2624 big),⟨(liftBudget (cornerNode100_2625 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_2627 big) (by decide : 2≤4)),True.intro⟩⟩⟩⟩
theorem cornerNode100_2629 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (6,4) (7,1) := by
  exact checkMove (k:=5) big (6,5) (6,4) (7,1) (7,4) (6,4) [(7,0),(7,2),(8,0),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_2611 big),⟨(cornerNode100_2612 big),⟨(cornerNode100_2619 big),⟨(cornerNode100_2628 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2630 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (6,4) (8,1) := by
  exact checkMove (k:=2) big (8,3) (6,4) (8,1) (8,3) (6,1) [(8,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2526 big),⟨(cornerNode100_1471 big),True.intro⟩⟩
theorem cornerNode100_2631 {n : ℕ} (big : 17<n) : Win n 4 (7,4) (6,4) (7,1) := by
  exact checkMove (k:=3) big (7,4) (6,4) (7,1) (8,3) (6,4) [(7,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2621 big) (by decide : 2≤3)),⟨(cornerNode100_2625 big),⟨(cornerNode100_2630 big),True.intro⟩⟩⟩
theorem cornerNode100_2632 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (6,4) (7,2) := by
  exact checkMove (k:=5) big (6,5) (6,4) (7,2) (7,4) (6,4) [(7,1),(8,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2631 big) (by decide : 4≤5)),⟨(cornerNode100_2628 big),True.intro⟩⟩
theorem cornerNode100_2633 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (2,4) (6,2) := by
  exact checkMove (k:=6) big (6,5) (2,4) (6,2) (6,5) (6,4) [(5,1),(5,2),(7,1),(7,2)]
    (by decide) (by decide) ⟨(cornerNode100_2607 big),⟨(cornerNode100_2609 big),⟨(cornerNode100_2629 big),⟨(cornerNode100_2632 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2634 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (2,4) (6,3) := by
  exact checkMove (k:=6) big (6,5) (2,4) (6,3) (6,5) (6,4) [(5,2),(7,2)]
    (by decide) (by decide) ⟨(cornerNode100_2609 big),⟨(cornerNode100_2632 big),True.intro⟩⟩
theorem cornerNode100_2635 {n : ℕ} (big : 17<n) : Win n 8 (6,6) (2,4) (5,2) := by
  exact checkMove (k:=7) big (6,6) (2,4) (5,2) (6,5) (2,4) [(4,1),(4,3),(5,3),(6,1),(6,2),(6,3)]
    (by decide) (by decide) ⟨(cornerNode100_2570 big),⟨(cornerNode100_2571 big),⟨(cornerNode100_2576 big),⟨(cornerNode100_2596 big),⟨(cornerNode100_2633 big),⟨(cornerNode100_2634 big),True.intro⟩⟩⟩⟩⟩⟩
theorem cornerNode100_2636 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (2,4) (5,2) := by
  exact checkMove (k:=6) big (6,5) (2,4) (5,2) (6,5) (3,3) [(4,1),(6,1),(6,2)]
    (by decide) (by decide) ⟨(cornerNode100_1453 big),⟨(cornerNode100_1489 big),⟨(cornerNode100_1497 big),True.intro⟩⟩⟩
theorem cornerNode100_2637 {n : ℕ} (big : 17<n) : Win n 8 (6,6) (2,4) (5,3) := by
  exact checkMove (k:=7) big (6,6) (2,4) (5,3) (6,5) (2,4) [(4,3),(5,2),(6,2),(6,3)]
    (by decide) (by decide) ⟨(cornerNode100_2571 big),⟨(cornerNode100_2636 big),⟨(cornerNode100_2633 big),⟨(cornerNode100_2634 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2638 {n : ℕ} (big : 17<n) : Win n 9 (7,7) (2,4) (4,3) := by
  exact checkMove (k:=8) big (7,7) (2,4) (4,3) (6,6) (2,4) [(3,2),(5,2),(5,3)]
    (by decide) (by decide) ⟨(cornerNode100_2474 big),⟨(cornerNode100_2635 big),⟨(cornerNode100_2637 big),True.intro⟩⟩⟩
theorem cornerNode100_2639 {n : ℕ} (big : 17<n) : Win n 10 (7,7) (2,6) (3,2) := by
  exact checkMove (k:=9) big (7,7) (2,6) (3,2) (7,7) (2,4) [(3,1),(4,1),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_2477 big),⟨(cornerNode100_2568 big),⟨(cornerNode100_2638 big),True.intro⟩⟩⟩
theorem cornerNode100_2640 {n : ℕ} (big : 17<n) : Win n 6 (6,6) (2,3) (3,0) := by
  exact checkMove (k:=5) big (6,6) (2,3) (3,0) (6,6) (0,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2444 big),⟨(cornerNode100_2446 big),True.intro⟩⟩
theorem cornerNode100_2641 {n : ℕ} (big : 17<n) : Win n 6 (6,6) (2,3) (4,0) := by
  exact checkMove (k:=5) big (6,6) (2,3) (4,0) (6,6) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1234 big),True.intro⟩
theorem cornerNode100_2642 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (2,3) (3,0) := by
  exact checkMove (k:=4) big (4,4) (2,3) (3,0) (4,4) (2,2) [(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_2459 big),True.intro⟩
theorem cornerNode100_2643 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (2,3) (4,2) := by
  exact checkMove (k:=4) big (4,4) (2,3) (4,2) (4,4) (4,3) [(3,1),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_500 big),⟨(cornerNode100_506 big),True.intro⟩⟩
theorem cornerNode100_2644 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (2,3) (3,1) := by
  exact checkMove (k:=5) big (5,5) (2,3) (3,1) (4,4) (2,3) [(3,0),(4,0),(4,2)]
    (by decide) (by decide) ⟨(cornerNode100_2642 big),⟨(liftBudget (cornerNode100_1849 big) (by decide : 4≤5)),⟨(cornerNode100_2643 big),True.intro⟩⟩⟩
theorem cornerNode100_2645 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (2,3) (5,1) := by
  exact checkMove (k:=5) big (5,5) (2,3) (5,1) (6,4) (2,3) [(4,0),(4,2),(5,2),(6,0),(6,1),(6,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_725 big) (by decide : 4≤5)),⟨(cornerNode100_726 big),⟨(cornerNode100_736 big),⟨(cornerNode100_741 big),⟨(cornerNode100_750 big),⟨(cornerNode100_763 big),True.intro⟩⟩⟩⟩⟩⟩
theorem cornerNode100_2646 {n : ℕ} (big : 17<n) : Win n 7 (6,6) (2,3) (4,2) := by
  exact checkMove (k:=6) big (6,6) (2,3) (4,2) (5,5) (2,3) [(3,1),(5,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_2644 big),⟨(cornerNode100_2645 big),⟨(cornerNode100_2472 big),True.intro⟩⟩⟩
theorem cornerNode100_2647 {n : ℕ} (big : 17<n) : Win n 8 (6,6) (2,4) (3,1) := by
  exact checkMove (k:=7) big (6,6) (2,4) (3,1) (6,6) (2,3) [(3,0),(4,0),(4,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2640 big) (by decide : 6≤7)),⟨(liftBudget (cornerNode100_2641 big) (by decide : 6≤7)),⟨(cornerNode100_2646 big),True.intro⟩⟩⟩
theorem cornerNode100_2648 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (2,4) (3,1) := by
  exact checkMove (k:=3) big (4,4) (2,4) (3,1) (4,3) (2,4) [(3,0),(4,0),(4,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_799 big) (by decide : 2≤3)),⟨(cornerNode100_800 big),⟨(cornerNode100_801 big),True.intro⟩⟩⟩
theorem cornerNode100_2649 {n : ℕ} (big : 17<n) : Win n 6 (4,4) (2,4) (4,1) := by
  exact checkMove (k:=5) big (4,4) (2,4) (4,1) (4,4) (2,2) [(3,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1258 big) (by decide : 4≤5)),⟨(cornerNode100_1265 big),⟨(cornerNode100_1272 big),True.intro⟩⟩⟩
theorem cornerNode100_2650 {n : ℕ} (big : 17<n) : Win n 7 (5,5) (2,4) (3,2) := by
  exact checkMove (k:=6) big (5,5) (2,4) (3,2) (4,4) (2,4) [(3,1),(4,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2648 big) (by decide : 4≤6)),⟨(cornerNode100_2649 big),True.intro⟩⟩
theorem cornerNode100_2651 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (5,4) (3,0) := by
  exact checkMove (k:=4) big (4,4) (5,4) (3,0) (4,4) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_2425 big),True.intro⟩
theorem cornerNode100_2652 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (5,4) (3,0) := by
  exact checkMove (k:=0) big (2,2) (5,4) (3,0) (2,2) (5,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2653 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (5,4) (2,0) := by
  exact checkMove (k:=1) big (3,3) (5,4) (2,0) (2,2) (5,4) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_2652 big),True.intro⟩
theorem cornerNode100_2654 {n : ℕ} (big : 17<n) : Win n 4 (3,3) (5,4) (4,1) := by
  exact checkMove (k:=3) big (3,3) (5,4) (4,1) (3,3) (5,3) [(3,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1943 big),⟨(liftBudget (cornerNode100_1944 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_2655 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (5,4) (3,1) := by
  exact checkMove (k:=4) big (4,4) (5,4) (3,1) (3,3) (5,4) [(2,0),(3,0),(4,0),(4,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2653 big) (by decide : 2≤4)),⟨(liftBudget (cornerNode100_577 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_579 big) (by decide : 2≤4)),⟨(cornerNode100_2654 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2656 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (5,4) (4,0) := by
  exact checkMove (k:=3) big (4,4) (5,4) (4,0) (4,4) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_544 big),True.intro⟩
theorem cornerNode100_2657 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (5,4) (4,2) := by
  exact checkMove (k:=4) big (4,4) (5,4) (4,2) (4,4) (4,3) [(3,1),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_500 big),⟨(cornerNode100_506 big),True.intro⟩⟩
theorem cornerNode100_2658 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (5,4) (4,1) := by
  exact checkMove (k:=5) big (5,5) (5,4) (4,1) (4,4) (5,4) [(3,0),(3,1),(4,0),(4,2)]
    (by decide) (by decide) ⟨(cornerNode100_2651 big),⟨(cornerNode100_2655 big),⟨(liftBudget (cornerNode100_2656 big) (by decide : 4≤5)),⟨(cornerNode100_2657 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2659 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (5,4) (4,1) := by
  exact checkMove (k:=3) big (4,4) (5,4) (4,1) (3,3) (5,4) [(3,0),(3,1),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_577 big),⟨(cornerNode100_578 big),⟨(liftBudget (cornerNode100_579 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_2660 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (5,4) (4,2) := by
  exact checkMove (k:=5) big (5,5) (5,4) (4,2) (4,4) (5,4) [(3,1),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_2655 big),⟨(liftBudget (cornerNode100_2659 big) (by decide : 4≤5)),True.intro⟩⟩
theorem cornerNode100_2661 {n : ℕ} (big : 17<n) : Win n 4 (6,4) (8,1) (5,0) := by
  simpa [Prod.swap] using (liftBudget (swapWin (p1359 big)) (by decide : 3≤4))
theorem cornerNode100_2662 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (5,4) (6,0) := by
  exact checkMove (k:=4) big (6,4) (5,4) (6,0) (6,4) (8,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2661 big),True.intro⟩
theorem cornerNode100_2663 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (5,4) (6,2) := by
  exact checkMove (k:=4) big (6,4) (5,4) (6,2) (6,4) (6,3) [(5,1),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_756 big),⟨(cornerNode100_762 big),True.intro⟩⟩
theorem cornerNode100_2664 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (10,1) (6,0) := by
  simpa [Prod.swap] using (p106 big)
theorem cornerNode100_2666 {n : ℕ} (big : 17<n) : Win n 3 (6,4) (10,1) (7,0) := by
  simpa [Prod.swap] using (p1125 big)
theorem cornerNode100_2667 {n : ℕ} (big : 17<n) : Win n 4 (6,4) (5,1) (8,0) := by
  exact checkMove (k:=3) big (6,4) (5,1) (8,0) (6,4) (10,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2666 big),True.intro⟩
theorem cornerNode100_2668 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (5,4) (7,0) := by
  exact checkMove (k:=4) big (6,4) (5,4) (7,0) (6,4) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2667 big),True.intro⟩
theorem cornerNode100_2669 {n : ℕ} (big : 17<n) : Win n 1 (6,2) (5,4) (7,0) := by
  exact checkMove (k:=0) big (6,2) (5,4) (7,0) (6,2) (9,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2670 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (5,4) (6,0) := by
  exact checkMove (k:=1) big (7,3) (5,4) (6,0) (6,2) (5,4) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2669 big),True.intro⟩
theorem cornerNode100_2671 {n : ℕ} (big : 17<n) : Win n 4 (7,3) (5,4) (6,1) := by
  exact checkMove (k:=3) big (7,3) (5,4) (6,1) (7,3) (5,3) [(6,0),(7,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1458 big) (by decide : 2≤3)),⟨(cornerNode100_1459 big),True.intro⟩⟩
theorem cornerNode100_2672 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (5,4) (7,0) := by
  exact checkMove (k:=2) big (7,3) (5,4) (7,0) (7,3) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1308 big),True.intro⟩
theorem cornerNode100_2673 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (5,4) (7,0) := by
  exact checkMove (k:=0) big (8,2) (5,4) (7,0) (8,2) (5,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2674 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (5,4) (8,0) := by
  exact checkMove (k:=1) big (7,3) (5,4) (8,0) (8,2) (5,4) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2673 big),True.intro⟩
theorem cornerNode100_2675 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (5,4) (7,1) := by
  exact checkMove (k:=4) big (6,4) (5,4) (7,1) (7,3) (5,4) [(6,0),(6,1),(7,0),(8,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2670 big) (by decide : 2≤4)),⟨(cornerNode100_2671 big),⟨(liftBudget (cornerNode100_2672 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_2674 big) (by decide : 2≤4)),True.intro⟩⟩⟩⟩
theorem cornerNode100_2676 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (5,4) (6,1) := by
  exact checkMove (k:=5) big (5,5) (5,4) (6,1) (6,4) (5,4) [(6,0),(6,2),(7,0),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_2662 big),⟨(cornerNode100_2663 big),⟨(cornerNode100_2668 big),⟨(cornerNode100_2675 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2677 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (5,4) (7,1) := by
  exact checkMove (k:=2) big (7,3) (5,4) (7,1) (7,3) (5,1) [(7,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1305 big),⟨(cornerNode100_1308 big),True.intro⟩⟩
theorem cornerNode100_2678 {n : ℕ} (big : 17<n) : Win n 4 (6,4) (5,4) (6,1) := by
  exact checkMove (k:=3) big (6,4) (5,4) (6,1) (7,3) (5,4) [(6,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2670 big) (by decide : 2≤3)),⟨(cornerNode100_2672 big),⟨(cornerNode100_2677 big),True.intro⟩⟩⟩
theorem cornerNode100_2679 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (5,4) (6,2) := by
  exact checkMove (k:=5) big (5,5) (5,4) (6,2) (6,4) (5,4) [(6,1),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2678 big) (by decide : 4≤5)),⟨(cornerNode100_2675 big),True.intro⟩⟩
theorem cornerNode100_2680 {n : ℕ} (big : 17<n) : Win n 7 (5,5) (2,4) (5,2) := by
  exact checkMove (k:=6) big (5,5) (2,4) (5,2) (5,5) (5,4) [(4,1),(4,2),(6,1),(6,2)]
    (by decide) (by decide) ⟨(cornerNode100_2658 big),⟨(cornerNode100_2660 big),⟨(cornerNode100_2676 big),⟨(cornerNode100_2679 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2681 {n : ℕ} (big : 17<n) : Win n 7 (5,5) (2,4) (5,3) := by
  exact checkMove (k:=6) big (5,5) (2,4) (5,3) (5,5) (5,4) [(4,2),(6,2)]
    (by decide) (by decide) ⟨(cornerNode100_2660 big),⟨(cornerNode100_2679 big),True.intro⟩⟩
theorem cornerNode100_2682 {n : ℕ} (big : 17<n) : Win n 8 (6,6) (2,4) (4,3) := by
  exact checkMove (k:=7) big (6,6) (2,4) (4,3) (5,5) (2,4) [(3,2),(5,2),(5,3)]
    (by decide) (by decide) ⟨(cornerNode100_2650 big),⟨(cornerNode100_2680 big),⟨(cornerNode100_2681 big),True.intro⟩⟩⟩
theorem cornerNode100_2683 {n : ℕ} (big : 17<n) : Win n 9 (6,6) (2,6) (3,2) := by
  exact checkMove (k:=8) big (6,6) (2,6) (3,2) (6,6) (2,4) [(3,1),(4,1),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_2647 big),⟨(cornerNode100_2476 big),⟨(cornerNode100_2682 big),True.intro⟩⟩⟩
theorem cornerNode100_2684 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (3,2) (1,3) := by
  exact checkMove (k:=3) big (4,5) (3,2) (1,3) (3,4) (3,2) [(0,3),(0,4)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_367 big) (by decide : 2≤3)),⟨(cornerNode100_368 big),True.intro⟩⟩
theorem cornerNode100_2685 {n : ℕ} (big : 17<n) : Win n 3 (3,5) (3,2) (0,6) := by
  exact checkMove (k:=2) big (3,5) (3,2) (0,6) (2,6) (3,2) [(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_2076 big),True.intro⟩
theorem cornerNode100_2686 {n : ℕ} (big : 17<n) : Win n 3 (3,5) (8,7) (0,5) := by
  exact checkMove (k:=2) big (3,5) (8,7) (0,5) (3,5) (1,7) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_1080 big),True.intro⟩
theorem cornerNode100_2687 {n : ℕ} (big : 17<n) : Win n 2 (3,5) (8,7) (0,6) := by
  exact checkMove (k:=1) big (3,5) (8,7) (0,6) (2,5) (8,7) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_961 big),True.intro⟩
theorem cornerNode100_2688 {n : ℕ} (big : 17<n) : Win n 3 (3,5) (8,7) (1,5) := by
  exact checkMove (k:=2) big (3,5) (8,7) (1,5) (3,5) (1,7) [(0,4),(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_1080 big),⟨(cornerNode100_1085 big),True.intro⟩⟩
theorem cornerNode100_2689 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (3,2) (1,6) := by
  exact checkMove (k:=3) big (3,5) (3,2) (1,6) (3,5) (8,7) [(0,5),(0,6),(1,5)]
    (by decide) (by decide) ⟨(cornerNode100_2686 big),⟨(liftBudget (cornerNode100_2687 big) (by decide : 2≤3)),⟨(cornerNode100_2688 big),True.intro⟩⟩⟩
theorem cornerNode100_2690 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (3,2) (1,5) := by
  exact checkMove (k:=4) big (4,5) (3,2) (1,5) (3,5) (3,2) [(0,4),(0,6),(1,6)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_299 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_2685 big) (by decide : 3≤4)),⟨(cornerNode100_2689 big),True.intro⟩⟩⟩
theorem cornerNode100_2691 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (3,2) (2,5) := by
  exact checkMove (k:=4) big (4,5) (3,2) (2,5) (4,5) (3,5) [(1,4),(1,6)]
    (by decide) (by decide) ⟨(cornerNode100_1095 big),⟨(cornerNode100_1101 big),True.intro⟩⟩
theorem cornerNode100_2692 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (3,2) (2,4) := by
  exact checkMove (k:=5) big (5,5) (3,2) (2,4) (4,5) (3,2) [(1,3),(1,5),(2,5)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2684 big) (by decide : 4≤5)),⟨(cornerNode100_2690 big),⟨(cornerNode100_2691 big),True.intro⟩⟩⟩
theorem cornerNode100_2693 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (3,2) (1,5) := by
  exact checkMove (k:=4) big (4,6) (3,2) (1,5) (3,5) (3,2) [(0,4),(0,6),(1,6)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_299 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_2685 big) (by decide : 3≤4)),⟨(cornerNode100_2689 big),True.intro⟩⟩⟩
theorem cornerNode100_2694 {n : ℕ} (big : 17<n) : Win n 2 (2,7) (3,2) (0,6) := by
  exact checkMove (k:=1) big (2,7) (3,2) (0,6) (2,7) (1,4) [(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_1643 big),True.intro⟩
theorem cornerNode100_2695 {n : ℕ} (big : 17<n) : Win n 2 (2,7) (3,2) (0,8) := by
  exact checkMove (k:=1) big (2,7) (3,2) (0,8) (2,7) (3,9) [(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_1138 big),True.intro⟩
theorem cornerNode100_2696 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (3,2) (0,7) := by
  exact checkMove (k:=2) big (3,6) (3,2) (0,7) (2,7) (3,2) [(0,6),(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_2694 big),⟨(cornerNode100_2695 big),True.intro⟩⟩
theorem cornerNode100_2697 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (9,8) (0,6) := by
  exact checkMove (k:=2) big (3,6) (9,8) (0,6) (3,6) (1,8) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_1189 big),True.intro⟩
theorem cornerNode100_2698 {n : ℕ} (big : 17<n) : Win n 1 (2,6) (9,8) (0,6) := by
  exact checkMove (k:=0) big (2,6) (9,8) (0,6) (2,6) (0,8) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2699 {n : ℕ} (big : 17<n) : Win n 2 (3,6) (9,8) (0,7) := by
  exact checkMove (k:=1) big (3,6) (9,8) (0,7) (2,6) (9,8) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_2698 big),True.intro⟩
theorem cornerNode100_2700 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (9,8) (1,6) := by
  exact checkMove (k:=2) big (3,6) (9,8) (1,6) (3,6) (1,8) [(0,5),(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1189 big),⟨(cornerNode100_1194 big),True.intro⟩⟩
theorem cornerNode100_2701 {n : ℕ} (big : 17<n) : Win n 4 (3,6) (3,2) (1,7) := by
  exact checkMove (k:=3) big (3,6) (3,2) (1,7) (3,6) (9,8) [(0,6),(0,7),(1,6)]
    (by decide) (by decide) ⟨(cornerNode100_2697 big),⟨(liftBudget (cornerNode100_2699 big) (by decide : 2≤3)),⟨(cornerNode100_2700 big),True.intro⟩⟩⟩
theorem cornerNode100_2702 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (3,2) (1,6) := by
  exact checkMove (k:=4) big (4,6) (3,2) (1,6) (3,6) (3,2) [(0,6),(0,7),(1,5),(1,7)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2077 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_2696 big) (by decide : 3≤4)),⟨(cornerNode100_2015 big),⟨(cornerNode100_2701 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2703 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (3,2) (2,4) := by
  exact checkMove (k:=4) big (4,6) (3,2) (2,4) (3,6) (3,2) [(1,3),(1,5)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2009 big) (by decide : 3≤4)),⟨(cornerNode100_2015 big),True.intro⟩⟩
theorem cornerNode100_2704 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (3,2) (2,6) := by
  exact checkMove (k:=4) big (4,6) (3,2) (2,6) (4,6) (3,6) [(1,5),(1,7)]
    (by decide) (by decide) ⟨(cornerNode100_1207 big),⟨(cornerNode100_1213 big),True.intro⟩⟩
theorem cornerNode100_2705 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (3,2) (2,5) := by
  exact checkMove (k:=5) big (5,5) (3,2) (2,5) (4,6) (3,2) [(1,5),(1,6),(2,4),(2,6)]
    (by decide) (by decide) ⟨(cornerNode100_2693 big),⟨(cornerNode100_2702 big),⟨(cornerNode100_2703 big),⟨(cornerNode100_2704 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2706 {n : ℕ} (big : 17<n) : Win n 7 (5,5) (2,1) (3,4) := by
  exact checkMove (k:=6) big (5,5) (2,1) (3,4) (5,5) (3,2) [(2,4),(2,5)]
    (by decide) (by decide) ⟨(cornerNode100_2692 big),⟨(cornerNode100_2705 big),True.intro⟩⟩
theorem cornerNode100_2707 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (6,1) (2,0) := by
  simpa [Prod.swap] using (p166 big)
theorem cornerNode100_2708 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (4,3) (3,1) := by
  exact checkMove (k:=2) big (3,3) (4,3) (3,1) (3,3) (6,1) [(2,0),(3,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2707 big),⟨(cornerNode100_2430 big),⟨(cornerNode100_2431 big),True.intro⟩⟩⟩
theorem cornerNode100_2709 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (4,3) (3,0) := by
  exact checkMove (k:=3) big (4,4) (4,3) (3,0) (3,3) (4,3) [(2,0),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_497 big),⟨(cornerNode100_2708 big),True.intro⟩⟩
theorem cornerNode100_2710 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (4,3) (5,1) := by
  exact checkMove (k:=2) big (5,3) (4,3) (5,1) (5,3) (2,1) [(4,0),(5,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_540 big),⟨(cornerNode100_557 big),⟨(cornerNode100_543 big),True.intro⟩⟩⟩
theorem cornerNode100_2711 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (4,3) (5,0) := by
  exact checkMove (k:=3) big (4,4) (4,3) (5,0) (5,3) (4,3) [(5,1),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_2710 big),⟨(cornerNode100_505 big),True.intro⟩⟩
theorem cornerNode100_2712 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (6,5) (4,1) := by
  exact checkMove (k:=4) big (4,4) (6,5) (4,1) (4,4) (4,3) [(3,0),(3,1),(5,0),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_2709 big),⟨(cornerNode100_500 big),⟨(cornerNode100_2711 big),⟨(cornerNode100_506 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2713 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (6,5) (4,2) := by
  exact checkMove (k:=4) big (4,4) (6,5) (4,2) (4,4) (4,3) [(3,1),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_500 big),⟨(cornerNode100_506 big),True.intro⟩⟩
theorem cornerNode100_2714 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (6,5) (4,0) := by
  exact checkMove (k:=2) big (4,3) (6,5) (4,0) (4,3) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_478 big),True.intro⟩
theorem cornerNode100_2715 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (6,5) (4,1) := by
  exact checkMove (k:=2) big (4,3) (6,5) (4,1) (4,3) (6,1) [(3,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_478 big),⟨(cornerNode100_481 big),True.intro⟩⟩
theorem cornerNode100_2716 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (6,5) (5,0) := by
  exact checkMove (k:=1) big (4,3) (6,5) (5,0) (4,2) (6,5) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_200 big),True.intro⟩
theorem cornerNode100_2717 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (6,5) (5,1) := by
  exact checkMove (k:=3) big (4,4) (6,5) (5,1) (4,3) (6,5) [(4,0),(4,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2714 big),⟨(cornerNode100_2715 big),⟨(liftBudget (cornerNode100_2716 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_2718 {n : ℕ} (big : 17<n) : Win n 6 (4,4) (2,1) (5,2) := by
  exact checkMove (k:=5) big (4,4) (2,1) (5,2) (4,4) (6,5) [(4,1),(4,2),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_2712 big),⟨(cornerNode100_2713 big),⟨(liftBudget (cornerNode100_2717 big) (by decide : 4≤5)),True.intro⟩⟩⟩
theorem cornerNode100_2719 {n : ℕ} (big : 17<n) : Win n 7 (5,5) (2,1) (4,2) := by
  exact checkMove (k:=6) big (5,5) (2,1) (4,2) (4,4) (2,1) [(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_2718 big),True.intro⟩
theorem cornerNode100_2720 {n : ℕ} (big : 17<n) : Win n 8 (5,5) (2,6) (3,3) := by
  exact checkMove (k:=7) big (5,5) (2,6) (3,3) (5,5) (2,1) [(3,4),(4,2)]
    (by decide) (by decide) ⟨(cornerNode100_2706 big),⟨(cornerNode100_2719 big),True.intro⟩⟩
theorem cornerNode100_2721 {n : ℕ} (big : 17<n) : Win n 7 (5,5) (2,6) (4,3) := by
  exact checkMove (k:=6) big (5,5) (2,6) (4,3) (5,5) (2,3) [(4,2),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_2457 big),⟨(cornerNode100_2472 big),True.intro⟩⟩
theorem cornerNode100_2722 {n : ℕ} (big : 17<n) : Win n 9 (6,6) (2,6) (3,4) := by
  exact checkMove (k:=8) big (6,6) (2,6) (3,4) (5,5) (2,6) [(3,3),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_2720 big),⟨(liftBudget (cornerNode100_2721 big) (by decide : 7≤8)),True.intro⟩⟩
theorem cornerNode100_2723 {n : ℕ} (big : 17<n) : Win n 7 (6,6) (2,3) (3,1) := by
  exact checkMove (k:=6) big (6,6) (2,3) (3,1) (5,5) (2,3) [(3,0),(4,0),(4,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2455 big) (by decide : 5≤6)),⟨(liftBudget (cornerNode100_2456 big) (by decide : 5≤6)),⟨(cornerNode100_2457 big),True.intro⟩⟩⟩
theorem cornerNode100_2724 {n : ℕ} (big : 17<n) : Win n 6 (6,6) (3,2) (4,0) := by
  exact checkMove (k:=5) big (6,6) (3,2) (4,0) (6,6) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1234 big),True.intro⟩
theorem cornerNode100_2725 {n : ℕ} (big : 17<n) : Win n 4 (7,5) (4,1) (6,0) := by
  exact checkMove (k:=3) big (7,5) (4,1) (6,0) (6,4) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_740 big),True.intro⟩
theorem cornerNode100_2726 {n : ℕ} (big : 17<n) : Win n 3 (8,4) (4,1) (7,0) := by
  simpa [Prod.swap] using (p1152 big)
theorem cornerNode100_2727 {n : ℕ} (big : 17<n) : Win n 2 (9,3) (4,1) (8,0) := by
  exact checkMove (k:=1) big (9,3) (4,1) (8,0) (8,2) (4,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_737 big),⟨(cornerNode100_738 big),True.intro⟩⟩
theorem cornerNode100_2728 {n : ℕ} (big : 17<n) : Win n 1 (10,2) (4,1) (9,0) := by
  exact checkMove (k:=0) big (10,2) (4,1) (9,0) (10,2) (9,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2729 {n : ℕ} (big : 17<n) : Win n 1 (10,2) (4,1) (11,0) := by
  exact checkMove (k:=0) big (10,2) (4,1) (11,0) (10,2) (11,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2730 {n : ℕ} (big : 17<n) : Win n 2 (9,3) (4,1) (10,0) := by
  exact checkMove (k:=1) big (9,3) (4,1) (10,0) (10,2) (4,1) [(9,0),(11,0)]
    (by decide) (by decide) ⟨(cornerNode100_2728 big),⟨(cornerNode100_2729 big),True.intro⟩⟩
theorem cornerNode100_2731 {n : ℕ} (big : 17<n) : Win n 3 (8,4) (4,1) (9,0) := by
  exact checkMove (k:=2) big (8,4) (4,1) (9,0) (9,3) (4,1) [(8,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_2727 big),⟨(cornerNode100_2730 big),True.intro⟩⟩
theorem cornerNode100_2732 {n : ℕ} (big : 17<n) : Win n 4 (7,5) (4,1) (8,0) := by
  exact checkMove (k:=3) big (7,5) (4,1) (8,0) (8,4) (4,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2726 big),⟨(cornerNode100_2731 big),True.intro⟩⟩

#print axioms cornerNode100_2732
end OMA.S_oeis_a225551.SolUpper100
