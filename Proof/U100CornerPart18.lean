import SolRing
import U100CornerPart03
import U100CornerPart05
import U100CornerPart10
import U100CornerPart12
import U100CornerPart15
import U100CornerPart17
import U100Track

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolHandoff.RingCert
set_option maxHeartbeats 3000000
set_option linter.unnecessarySeqFocus false

theorem cornerNode100_4512 {n : ℕ} (big : 17<n) : Win n 6 (6,4) (3,5) (5,2) := by
  exact checkMove (k:=5) big (6,4) (3,5) (5,2) (6,4) (3,2) [(5,1),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_784 big) (by decide : 4≤5)),⟨(cornerNode100_791 big),True.intro⟩⟩
theorem cornerNode100_4513 {n : ℕ} (big : 17<n) : Win n 7 (7,5) (3,5) (4,3) := by
  exact checkMove (k:=6) big (7,5) (3,5) (4,3) (6,4) (3,5) [(4,2),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_4511 big),⟨(cornerNode100_4512 big),True.intro⟩⟩
theorem cornerNode100_4514 {n : ℕ} (big : 17<n) : Win n 1 (7,2) (5,5) (7,0) := by
  exact checkMove (k:=0) big (7,2) (5,5) (7,0) (7,2) (0,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4515 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (5,5) (6,0) := by
  exact checkMove (k:=1) big (6,3) (5,5) (6,0) (7,2) (5,5) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_4514 big),True.intro⟩
theorem cornerNode100_4516 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (5,5) (7,0) := by
  exact checkMove (k:=2) big (6,3) (5,5) (7,0) (6,3) (9,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_3127 big),True.intro⟩
theorem cornerNode100_4517 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (5,5) (7,1) := by
  exact checkMove (k:=2) big (6,3) (5,5) (7,1) (6,3) (9,1) [(6,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_3127 big),⟨(cornerNode100_4355 big),True.intro⟩⟩
theorem cornerNode100_4518 {n : ℕ} (big : 17<n) : Win n 4 (7,4) (5,5) (6,1) := by
  exact checkMove (k:=3) big (7,4) (5,5) (6,1) (6,3) (5,5) [(6,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4515 big) (by decide : 2≤3)),⟨(cornerNode100_4516 big),⟨(cornerNode100_4517 big),True.intro⟩⟩⟩
theorem cornerNode100_4519 {n : ℕ} (big : 17<n) : Win n 4 (7,4) (5,2) (6,0) := by
  exact checkMove (k:=3) big (7,4) (5,2) (6,0) (7,3) (5,2) [(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_1309 big),True.intro⟩
theorem cornerNode100_4520 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (5,2) (8,0) := by
  exact checkMove (k:=4) big (7,4) (5,2) (8,0) (7,4) (6,1) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2618 big),True.intro⟩
theorem cornerNode100_4521 {n : ℕ} (big : 17<n) : Win n 4 (8,3) (5,2) (7,1) := by
  exact checkMove (k:=3) big (8,3) (5,2) (7,1) (8,3) (5,1) [(7,0),(8,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1468 big) (by decide : 2≤3)),⟨(cornerNode100_1472 big),True.intro⟩⟩
theorem cornerNode100_4522 {n : ℕ} (big : 17<n) : Win n 4 (8,3) (5,2) (9,0) := by
  exact checkMove (k:=3) big (8,3) (5,2) (9,0) (8,3) (10,2) [(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_2558 big),True.intro⟩
theorem cornerNode100_4523 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (10,7) (8,0) := by
  exact checkMove (k:=2) big (8,3) (10,7) (8,0) (8,3) (10,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2555 big),True.intro⟩
theorem cornerNode100_4524 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (10,7) (8,1) := by
  exact checkMove (k:=2) big (8,3) (10,7) (8,1) (8,3) (10,1) [(7,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2555 big),⟨(cornerNode100_2557 big),True.intro⟩⟩
theorem cornerNode100_4525 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (10,7) (9,0) := by
  exact checkMove (k:=1) big (8,3) (10,7) (9,0) (8,2) (10,7) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2522 big),True.intro⟩
theorem cornerNode100_4526 {n : ℕ} (big : 17<n) : Win n 4 (8,3) (5,2) (9,1) := by
  exact checkMove (k:=3) big (8,3) (5,2) (9,1) (8,3) (10,7) [(8,0),(8,1),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_4523 big),⟨(cornerNode100_4524 big),⟨(liftBudget (cornerNode100_4525 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_4527 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (5,2) (8,1) := by
  exact checkMove (k:=4) big (7,4) (5,2) (8,1) (8,3) (5,2) [(7,1),(8,0),(9,0),(9,1)]
    (by decide) (by decide) ⟨(cornerNode100_4521 big),⟨(liftBudget (cornerNode100_2524 big) (by decide : 3≤4)),⟨(cornerNode100_4522 big),⟨(cornerNode100_4526 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4528 {n : ℕ} (big : 17<n) : Win n 6 (7,4) (5,5) (7,1) := by
  exact checkMove (k:=5) big (7,4) (5,5) (7,1) (7,4) (5,2) [(6,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4519 big) (by decide : 4≤5)),⟨(cornerNode100_4520 big),⟨(cornerNode100_4527 big),True.intro⟩⟩⟩
theorem cornerNode100_4529 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (5,5) (7,2) := by
  exact checkMove (k:=4) big (7,4) (5,5) (7,2) (7,4) (7,3) [(6,1),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_1439 big),⟨(cornerNode100_1445 big),True.intro⟩⟩
theorem cornerNode100_4530 {n : ℕ} (big : 17<n) : Win n 7 (7,5) (5,5) (6,2) := by
  exact checkMove (k:=6) big (7,5) (5,5) (6,2) (7,4) (5,5) [(6,1),(7,1),(7,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4518 big) (by decide : 4≤6)),⟨(cornerNode100_4528 big),⟨(liftBudget (cornerNode100_4529 big) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem cornerNode100_4531 {n : ℕ} (big : 17<n) : Win n 4 (7,3) (5,0) (8,1) := by
  exact checkMove (k:=3) big (7,3) (5,0) (8,1) (7,3) (9,4) [(7,0),(7,1),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_3762 big),⟨(cornerNode100_3763 big),⟨(liftBudget (cornerNode100_3764 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_4532 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (5,0) (7,1) := by
  exact checkMove (k:=4) big (7,4) (5,0) (7,1) (7,3) (5,0) [(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_4531 big),True.intro⟩
theorem cornerNode100_4533 {n : ℕ} (big : 17<n) : Win n 6 (7,4) (5,5) (6,2) := by
  exact checkMove (k:=5) big (7,4) (5,5) (6,2) (7,4) (5,0) [(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_4532 big),True.intro⟩
theorem cornerNode100_4534 {n : ℕ} (big : 17<n) : Win n 4 (8,3) (5,5) (7,0) := by
  exact checkMove (k:=3) big (8,3) (5,5) (7,0) (8,3) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1472 big),True.intro⟩
theorem cornerNode100_4535 {n : ℕ} (big : 17<n) : Win n 4 (8,3) (5,5) (7,1) := by
  exact checkMove (k:=3) big (8,3) (5,5) (7,1) (8,3) (5,1) [(7,0),(8,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1468 big) (by decide : 2≤3)),⟨(cornerNode100_1472 big),True.intro⟩⟩
theorem cornerNode100_4536 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (5,5) (7,0) := by
  exact checkMove (k:=0) big (8,2) (5,5) (7,0) (8,2) (5,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4537 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (10,5) (8,0) := by
  simpa [Prod.swap] using (p1164 big)
theorem cornerNode100_4538 {n : ℕ} (big : 17<n) : Win n 2 (8,2) (5,5) (9,0) := by
  exact checkMove (k:=1) big (8,2) (5,5) (9,0) (8,2) (10,5) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_4537 big),True.intro⟩
theorem cornerNode100_4539 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (5,5) (8,0) := by
  exact checkMove (k:=2) big (8,3) (5,5) (8,0) (8,2) (5,5) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4536 big) (by decide : 1≤2)),⟨(cornerNode100_4538 big),True.intro⟩⟩
theorem cornerNode100_4540 {n : ℕ} (big : 17<n) : Win n 2 (9,2) (5,5) (8,0) := by
  exact checkMove (k:=1) big (9,2) (5,5) (8,0) (9,2) (7,3) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_1440 big),True.intro⟩
theorem cornerNode100_4541 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (5,5) (9,0) := by
  exact checkMove (k:=2) big (8,3) (5,5) (9,0) (9,2) (5,5) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_4540 big),True.intro⟩
theorem cornerNode100_4542 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (5,5) (8,1) := by
  exact checkMove (k:=4) big (7,4) (5,5) (8,1) (8,3) (5,5) [(7,0),(7,1),(8,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_4534 big),⟨(cornerNode100_4535 big),⟨(liftBudget (cornerNode100_4539 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_4541 big) (by decide : 3≤4)),True.intro⟩⟩⟩⟩
theorem cornerNode100_4543 {n : ℕ} (big : 17<n) : Win n 7 (7,5) (5,5) (7,2) := by
  exact checkMove (k:=6) big (7,5) (5,5) (7,2) (7,4) (5,5) [(6,1),(6,2),(7,1),(8,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4518 big) (by decide : 4≤6)),⟨(cornerNode100_4533 big),⟨(cornerNode100_4528 big),⟨(liftBudget (cornerNode100_4542 big) (by decide : 5≤6)),True.intro⟩⟩⟩⟩
theorem cornerNode100_4544 {n : ℕ} (big : 17<n) : Win n 8 (7,5) (3,5) (6,3) := by
  exact checkMove (k:=7) big (7,5) (3,5) (6,3) (7,5) (5,5) [(6,2),(7,2)]
    (by decide) (by decide) ⟨(cornerNode100_4530 big),⟨(cornerNode100_4543 big),True.intro⟩⟩
theorem cornerNode100_4545 {n : ℕ} (big : 17<n) : Win n 9 (7,5) (2,6) (5,4) := by
  exact checkMove (k:=8) big (7,5) (2,6) (5,4) (7,5) (3,5) [(4,3),(6,3)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4513 big) (by decide : 7≤8)),⟨(cornerNode100_4544 big),True.intro⟩⟩
theorem cornerNode100_4546 {n : ℕ} (big : 17<n) : Win n 10 (7,6) (2,6) (5,5) := by
  exact checkMove (k:=9) big (7,6) (2,6) (5,5) (7,5) (2,6) [(4,5),(5,4)]
    (by decide) (by decide) ⟨(cornerNode100_4510 big),⟨(cornerNode100_4545 big),True.intro⟩⟩
theorem cornerNode100_4547 {n : ℕ} (big : 17<n) : Win n 11 (8,7) (2,6) (4,5) := by
  exact checkMove (k:=10) big (8,7) (2,6) (4,5) (7,6) (2,6) [(3,4),(5,4),(5,5)]
    (by decide) (by decide) ⟨(cornerNode100_4392 big),⟨(cornerNode100_4509 big),⟨(cornerNode100_4546 big),True.intro⟩⟩⟩

#print axioms cornerNode100_4547
end OMA.S_oeis_a225551.SolUpper100
