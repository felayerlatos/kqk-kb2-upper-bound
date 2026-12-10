import SolRing
import U100CornerPart00
import U100CornerPart01
import U100CornerPart02
import U100CornerPart03
import U100CornerPart04
import U100CornerPart05
import U100Track

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolHandoff.RingCert
set_option maxHeartbeats 3000000
set_option linter.unnecessarySeqFocus false

theorem cornerNode100_1509 {n : ℕ} (big : 17<n) : Win n 6 (5,3) (1,5) (2,3) := by
  exact checkMove (k:=5) big (5,3) (1,5) (2,3) (4,3) (1,5) [(2,2)]
    (by decide) (by decide) ⟨(cornerNode100_586 big),True.intro⟩
theorem cornerNode100_1510 {n : ℕ} (big : 17<n) : Win n 7 (5,4) (1,5) (3,4) := by
  exact checkMove (k:=6) big (5,4) (1,5) (3,4) (5,3) (1,5) [(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_1509 big),True.intro⟩
theorem cornerNode100_1511 {n : ℕ} (big : 17<n) : Win n 8 (6,5) (1,5) (2,3) := by
  exact checkMove (k:=7) big (6,5) (1,5) (2,3) (5,4) (1,5) [(2,2),(3,2),(3,4)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1508 big) (by decide : 6≤7)),⟨(liftBudget (cornerNode100_809 big) (by decide : 6≤7)),⟨(cornerNode100_1510 big),True.intro⟩⟩⟩
theorem cornerNode100_1512 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (3,5) (4,2) := by
  exact checkMove (k:=6) big (6,5) (3,5) (4,2) (5,4) (3,5) [(4,1),(5,1),(5,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1362 big) (by decide : 5≤6)),⟨(cornerNode100_1373 big),⟨(liftBudget (cornerNode100_1374 big) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem cornerNode100_1513 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (3,5) (5,2) := by
  exact checkMove (k:=6) big (6,5) (3,5) (5,2) (6,5) (3,3) [(4,1),(6,1),(6,2)]
    (by decide) (by decide) ⟨(cornerNode100_1453 big),⟨(cornerNode100_1489 big),⟨(cornerNode100_1497 big),True.intro⟩⟩⟩
theorem cornerNode100_1514 {n : ℕ} (big : 17<n) : Win n 8 (6,5) (1,5) (4,3) := by
  exact checkMove (k:=7) big (6,5) (1,5) (4,3) (6,5) (3,5) [(4,2),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_1512 big),⟨(cornerNode100_1513 big),True.intro⟩⟩
theorem cornerNode100_1515 {n : ℕ} (big : 17<n) : Win n 7 (6,4) (1,5) (3,4) := by
  exact checkMove (k:=6) big (6,4) (1,5) (3,4) (5,3) (1,5) [(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_1509 big),True.intro⟩
theorem cornerNode100_1516 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (2,3) (3,0) := by
  exact checkMove (k:=1) big (5,3) (2,3) (3,0) (4,2) (2,3) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_716 big),True.intro⟩
theorem cornerNode100_1517 {n : ℕ} (big : 17<n) : Win n 4 (5,3) (2,4) (3,1) := by
  exact checkMove (k:=3) big (5,3) (2,4) (3,1) (5,3) (2,3) [(3,0),(4,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1516 big) (by decide : 2≤3)),⟨(cornerNode100_767 big),True.intro⟩⟩
theorem cornerNode100_1518 {n : ℕ} (big : 17<n) : Win n 4 (5,3) (2,4) (4,1) := by
  exact checkMove (k:=3) big (5,3) (2,4) (4,1) (5,3) (2,1) [(4,0),(5,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_540 big) (by decide : 2≤3)),⟨(liftBudget (cornerNode100_557 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_1519 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (2,4) (3,2) := by
  exact checkMove (k:=4) big (6,4) (2,4) (3,2) (5,3) (2,4) [(3,1),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_1517 big),⟨(cornerNode100_1518 big),True.intro⟩⟩
theorem cornerNode100_1520 {n : ℕ} (big : 17<n) : Win n 1 (5,2) (4,4) (6,0) := by
  exact checkMove (k:=0) big (5,2) (4,4) (6,0) (5,2) (8,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1521 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (4,4) (5,0) := by
  exact checkMove (k:=1) big (6,3) (4,4) (5,0) (5,2) (4,4) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1520 big),True.intro⟩
theorem cornerNode100_1522 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (4,4) (6,0) := by
  exact checkMove (k:=2) big (6,3) (4,4) (6,0) (6,3) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_430 big),True.intro⟩
theorem cornerNode100_1523 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (4,4) (6,1) := by
  exact checkMove (k:=2) big (6,3) (4,4) (6,1) (6,3) (4,1) [(6,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_672 big),⟨(cornerNode100_430 big),True.intro⟩⟩
theorem cornerNode100_1524 {n : ℕ} (big : 17<n) : Win n 4 (6,4) (4,4) (5,1) := by
  exact checkMove (k:=3) big (6,4) (4,4) (5,1) (6,3) (4,4) [(5,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1521 big) (by decide : 2≤3)),⟨(cornerNode100_1522 big),⟨(cornerNode100_1523 big),True.intro⟩⟩⟩
theorem cornerNode100_1525 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (4,4) (5,1) := by
  exact checkMove (k:=3) big (6,3) (4,4) (5,1) (6,3) (4,3) [(5,0),(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_720 big) (by decide : 2≤3)),⟨(cornerNode100_721 big),True.intro⟩⟩
theorem cornerNode100_1526 {n : ℕ} (big : 17<n) : Win n 1 (7,2) (4,4) (6,0) := by
  exact checkMove (k:=0) big (7,2) (4,4) (6,0) (7,2) (4,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1527 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (4,4) (7,0) := by
  exact checkMove (k:=1) big (6,3) (4,4) (7,0) (7,2) (4,4) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1526 big),True.intro⟩
theorem cornerNode100_1528 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (4,4) (6,1) := by
  exact checkMove (k:=4) big (6,4) (4,4) (6,1) (6,3) (4,4) [(5,0),(5,1),(6,0),(7,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1521 big) (by decide : 2≤4)),⟨(cornerNode100_1525 big),⟨(liftBudget (cornerNode100_1522 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_1527 big) (by decide : 2≤4)),True.intro⟩⟩⟩⟩
theorem cornerNode100_1529 {n : ℕ} (big : 17<n) : Win n 6 (6,4) (2,4) (5,2) := by
  exact checkMove (k:=5) big (6,4) (2,4) (5,2) (6,4) (4,4) [(5,1),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1524 big) (by decide : 4≤5)),⟨(cornerNode100_1528 big),True.intro⟩⟩
theorem cornerNode100_1530 {n : ℕ} (big : 17<n) : Win n 7 (6,4) (1,5) (4,3) := by
  exact checkMove (k:=6) big (6,4) (1,5) (4,3) (6,4) (2,4) [(3,2),(5,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1519 big) (by decide : 5≤6)),⟨(cornerNode100_1529 big),True.intro⟩⟩
theorem cornerNode100_1531 {n : ℕ} (big : 17<n) : Win n 8 (6,5) (1,5) (4,4) := by
  exact checkMove (k:=7) big (6,5) (1,5) (4,4) (6,4) (1,5) [(3,4),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_1515 big),⟨(cornerNode100_1530 big),True.intro⟩⟩
theorem cornerNode100_1532 {n : ℕ} (big : 17<n) : Win n 9 (7,6) (1,5) (3,4) := by
  exact checkMove (k:=8) big (7,6) (1,5) (3,4) (6,5) (1,5) [(2,3),(4,3),(4,4)]
    (by decide) (by decide) ⟨(cornerNode100_1511 big),⟨(cornerNode100_1514 big),⟨(cornerNode100_1531 big),True.intro⟩⟩⟩
theorem cornerNode100_1533 {n : ℕ} (big : 17<n) : Win n 1 (0,2) (7,1) (1,0) := by
  exact checkMove (k:=0) big (0,2) (7,1) (1,0) (0,2) (1,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1534 {n : ℕ} (big : 17<n) : Win n 2 (1,3) (7,1) (0,0) := by
  exact checkMove (k:=1) big (1,3) (7,1) (0,0) (0,2) (7,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1533 big),True.intro⟩
theorem cornerNode100_1535 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (7,1) (1,0) := by
  exact checkMove (k:=0) big (2,2) (7,1) (1,0) (2,2) (1,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1536 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (7,1) (3,0) := by
  exact checkMove (k:=0) big (2,2) (7,1) (3,0) (2,2) (3,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1537 {n : ℕ} (big : 17<n) : Win n 2 (1,3) (7,1) (2,0) := by
  exact checkMove (k:=1) big (1,3) (7,1) (2,0) (2,2) (7,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1535 big),⟨(cornerNode100_1536 big),True.intro⟩⟩
theorem cornerNode100_1538 {n : ℕ} (big : 17<n) : Win n 3 (0,4) (7,1) (1,0) := by
  exact checkMove (k:=2) big (0,4) (7,1) (1,0) (1,3) (7,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1534 big),⟨(cornerNode100_1537 big),True.intro⟩⟩
theorem cornerNode100_1539 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (7,1) (0,0) := by
  exact checkMove (k:=3) big (1,5) (7,1) (0,0) (0,4) (7,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1538 big),True.intro⟩
theorem cornerNode100_1540 {n : ℕ} (big : 17<n) : Win n 3 (2,4) (7,1) (1,0) := by
  exact checkMove (k:=2) big (2,4) (7,1) (1,0) (1,3) (7,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1534 big),⟨(cornerNode100_1537 big),True.intro⟩⟩
theorem cornerNode100_1541 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (7,1) (2,0) := by
  exact checkMove (k:=1) big (3,3) (7,1) (2,0) (2,2) (7,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1535 big),⟨(cornerNode100_1536 big),True.intro⟩⟩
theorem cornerNode100_1542 {n : ℕ} (big : 17<n) : Win n 3 (2,4) (7,1) (3,0) := by
  exact checkMove (k:=2) big (2,4) (7,1) (3,0) (3,3) (7,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1541 big),⟨(cornerNode100_552 big),True.intro⟩⟩
theorem cornerNode100_1543 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (7,1) (2,0) := by
  exact checkMove (k:=3) big (1,5) (7,1) (2,0) (2,4) (7,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1540 big),⟨(cornerNode100_1542 big),True.intro⟩⟩
theorem cornerNode100_1544 {n : ℕ} (big : 17<n) : Win n 5 (1,6) (7,1) (1,0) := by
  exact checkMove (k:=4) big (1,6) (7,1) (1,0) (1,5) (7,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1539 big),⟨(cornerNode100_1543 big),True.intro⟩⟩
theorem cornerNode100_1545 {n : ℕ} (big : 17<n) : Win n 3 (2,4) (7,1) (5,0) := by
  exact checkMove (k:=2) big (2,4) (7,1) (5,0) (3,3) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_552 big),True.intro⟩
theorem cornerNode100_1546 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (7,1) (4,0) := by
  exact checkMove (k:=3) big (1,5) (7,1) (4,0) (2,4) (7,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1542 big),⟨(cornerNode100_1545 big),True.intro⟩⟩
theorem cornerNode100_1547 {n : ℕ} (big : 17<n) : Win n 5 (1,6) (7,1) (3,0) := by
  exact checkMove (k:=4) big (1,6) (7,1) (3,0) (1,5) (7,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1543 big),⟨(cornerNode100_1546 big),True.intro⟩⟩
theorem cornerNode100_1548 {n : ℕ} (big : 17<n) : Win n 6 (2,7) (7,1) (2,0) := by
  exact checkMove (k:=5) big (2,7) (7,1) (2,0) (1,6) (7,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1544 big),⟨(cornerNode100_1547 big),True.intro⟩⟩
theorem cornerNode100_1549 {n : ℕ} (big : 17<n) : Win n 5 (1,6) (7,1) (5,0) := by
  exact checkMove (k:=4) big (1,6) (7,1) (5,0) (1,5) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1546 big),True.intro⟩
theorem cornerNode100_1550 {n : ℕ} (big : 17<n) : Win n 6 (2,7) (7,1) (4,0) := by
  exact checkMove (k:=5) big (2,7) (7,1) (4,0) (1,6) (7,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1547 big),⟨(cornerNode100_1549 big),True.intro⟩⟩
theorem cornerNode100_1551 {n : ℕ} (big : 17<n) : Win n 7 (2,7) (2,6) (3,0) := by
  exact checkMove (k:=6) big (2,7) (2,6) (3,0) (2,7) (7,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1548 big),⟨(cornerNode100_1550 big),True.intro⟩⟩
theorem cornerNode100_1552 {n : ℕ} (big : 17<n) : Win n 6 (2,7) (3,1) (0,0) := by
  exact checkMove (k:=5) big (2,7) (3,1) (0,0) (1,6) (3,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_49 big),True.intro⟩
theorem cornerNode100_1553 {n : ℕ} (big : 17<n) : Win n 7 (2,7) (4,1) (1,0) := by
  exact checkMove (k:=6) big (2,7) (4,1) (1,0) (2,7) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_1552 big),True.intro⟩
theorem cornerNode100_1554 {n : ℕ} (big : 17<n) : Win n 8 (2,7) (4,4) (2,0) := by
  exact checkMove (k:=7) big (2,7) (4,4) (2,0) (2,7) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1553 big),True.intro⟩
theorem cornerNode100_1555 {n : ℕ} (big : 17<n) : Win n 7 (2,7) (3,3) (1,0) := by
  exact checkMove (k:=6) big (2,7) (3,3) (1,0) (2,7) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_1552 big),True.intro⟩
theorem cornerNode100_1556 {n : ℕ} (big : 17<n) : Win n 3 (1,4) (1,3) (0,0) := by
  exact checkMove (k:=2) big (1,4) (1,3) (0,0) (2,3) (1,3) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_336 big),True.intro⟩
theorem cornerNode100_1557 {n : ℕ} (big : 17<n) : Win n 4 (0,5) (1,3) (0,1) := by
  exact checkMove (k:=3) big (0,5) (1,3) (0,1) (1,4) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_1556 big),True.intro⟩
theorem cornerNode100_1558 {n : ℕ} (big : 17<n) : Win n 5 (1,6) (1,3) (0,0) := by
  exact checkMove (k:=4) big (1,6) (1,3) (0,0) (0,5) (1,3) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_1557 big),True.intro⟩
theorem cornerNode100_1559 {n : ℕ} (big : 17<n) : Win n 6 (1,6) (3,3) (0,1) := by
  exact checkMove (k:=5) big (1,6) (3,3) (0,1) (1,6) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_1558 big),True.intro⟩
theorem cornerNode100_1560 {n : ℕ} (big : 17<n) : Win n 3 (0,4) (1,3) (0,1) := by
  exact checkMove (k:=2) big (0,4) (1,3) (0,1) (0,3) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_132 big),True.intro⟩
theorem cornerNode100_1561 {n : ℕ} (big : 17<n) : Win n 4 (0,5) (1,3) (0,0) := by
  exact checkMove (k:=3) big (0,5) (1,3) (0,0) (0,4) (1,3) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_1560 big),True.intro⟩
theorem cornerNode100_1562 {n : ℕ} (big : 17<n) : Win n 5 (0,5) (3,3) (0,1) := by
  exact checkMove (k:=4) big (0,5) (3,3) (0,1) (0,5) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_1561 big),True.intro⟩
theorem cornerNode100_1563 {n : ℕ} (big : 17<n) : Win n 4 (0,4) (3,3) (0,1) := by
  exact checkMove (k:=3) big (0,4) (3,3) (0,1) (0,3) (3,3) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_40 big),True.intro⟩
theorem cornerNode100_1564 {n : ℕ} (big : 17<n) : Win n 4 (0,4) (3,3) (0,2) := by
  exact checkMove (k:=3) big (0,4) (3,3) (0,2) (0,4) (1,3) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_1560 big),True.intro⟩
theorem cornerNode100_1565 {n : ℕ} (big : 17<n) : Win n 4 (0,4) (3,3) (2,1) := by
  exact checkMove (k:=3) big (0,4) (3,3) (2,1) (0,3) (3,3) [(1,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_40 big),⟨(liftBudget (cornerNode100_135 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_1566 {n : ℕ} (big : 17<n) : Win n 5 (0,5) (3,3) (1,2) := by
  exact checkMove (k:=4) big (0,5) (3,3) (1,2) (0,4) (3,3) [(0,1),(0,2),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_1563 big),⟨(cornerNode100_1564 big),⟨(cornerNode100_1565 big),True.intro⟩⟩⟩
theorem cornerNode100_1567 {n : ℕ} (big : 17<n) : Win n 6 (1,6) (3,3) (0,2) := by
  exact checkMove (k:=5) big (1,6) (3,3) (0,2) (0,5) (3,3) [(0,1),(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_1562 big),⟨(cornerNode100_1566 big),True.intro⟩⟩
theorem cornerNode100_1568 {n : ℕ} (big : 17<n) : Win n 4 (0,4) (3,3) (1,0) := by
  exact checkMove (k:=3) big (0,4) (3,3) (1,0) (0,4) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_14 big),True.intro⟩
theorem cornerNode100_1569 {n : ℕ} (big : 17<n) : Win n 5 (0,5) (3,3) (2,0) := by
  exact checkMove (k:=4) big (0,5) (3,3) (2,0) (0,4) (3,3) [(1,0),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_1568 big),⟨(cornerNode100_1565 big),True.intro⟩⟩
theorem cornerNode100_1570 {n : ℕ} (big : 17<n) : Win n 6 (1,6) (3,3) (2,1) := by
  exact checkMove (k:=5) big (1,6) (3,3) (2,1) (0,5) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_36 big),⟨(cornerNode100_1566 big),⟨(cornerNode100_1569 big),True.intro⟩⟩⟩
theorem cornerNode100_1571 {n : ℕ} (big : 17<n) : Win n 7 (2,7) (3,3) (1,2) := by
  exact checkMove (k:=6) big (2,7) (3,3) (1,2) (1,6) (3,3) [(0,1),(0,2),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_1559 big),⟨(cornerNode100_1567 big),⟨(cornerNode100_1570 big),True.intro⟩⟩⟩
theorem cornerNode100_1572 {n : ℕ} (big : 17<n) : Win n 7 (2,7) (3,3) (2,0) := by
  exact checkMove (k:=6) big (2,7) (3,3) (2,0) (1,6) (3,3) [(1,0),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_17 big),⟨(cornerNode100_1570 big),True.intro⟩⟩
theorem cornerNode100_1573 {n : ℕ} (big : 17<n) : Win n 8 (2,7) (4,4) (2,1) := by
  exact checkMove (k:=7) big (2,7) (4,4) (2,1) (2,7) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1555 big),⟨(cornerNode100_1571 big),⟨(cornerNode100_1572 big),True.intro⟩⟩⟩
theorem cornerNode100_1574 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (6,1) (0,0) := by
  exact checkMove (k:=0) big (1,2) (6,1) (0,0) (1,2) (0,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1575 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (6,1) (2,0) := by
  exact checkMove (k:=0) big (1,2) (6,1) (2,0) (1,2) (2,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1576 {n : ℕ} (big : 17<n) : Win n 2 (0,3) (6,1) (1,0) := by
  exact checkMove (k:=1) big (0,3) (6,1) (1,0) (1,2) (6,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1574 big),⟨(cornerNode100_1575 big),True.intro⟩⟩
theorem cornerNode100_1577 {n : ℕ} (big : 17<n) : Win n 3 (1,4) (6,1) (0,0) := by
  exact checkMove (k:=2) big (1,4) (6,1) (0,0) (0,3) (6,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1576 big),True.intro⟩
theorem cornerNode100_1578 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (6,1) (1,0) := by
  exact checkMove (k:=1) big (2,3) (6,1) (1,0) (1,2) (6,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1574 big),⟨(cornerNode100_1575 big),True.intro⟩⟩
theorem cornerNode100_1579 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (6,1) (3,0) := by
  exact checkMove (k:=1) big (2,3) (6,1) (3,0) (3,2) (6,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_476 big),⟨(cornerNode100_477 big),True.intro⟩⟩
theorem cornerNode100_1580 {n : ℕ} (big : 17<n) : Win n 3 (1,4) (6,1) (2,0) := by
  exact checkMove (k:=2) big (1,4) (6,1) (2,0) (2,3) (6,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1578 big),⟨(cornerNode100_1579 big),True.intro⟩⟩
theorem cornerNode100_1581 {n : ℕ} (big : 17<n) : Win n 4 (0,5) (6,1) (1,0) := by
  exact checkMove (k:=3) big (0,5) (6,1) (1,0) (1,4) (6,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1577 big),⟨(cornerNode100_1580 big),True.intro⟩⟩
theorem cornerNode100_1582 {n : ℕ} (big : 17<n) : Win n 3 (1,4) (6,1) (4,0) := by
  exact checkMove (k:=2) big (1,4) (6,1) (4,0) (2,3) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1579 big),True.intro⟩
theorem cornerNode100_1583 {n : ℕ} (big : 17<n) : Win n 4 (0,5) (6,1) (3,0) := by
  exact checkMove (k:=3) big (0,5) (6,1) (3,0) (1,4) (6,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1580 big),⟨(cornerNode100_1582 big),True.intro⟩⟩
theorem cornerNode100_1584 {n : ℕ} (big : 17<n) : Win n 5 (1,6) (6,1) (2,0) := by
  exact checkMove (k:=4) big (1,6) (6,1) (2,0) (0,5) (6,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1581 big),⟨(cornerNode100_1583 big),True.intro⟩⟩
theorem cornerNode100_1585 {n : ℕ} (big : 17<n) : Win n 5 (1,6) (6,1) (4,0) := by
  exact checkMove (k:=4) big (1,6) (6,1) (4,0) (0,5) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1583 big),True.intro⟩
theorem cornerNode100_1586 {n : ℕ} (big : 17<n) : Win n 6 (2,7) (6,1) (3,0) := by
  exact checkMove (k:=5) big (2,7) (6,1) (3,0) (1,6) (6,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1584 big),⟨(cornerNode100_1585 big),True.intro⟩⟩
theorem cornerNode100_1587 {n : ℕ} (big : 17<n) : Win n 7 (2,7) (1,1) (4,0) := by
  exact checkMove (k:=6) big (2,7) (1,1) (4,0) (2,7) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1586 big),True.intro⟩
theorem cornerNode100_1588 {n : ℕ} (big : 17<n) : Win n 8 (2,7) (4,4) (3,0) := by
  exact checkMove (k:=7) big (2,7) (4,4) (3,0) (2,7) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1587 big),True.intro⟩
theorem cornerNode100_1589 {n : ℕ} (big : 17<n) : Win n 7 (1,6) (4,4) (2,1) := by
  exact checkMove (k:=6) big (1,6) (4,4) (2,1) (1,6) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_17 big),⟨(cornerNode100_31 big),⟨(cornerNode100_47 big),True.intro⟩⟩⟩
theorem cornerNode100_1590 {n : ℕ} (big : 17<n) : Win n 6 (1,6) (4,4) (2,3) := by
  exact checkMove (k:=5) big (1,6) (4,4) (2,3) (1,6) (4,2) [(1,3),(1,4),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_99 big),⟨(liftBudget (cornerNode100_102 big) (by decide : 3≤5)),⟨(cornerNode100_107 big),True.intro⟩⟩⟩
theorem cornerNode100_1591 {n : ℕ} (big : 17<n) : Win n 1 (0,2) (4,1) (1,0) := by
  exact checkMove (k:=0) big (0,2) (4,1) (1,0) (0,2) (1,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1592 {n : ℕ} (big : 17<n) : Win n 2 (0,3) (4,1) (0,0) := by
  exact checkMove (k:=1) big (0,3) (4,1) (0,0) (0,2) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1591 big),True.intro⟩
theorem cornerNode100_1593 {n : ℕ} (big : 17<n) : Win n 2 (0,3) (4,1) (2,0) := by
  exact checkMove (k:=1) big (0,3) (4,1) (2,0) (0,2) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1591 big),True.intro⟩
theorem cornerNode100_1594 {n : ℕ} (big : 17<n) : Win n 3 (0,4) (4,1) (1,0) := by
  exact checkMove (k:=2) big (0,4) (4,1) (1,0) (0,3) (4,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1592 big),⟨(cornerNode100_1593 big),True.intro⟩⟩
theorem cornerNode100_1595 {n : ℕ} (big : 17<n) : Win n 4 (0,5) (4,1) (0,0) := by
  exact checkMove (k:=3) big (0,5) (4,1) (0,0) (0,4) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1594 big),True.intro⟩
theorem cornerNode100_1596 {n : ℕ} (big : 17<n) : Win n 4 (0,5) (4,1) (2,0) := by
  exact checkMove (k:=3) big (0,5) (4,1) (2,0) (0,4) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1594 big),True.intro⟩
theorem cornerNode100_1597 {n : ℕ} (big : 17<n) : Win n 5 (1,6) (4,1) (1,0) := by
  exact checkMove (k:=4) big (1,6) (4,1) (1,0) (0,5) (4,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1595 big),⟨(cornerNode100_1596 big),True.intro⟩⟩
theorem cornerNode100_1598 {n : ℕ} (big : 17<n) : Win n 6 (1,6) (4,3) (2,0) := by
  exact checkMove (k:=5) big (1,6) (4,3) (2,0) (1,6) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1597 big),True.intro⟩
theorem cornerNode100_1599 {n : ℕ} (big : 17<n) : Win n 5 (1,6) (4,1) (1,2) := by
  exact checkMove (k:=4) big (1,6) (4,1) (1,2) (1,6) (3,1) [(0,2),(0,3),(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_23 big),⟨(cornerNode100_28 big),⟨(cornerNode100_30 big),True.intro⟩⟩⟩
theorem cornerNode100_1600 {n : ℕ} (big : 17<n) : Win n 4 (1,6) (3,2) (0,3) := by
  exact checkMove (k:=3) big (1,6) (3,2) (0,3) (0,5) (3,2) [(1,3)]
    (by decide) (by decide) ⟨(cornerNode100_54 big),True.intro⟩
theorem cornerNode100_1601 {n : ℕ} (big : 17<n) : Win n 2 (1,5) (1,0) (0,2) := by
  exact checkMove (k:=1) big (1,5) (1,0) (0,2) (2,4) (1,0) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_835 big),True.intro⟩
theorem cornerNode100_1602 {n : ℕ} (big : 17<n) : Win n 3 (1,6) (1,0) (0,3) := by
  exact checkMove (k:=2) big (1,6) (1,0) (0,3) (1,5) (1,0) [(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_1601 big),True.intro⟩
theorem cornerNode100_1603 {n : ℕ} (big : 17<n) : Win n 4 (1,6) (3,2) (0,4) := by
  exact checkMove (k:=3) big (1,6) (3,2) (0,4) (1,6) (1,0) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_1602 big),True.intro⟩
theorem cornerNode100_1604 {n : ℕ} (big : 17<n) : Win n 4 (1,6) (3,2) (2,4) := by
  exact checkMove (k:=3) big (1,6) (3,2) (2,4) (2,6) (3,2) [(1,3)]
    (by decide) (by decide) ⟨(cornerNode100_876 big),True.intro⟩
theorem cornerNode100_1605 {n : ℕ} (big : 17<n) : Win n 5 (1,6) (4,1) (1,3) := by
  exact checkMove (k:=4) big (1,6) (4,1) (1,3) (1,6) (3,2) [(0,3),(0,4),(2,4)]
    (by decide) (by decide) ⟨(cornerNode100_1600 big),⟨(cornerNode100_1603 big),⟨(cornerNode100_1604 big),True.intro⟩⟩⟩
theorem cornerNode100_1606 {n : ℕ} (big : 17<n) : Win n 5 (1,6) (4,1) (3,3) := by
  exact checkMove (k:=4) big (1,6) (4,1) (3,3) (2,5) (4,1) [(2,2)]
    (by decide) (by decide) ⟨(cornerNode100_832 big),True.intro⟩
theorem cornerNode100_1607 {n : ℕ} (big : 17<n) : Win n 6 (1,6) (4,3) (2,2) := by
  exact checkMove (k:=5) big (1,6) (4,3) (2,2) (1,6) (4,1) [(1,2),(1,3),(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_1599 big),⟨(cornerNode100_1605 big),⟨(cornerNode100_1606 big),True.intro⟩⟩⟩
theorem cornerNode100_1608 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (4,1) (0,0) := by
  exact checkMove (k:=0) big (1,2) (4,1) (0,0) (1,2) (0,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1609 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (4,1) (2,0) := by
  exact checkMove (k:=0) big (1,2) (4,1) (2,0) (1,2) (2,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1610 {n : ℕ} (big : 17<n) : Win n 2 (0,3) (4,1) (1,0) := by
  exact checkMove (k:=1) big (0,3) (4,1) (1,0) (1,2) (4,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1608 big),⟨(cornerNode100_1609 big),True.intro⟩⟩
theorem cornerNode100_1611 {n : ℕ} (big : 17<n) : Win n 3 (0,4) (4,1) (0,0) := by
  exact checkMove (k:=2) big (0,4) (4,1) (0,0) (0,3) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1610 big),True.intro⟩
theorem cornerNode100_1612 {n : ℕ} (big : 17<n) : Win n 3 (0,4) (4,1) (2,0) := by
  exact checkMove (k:=2) big (0,4) (4,1) (2,0) (0,3) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1610 big),True.intro⟩
theorem cornerNode100_1613 {n : ℕ} (big : 17<n) : Win n 4 (0,5) (4,1) (1,0) := by
  exact checkMove (k:=3) big (0,5) (4,1) (1,0) (0,4) (4,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1611 big),⟨(cornerNode100_1612 big),True.intro⟩⟩
theorem cornerNode100_1614 {n : ℕ} (big : 17<n) : Win n 5 (0,5) (4,3) (2,0) := by
  exact checkMove (k:=4) big (0,5) (4,3) (2,0) (0,5) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1613 big),True.intro⟩
theorem cornerNode100_1615 {n : ℕ} (big : 17<n) : Win n 4 (0,4) (4,3) (2,0) := by
  exact checkMove (k:=3) big (0,4) (4,3) (2,0) (0,4) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1594 big),True.intro⟩
theorem cornerNode100_1616 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (2,3) (1,0) := by
  exact checkMove (k:=0) big (1,2) (2,3) (1,0) (1,2) (5,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1617 {n : ℕ} (big : 17<n) : Win n 2 (0,3) (2,3) (0,0) := by
  exact checkMove (k:=1) big (0,3) (2,3) (0,0) (1,2) (2,3) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1616 big),True.intro⟩
theorem cornerNode100_1618 {n : ℕ} (big : 17<n) : Win n 1 (0,2) (2,3) (0,0) := by
  exact checkMove (k:=0) big (0,2) (2,3) (0,0) (0,2) (0,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1619 {n : ℕ} (big : 17<n) : Win n 2 (0,3) (2,3) (1,0) := by
  exact checkMove (k:=1) big (0,3) (2,3) (1,0) (0,2) (2,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_1618 big),True.intro⟩
theorem cornerNode100_1620 {n : ℕ} (big : 17<n) : Win n 3 (0,3) (4,3) (1,1) := by
  exact checkMove (k:=2) big (0,3) (4,3) (1,1) (0,3) (2,3) [(0,0),(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1617 big),⟨(cornerNode100_1619 big),True.intro⟩⟩
theorem cornerNode100_1621 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (4,3) (2,0) := by
  exact checkMove (k:=0) big (1,2) (4,3) (2,0) (1,2) (2,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1622 {n : ℕ} (big : 17<n) : Win n 2 (1,2) (4,3) (3,0) := by
  exact checkMove (k:=1) big (1,2) (4,3) (3,0) (2,2) (4,3) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_498 big),True.intro⟩
theorem cornerNode100_1623 {n : ℕ} (big : 17<n) : Win n 3 (0,3) (4,3) (3,1) := by
  exact checkMove (k:=2) big (0,3) (4,3) (3,1) (1,2) (4,3) [(2,0),(3,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1621 big) (by decide : 1≤2)),⟨(cornerNode100_1622 big),True.intro⟩⟩
theorem cornerNode100_1624 {n : ℕ} (big : 17<n) : Win n 4 (0,4) (4,3) (2,2) := by
  exact checkMove (k:=3) big (0,4) (4,3) (2,2) (0,3) (4,3) [(1,1),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_1620 big),⟨(cornerNode100_1623 big),True.intro⟩⟩
theorem cornerNode100_1625 {n : ℕ} (big : 17<n) : Win n 3 (0,3) (4,3) (2,0) := by
  exact checkMove (k:=2) big (0,3) (4,3) (2,0) (0,3) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1610 big),True.intro⟩
theorem cornerNode100_1626 {n : ℕ} (big : 17<n) : Win n 4 (0,4) (4,3) (3,0) := by
  exact checkMove (k:=3) big (0,4) (4,3) (3,0) (0,3) (4,3) [(2,0),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_1625 big),⟨(cornerNode100_1623 big),True.intro⟩⟩
theorem cornerNode100_1627 {n : ℕ} (big : 17<n) : Win n 5 (0,5) (4,3) (3,1) := by
  exact checkMove (k:=4) big (0,5) (4,3) (3,1) (0,4) (4,3) [(2,0),(2,2),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1615 big),⟨(cornerNode100_1624 big),⟨(cornerNode100_1626 big),True.intro⟩⟩⟩
theorem cornerNode100_1628 {n : ℕ} (big : 17<n) : Win n 6 (1,6) (4,3) (3,0) := by
  exact checkMove (k:=5) big (1,6) (4,3) (3,0) (0,5) (4,3) [(2,0),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_1614 big),⟨(cornerNode100_1627 big),True.intro⟩⟩
theorem cornerNode100_1629 {n : ℕ} (big : 17<n) : Win n 7 (1,6) (4,4) (3,1) := by
  exact checkMove (k:=6) big (1,6) (4,4) (3,1) (1,6) (4,3) [(2,0),(2,2),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1598 big),⟨(cornerNode100_1607 big),⟨(cornerNode100_1628 big),True.intro⟩⟩⟩
theorem cornerNode100_1630 {n : ℕ} (big : 17<n) : Win n 8 (2,7) (4,4) (3,2) := by
  exact checkMove (k:=7) big (2,7) (4,4) (3,2) (1,6) (4,4) [(2,1),(2,3),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_1589 big),⟨(liftBudget (cornerNode100_1590 big) (by decide : 6≤7)),⟨(cornerNode100_1629 big),True.intro⟩⟩⟩
theorem cornerNode100_1631 {n : ℕ} (big : 17<n) : Win n 9 (2,7) (2,6) (3,1) := by
  exact checkMove (k:=8) big (2,7) (2,6) (3,1) (2,7) (4,4) [(2,0),(2,1),(3,0),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_1554 big),⟨(cornerNode100_1573 big),⟨(cornerNode100_1588 big),⟨(cornerNode100_1630 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1632 {n : ℕ} (big : 17<n) : Win n 4 (2,7) (2,2) (1,4) := by
  exact checkMove (k:=3) big (2,7) (2,2) (1,4) (2,6) (2,2) [(0,3),(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_826 big),⟨(liftBudget (cornerNode100_828 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_1633 {n : ℕ} (big : 17<n) : Win n 5 (2,7) (3,2) (0,3) := by
  exact checkMove (k:=4) big (2,7) (3,2) (0,3) (2,7) (2,2) [(1,4)]
    (by decide) (by decide) ⟨(cornerNode100_1632 big),True.intro⟩
theorem cornerNode100_1634 {n : ℕ} (big : 17<n) : Win n 2 (2,7) (1,2) (0,5) := by
  exact checkMove (k:=1) big (2,7) (1,2) (0,5) (2,7) (1,3) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1126 big),True.intro⟩
theorem cornerNode100_1635 {n : ℕ} (big : 17<n) : Win n 3 (2,7) (3,2) (0,4) := by
  exact checkMove (k:=2) big (2,7) (3,2) (0,4) (2,7) (1,2) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_1634 big),True.intro⟩
theorem cornerNode100_1636 {n : ℕ} (big : 17<n) : Win n 3 (1,6) (3,2) (1,3) := by
  exact checkMove (k:=2) big (1,6) (3,2) (1,3) (1,5) (3,2) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_53 big),True.intro⟩
theorem cornerNode100_1637 {n : ℕ} (big : 17<n) : Win n 4 (2,7) (3,2) (2,4) := by
  exact checkMove (k:=3) big (2,7) (3,2) (2,4) (1,6) (3,2) [(1,3)]
    (by decide) (by decide) ⟨(cornerNode100_1636 big),True.intro⟩
theorem cornerNode100_1638 {n : ℕ} (big : 17<n) : Win n 6 (2,7) (4,2) (1,3) := by
  exact checkMove (k:=5) big (2,7) (4,2) (1,3) (2,7) (3,2) [(0,3),(0,4),(2,4)]
    (by decide) (by decide) ⟨(cornerNode100_1633 big),⟨(liftBudget (cornerNode100_1635 big) (by decide : 3≤5)),⟨(liftBudget (cornerNode100_1637 big) (by decide : 4≤5)),True.intro⟩⟩⟩
theorem cornerNode100_1639 {n : ℕ} (big : 17<n) : Win n 3 (1,6) (2,2) (1,4) := by
  exact checkMove (k:=2) big (1,6) (2,2) (1,4) (1,6) (3,3) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_101 big),True.intro⟩
theorem cornerNode100_1640 {n : ℕ} (big : 17<n) : Win n 4 (2,7) (2,2) (0,3) := by
  exact checkMove (k:=3) big (2,7) (2,2) (0,3) (1,6) (2,2) [(1,4)]
    (by decide) (by decide) ⟨(cornerNode100_1639 big),True.intro⟩
theorem cornerNode100_1641 {n : ℕ} (big : 17<n) : Win n 2 (2,7) (2,2) (0,5) := by
  exact checkMove (k:=1) big (2,7) (2,2) (0,5) (2,7) (1,3) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1126 big),True.intro⟩
theorem cornerNode100_1642 {n : ℕ} (big : 17<n) : Win n 3 (2,7) (2,3) (0,4) := by
  exact checkMove (k:=2) big (2,7) (2,3) (0,4) (2,7) (1,2) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_1634 big),True.intro⟩
theorem cornerNode100_1643 {n : ℕ} (big : 17<n) : Win n 1 (2,7) (1,4) (0,7) := by
  exact checkMove (k:=0) big (2,7) (1,4) (0,7) (2,7) (0,3) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1644 {n : ℕ} (big : 17<n) : Win n 2 (2,7) (2,3) (0,6) := by
  exact checkMove (k:=1) big (2,7) (2,3) (0,6) (2,7) (1,4) [(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_1643 big),True.intro⟩
theorem cornerNode100_1645 {n : ℕ} (big : 17<n) : Win n 4 (2,7) (2,2) (1,5) := by
  exact checkMove (k:=3) big (2,7) (2,2) (1,5) (2,7) (2,3) [(0,4),(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1642 big),⟨(liftBudget (cornerNode100_1644 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_1646 {n : ℕ} (big : 17<n) : Win n 5 (2,7) (4,2) (1,4) := by
  exact checkMove (k:=4) big (2,7) (4,2) (1,4) (2,7) (2,2) [(0,3),(0,5),(1,5)]
    (by decide) (by decide) ⟨(cornerNode100_1640 big),⟨(liftBudget (cornerNode100_1641 big) (by decide : 2≤4)),⟨(cornerNode100_1645 big),True.intro⟩⟩⟩
theorem cornerNode100_1647 {n : ℕ} (big : 17<n) : Win n 5 (2,7) (4,2) (3,4) := by
  exact checkMove (k:=4) big (2,7) (4,2) (3,4) (2,6) (4,2) [(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_106 big),True.intro⟩
theorem cornerNode100_1648 {n : ℕ} (big : 17<n) : Win n 8 (2,7) (4,4) (2,3) := by
  exact checkMove (k:=7) big (2,7) (4,4) (2,3) (2,7) (4,2) [(1,3),(1,4),(3,4)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1638 big) (by decide : 6≤7)),⟨(liftBudget (cornerNode100_1646 big) (by decide : 5≤7)),⟨(liftBudget (cornerNode100_1647 big) (by decide : 5≤7)),True.intro⟩⟩⟩
theorem cornerNode100_1649 {n : ℕ} (big : 17<n) : Win n 6 (1,6) (4,4) (2,0) := by
  exact checkMove (k:=5) big (1,6) (4,4) (2,0) (1,6) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1597 big),True.intro⟩
theorem cornerNode100_1650 {n : ℕ} (big : 17<n) : Win n 1 (0,2) (6,1) (1,0) := by
  exact checkMove (k:=0) big (0,2) (6,1) (1,0) (0,2) (1,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1651 {n : ℕ} (big : 17<n) : Win n 2 (1,3) (6,1) (0,0) := by
  exact checkMove (k:=1) big (1,3) (6,1) (0,0) (0,2) (6,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1650 big),True.intro⟩
theorem cornerNode100_1652 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (6,1) (1,0) := by
  simpa [Prod.swap] using (p164 big)
theorem cornerNode100_1653 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (6,1) (3,0) := by
  simpa [Prod.swap] using (p165 big)
theorem cornerNode100_1654 {n : ℕ} (big : 17<n) : Win n 2 (1,3) (6,1) (2,0) := by
  exact checkMove (k:=1) big (1,3) (6,1) (2,0) (2,2) (6,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1652 big),⟨(cornerNode100_1653 big),True.intro⟩⟩
theorem cornerNode100_1655 {n : ℕ} (big : 17<n) : Win n 3 (0,4) (6,1) (1,0) := by
  exact checkMove (k:=2) big (0,4) (6,1) (1,0) (1,3) (6,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1651 big),⟨(cornerNode100_1654 big),True.intro⟩⟩
theorem cornerNode100_1656 {n : ℕ} (big : 17<n) : Win n 2 (1,3) (6,1) (4,0) := by
  exact checkMove (k:=1) big (1,3) (6,1) (4,0) (2,2) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1653 big),True.intro⟩
theorem cornerNode100_1657 {n : ℕ} (big : 17<n) : Win n 3 (0,4) (6,1) (3,0) := by
  exact checkMove (k:=2) big (0,4) (6,1) (3,0) (1,3) (6,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1654 big),⟨(cornerNode100_1656 big),True.intro⟩⟩
theorem cornerNode100_1658 {n : ℕ} (big : 17<n) : Win n 4 (0,5) (6,1) (2,0) := by
  exact checkMove (k:=3) big (0,5) (6,1) (2,0) (0,4) (6,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1655 big),⟨(cornerNode100_1657 big),True.intro⟩⟩
theorem cornerNode100_1659 {n : ℕ} (big : 17<n) : Win n 4 (0,5) (6,1) (4,0) := by
  exact checkMove (k:=3) big (0,5) (6,1) (4,0) (0,4) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1657 big),True.intro⟩
theorem cornerNode100_1660 {n : ℕ} (big : 17<n) : Win n 5 (1,6) (6,1) (3,0) := by
  exact checkMove (k:=4) big (1,6) (6,1) (3,0) (0,5) (6,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1658 big),⟨(cornerNode100_1659 big),True.intro⟩⟩
theorem cornerNode100_1661 {n : ℕ} (big : 17<n) : Win n 6 (1,6) (1,1) (4,0) := by
  exact checkMove (k:=5) big (1,6) (1,1) (4,0) (1,6) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1660 big),True.intro⟩
theorem cornerNode100_1662 {n : ℕ} (big : 17<n) : Win n 7 (1,6) (4,4) (3,0) := by
  exact checkMove (k:=6) big (1,6) (4,4) (3,0) (1,6) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1661 big),True.intro⟩
theorem cornerNode100_1663 {n : ℕ} (big : 17<n) : Win n 6 (0,5) (4,4) (2,1) := by
  exact checkMove (k:=5) big (0,5) (4,4) (2,1) (0,5) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_36 big),⟨(cornerNode100_1566 big),⟨(cornerNode100_1569 big),True.intro⟩⟩⟩
theorem cornerNode100_1664 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (2,4) (1,0) := by
  exact checkMove (k:=0) big (1,2) (2,4) (1,0) (1,2) (6,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1665 {n : ℕ} (big : 17<n) : Win n 2 (0,3) (2,4) (0,0) := by
  exact checkMove (k:=1) big (0,3) (2,4) (0,0) (1,2) (2,4) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1664 big),True.intro⟩
theorem cornerNode100_1666 {n : ℕ} (big : 17<n) : Win n 1 (0,2) (2,4) (0,0) := by
  exact checkMove (k:=0) big (0,2) (2,4) (0,0) (0,2) (2,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1667 {n : ℕ} (big : 17<n) : Win n 2 (0,3) (2,4) (1,0) := by
  exact checkMove (k:=1) big (0,3) (2,4) (1,0) (0,2) (2,4) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_1666 big),True.intro⟩
theorem cornerNode100_1668 {n : ℕ} (big : 17<n) : Win n 3 (0,3) (2,4) (1,1) := by
  exact checkMove (k:=2) big (0,3) (2,4) (1,1) (0,3) (2,3) [(0,0),(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1617 big),⟨(cornerNode100_1619 big),True.intro⟩⟩
theorem cornerNode100_1669 {n : ℕ} (big : 17<n) : Win n 4 (0,4) (2,4) (0,1) := by
  exact checkMove (k:=3) big (0,4) (2,4) (0,1) (0,3) (2,4) [(0,0),(1,0),(1,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1665 big) (by decide : 2≤3)),⟨(liftBudget (cornerNode100_1667 big) (by decide : 2≤3)),⟨(cornerNode100_1668 big),True.intro⟩⟩⟩
theorem cornerNode100_1670 {n : ℕ} (big : 17<n) : Win n 3 (0,3) (2,4) (0,1) := by
  exact checkMove (k:=2) big (0,3) (2,4) (0,1) (0,3) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_132 big),True.intro⟩
theorem cornerNode100_1671 {n : ℕ} (big : 17<n) : Win n 4 (0,4) (2,4) (1,1) := by
  exact checkMove (k:=3) big (0,4) (2,4) (1,1) (0,3) (2,4) [(0,0),(0,1),(1,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1665 big) (by decide : 2≤3)),⟨(cornerNode100_1670 big),⟨(liftBudget (cornerNode100_1667 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_1672 {n : ℕ} (big : 17<n) : Win n 5 (0,4) (4,4) (1,2) := by
  exact checkMove (k:=4) big (0,4) (4,4) (1,2) (0,4) (2,4) [(0,1),(1,1)]
    (by decide) (by decide) ⟨(cornerNode100_1669 big),⟨(cornerNode100_1671 big),True.intro⟩⟩
theorem cornerNode100_1673 {n : ℕ} (big : 17<n) : Win n 2 (1,3) (4,1) (1,0) := by
  exact checkMove (k:=1) big (1,3) (4,1) (1,0) (1,2) (4,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1608 big),⟨(cornerNode100_1609 big),True.intro⟩⟩
theorem cornerNode100_1674 {n : ℕ} (big : 17<n) : Win n 2 (1,3) (4,1) (2,0) := by
  exact checkMove (k:=1) big (1,3) (4,1) (2,0) (0,2) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1591 big),True.intro⟩
theorem cornerNode100_1675 {n : ℕ} (big : 17<n) : Win n 4 (1,3) (4,4) (2,1) := by
  exact checkMove (k:=3) big (1,3) (4,4) (2,1) (1,3) (4,1) [(1,0),(2,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1673 big) (by decide : 2≤3)),⟨(liftBudget (cornerNode100_1674 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_1676 {n : ℕ} (big : 17<n) : Win n 3 (1,3) (4,3) (2,0) := by
  exact checkMove (k:=2) big (1,3) (4,3) (2,0) (1,3) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1673 big),True.intro⟩
theorem cornerNode100_1677 {n : ℕ} (big : 17<n) : Win n 2 (1,3) (4,3) (3,0) := by
  exact checkMove (k:=1) big (1,3) (4,3) (3,0) (2,2) (4,3) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_498 big),True.intro⟩
theorem cornerNode100_1678 {n : ℕ} (big : 17<n) : Win n 4 (1,3) (4,4) (3,1) := by
  exact checkMove (k:=3) big (1,3) (4,4) (3,1) (1,3) (4,3) [(2,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1676 big),⟨(liftBudget (cornerNode100_1677 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_1679 {n : ℕ} (big : 17<n) : Win n 5 (0,4) (4,4) (3,2) := by
  exact checkMove (k:=4) big (0,4) (4,4) (3,2) (1,3) (4,4) [(2,1),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_1675 big),⟨(cornerNode100_1678 big),True.intro⟩⟩
theorem cornerNode100_1680 {n : ℕ} (big : 17<n) : Win n 6 (0,5) (4,4) (2,3) := by
  exact checkMove (k:=5) big (0,5) (4,4) (2,3) (0,4) (4,4) [(1,2),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_1672 big),⟨(cornerNode100_1679 big),True.intro⟩⟩
theorem cornerNode100_1681 {n : ℕ} (big : 17<n) : Win n 4 (0,4) (4,4) (2,0) := by
  exact checkMove (k:=3) big (0,4) (4,4) (2,0) (0,4) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1594 big),True.intro⟩
theorem cornerNode100_1682 {n : ℕ} (big : 17<n) : Win n 4 (0,4) (4,2) (1,0) := by
  exact checkMove (k:=3) big (0,4) (4,2) (1,0) (0,4) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_14 big),True.intro⟩
theorem cornerNode100_1683 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (4,2) (1,0) := by
  exact checkMove (k:=0) big (1,2) (4,2) (1,0) (1,2) (4,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1684 {n : ℕ} (big : 17<n) : Win n 2 (1,3) (4,2) (0,0) := by
  exact checkMove (k:=1) big (1,3) (4,2) (0,0) (1,2) (4,2) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1683 big),True.intro⟩
theorem cornerNode100_1685 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (4,4) (2,0) := by
  exact checkMove (k:=0) big (1,2) (4,4) (2,0) (1,2) (4,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1686 {n : ℕ} (big : 17<n) : Win n 2 (1,3) (4,4) (1,0) := by
  exact checkMove (k:=1) big (1,3) (4,4) (1,0) (1,2) (4,4) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1685 big),True.intro⟩
theorem cornerNode100_1687 {n : ℕ} (big : 17<n) : Win n 3 (1,3) (4,2) (0,1) := by
  exact checkMove (k:=2) big (1,3) (4,2) (0,1) (1,3) (4,4) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1686 big),True.intro⟩
theorem cornerNode100_1688 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (4,2) (0,0) := by
  exact checkMove (k:=0) big (1,2) (4,2) (0,0) (1,2) (2,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1689 {n : ℕ} (big : 17<n) : Win n 2 (1,3) (4,2) (1,0) := by
  exact checkMove (k:=1) big (1,3) (4,2) (1,0) (1,2) (4,2) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_1688 big),True.intro⟩
theorem cornerNode100_1690 {n : ℕ} (big : 17<n) : Win n 3 (1,3) (4,2) (2,1) := by
  exact checkMove (k:=2) big (1,3) (4,2) (2,1) (1,3) (4,1) [(1,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1673 big),⟨(cornerNode100_1674 big),True.intro⟩⟩
theorem cornerNode100_1691 {n : ℕ} (big : 17<n) : Win n 4 (0,4) (4,2) (1,1) := by
  exact checkMove (k:=3) big (0,4) (4,2) (1,1) (1,3) (4,2) [(0,0),(0,1),(1,0),(2,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1684 big) (by decide : 2≤3)),⟨(cornerNode100_1687 big),⟨(liftBudget (cornerNode100_1689 big) (by decide : 2≤3)),⟨(cornerNode100_1690 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1692 {n : ℕ} (big : 17<n) : Win n 4 (0,4) (4,2) (3,0) := by
  exact checkMove (k:=3) big (0,4) (4,2) (3,0) (0,4) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_817 big),True.intro⟩
theorem cornerNode100_1693 {n : ℕ} (big : 17<n) : Win n 5 (0,4) (4,4) (2,1) := by
  exact checkMove (k:=4) big (0,4) (4,4) (2,1) (0,4) (4,2) [(1,0),(1,1),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1682 big),⟨(cornerNode100_1691 big),⟨(cornerNode100_1692 big),True.intro⟩⟩⟩
theorem cornerNode100_1694 {n : ℕ} (big : 17<n) : Win n 4 (0,4) (1,1) (4,0) := by
  exact checkMove (k:=3) big (0,4) (1,1) (4,0) (0,4) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1657 big),True.intro⟩
theorem cornerNode100_1695 {n : ℕ} (big : 17<n) : Win n 5 (0,4) (4,4) (3,0) := by
  exact checkMove (k:=4) big (0,4) (4,4) (3,0) (0,4) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1694 big),True.intro⟩
theorem cornerNode100_1696 {n : ℕ} (big : 17<n) : Win n 6 (0,5) (4,4) (3,1) := by
  exact checkMove (k:=5) big (0,5) (4,4) (3,1) (0,4) (4,4) [(2,0),(2,1),(3,0),(3,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1681 big) (by decide : 4≤5)),⟨(cornerNode100_1693 big),⟨(cornerNode100_1695 big),⟨(cornerNode100_1679 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1697 {n : ℕ} (big : 17<n) : Win n 7 (1,6) (4,4) (3,2) := by
  exact checkMove (k:=6) big (1,6) (4,4) (3,2) (0,5) (4,4) [(2,1),(2,3),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_1663 big),⟨(cornerNode100_1680 big),⟨(cornerNode100_1696 big),True.intro⟩⟩⟩
theorem cornerNode100_1698 {n : ℕ} (big : 17<n) : Win n 8 (2,7) (4,4) (3,1) := by
  exact checkMove (k:=7) big (2,7) (4,4) (3,1) (1,6) (4,4) [(2,0),(2,1),(3,0),(3,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1649 big) (by decide : 6≤7)),⟨(cornerNode100_1589 big),⟨(cornerNode100_1662 big),⟨(cornerNode100_1697 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1699 {n : ℕ} (big : 17<n) : Win n 9 (2,7) (2,6) (3,2) := by
  exact checkMove (k:=8) big (2,7) (2,6) (3,2) (2,7) (4,4) [(2,1),(2,3),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_1573 big),⟨(cornerNode100_1648 big),⟨(cornerNode100_1698 big),True.intro⟩⟩⟩
theorem cornerNode100_1700 {n : ℕ} (big : 17<n) : Win n 5 (2,7) (2,1) (1,3) := by
  exact checkMove (k:=4) big (2,7) (2,1) (1,3) (2,6) (2,1) [(0,2),(0,4),(1,4)]
    (by decide) (by decide) ⟨(cornerNode100_824 big),⟨(liftBudget (cornerNode100_825 big) (by decide : 2≤4)),⟨(cornerNode100_829 big),True.intro⟩⟩⟩
theorem cornerNode100_1701 {n : ℕ} (big : 17<n) : Win n 6 (2,7) (3,1) (0,2) := by
  exact checkMove (k:=5) big (2,7) (3,1) (0,2) (2,7) (2,1) [(1,3)]
    (by decide) (by decide) ⟨(cornerNode100_1700 big),True.intro⟩
theorem cornerNode100_1702 {n : ℕ} (big : 17<n) : Win n 2 (1,6) (1,1) (0,3) := by
  exact checkMove (k:=1) big (1,6) (1,1) (0,3) (2,5) (1,1) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_18 big),True.intro⟩
theorem cornerNode100_1703 {n : ℕ} (big : 17<n) : Win n 3 (2,7) (1,1) (0,4) := by
  exact checkMove (k:=2) big (2,7) (1,1) (0,4) (1,6) (1,1) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_1702 big),True.intro⟩
theorem cornerNode100_1704 {n : ℕ} (big : 17<n) : Win n 4 (2,7) (3,1) (0,3) := by
  exact checkMove (k:=3) big (2,7) (3,1) (0,3) (2,7) (1,1) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_1703 big),True.intro⟩
theorem cornerNode100_1705 {n : ℕ} (big : 17<n) : Win n 3 (1,6) (3,1) (1,4) := by
  exact checkMove (k:=2) big (1,6) (3,1) (1,4) (1,6) (3,3) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_101 big),True.intro⟩
theorem cornerNode100_1706 {n : ℕ} (big : 17<n) : Win n 4 (1,6) (3,1) (2,4) := by
  exact checkMove (k:=3) big (1,6) (3,1) (2,4) (1,6) (3,2) [(1,3)]
    (by decide) (by decide) ⟨(cornerNode100_1636 big),True.intro⟩
theorem cornerNode100_1707 {n : ℕ} (big : 17<n) : Win n 6 (2,7) (3,1) (2,3) := by
  exact checkMove (k:=5) big (2,7) (3,1) (2,3) (1,6) (3,1) [(1,2),(1,4),(2,4)]
    (by decide) (by decide) ⟨(cornerNode100_57 big),⟨(liftBudget (cornerNode100_1705 big) (by decide : 3≤5)),⟨(liftBudget (cornerNode100_1706 big) (by decide : 4≤5)),True.intro⟩⟩⟩
theorem cornerNode100_1708 {n : ℕ} (big : 17<n) : Win n 7 (2,7) (4,1) (1,2) := by
  exact checkMove (k:=6) big (2,7) (4,1) (1,2) (2,7) (3,1) [(0,2),(0,3),(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_1701 big),⟨(liftBudget (cornerNode100_1704 big) (by decide : 4≤6)),⟨(cornerNode100_1707 big),True.intro⟩⟩⟩
theorem cornerNode100_1709 {n : ℕ} (big : 17<n) : Win n 7 (2,7) (4,1) (1,3) := by
  exact checkMove (k:=6) big (2,7) (4,1) (1,3) (2,7) (3,2) [(0,3),(0,4),(2,4)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1633 big) (by decide : 5≤6)),⟨(liftBudget (cornerNode100_1635 big) (by decide : 3≤6)),⟨(liftBudget (cornerNode100_1637 big) (by decide : 4≤6)),True.intro⟩⟩⟩
theorem cornerNode100_1710 {n : ℕ} (big : 17<n) : Win n 2 (1,4) (4,1) (0,2) := by
  exact checkMove (k:=1) big (1,4) (4,1) (0,2) (2,3) (4,1) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_165 big),True.intro⟩
theorem cornerNode100_1711 {n : ℕ} (big : 17<n) : Win n 4 (1,4) (4,1) (2,2) := by
  exact checkMove (k:=3) big (1,4) (4,1) (2,2) (1,4) (3,0) [(1,1)]
    (by decide) (by decide) ⟨(cornerNode100_844 big),True.intro⟩
theorem cornerNode100_1712 {n : ℕ} (big : 17<n) : Win n 5 (1,5) (4,1) (1,2) := by
  exact checkMove (k:=4) big (1,5) (4,1) (1,2) (1,4) (4,1) [(0,2),(2,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1710 big) (by decide : 2≤4)),⟨(cornerNode100_1711 big),True.intro⟩⟩
theorem cornerNode100_1713 {n : ℕ} (big : 17<n) : Win n 3 (1,5) (4,1) (1,3) := by
  exact checkMove (k:=2) big (1,5) (4,1) (1,3) (1,5) (3,2) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_53 big),True.intro⟩
theorem cornerNode100_1714 {n : ℕ} (big : 17<n) : Win n 5 (1,5) (4,1) (3,3) := by
  exact checkMove (k:=4) big (1,5) (4,1) (3,3) (2,5) (4,1) [(2,2)]
    (by decide) (by decide) ⟨(cornerNode100_832 big),True.intro⟩
theorem cornerNode100_1715 {n : ℕ} (big : 17<n) : Win n 6 (1,6) (4,1) (2,2) := by
  exact checkMove (k:=5) big (1,6) (4,1) (2,2) (1,5) (4,1) [(1,2),(1,3),(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_1712 big),⟨(liftBudget (cornerNode100_1713 big) (by decide : 3≤5)),⟨(cornerNode100_1714 big),True.intro⟩⟩⟩
theorem cornerNode100_1716 {n : ℕ} (big : 17<n) : Win n 4 (1,6) (4,1) (2,4) := by
  exact checkMove (k:=3) big (1,6) (4,1) (2,4) (1,6) (3,2) [(1,3)]
    (by decide) (by decide) ⟨(cornerNode100_1636 big),True.intro⟩
theorem cornerNode100_1717 {n : ℕ} (big : 17<n) : Win n 4 (2,6) (4,1) (2,4) := by
  exact checkMove (k:=3) big (2,6) (4,1) (2,4) (2,6) (3,2) [(1,3)]
    (by decide) (by decide) ⟨(cornerNode100_876 big),True.intro⟩
theorem cornerNode100_1718 {n : ℕ} (big : 17<n) : Win n 6 (1,6) (4,1) (3,4) := by
  exact checkMove (k:=5) big (1,6) (4,1) (3,4) (2,6) (4,1) [(2,4),(3,3)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1717 big) (by decide : 4≤5)),⟨(cornerNode100_833 big),True.intro⟩⟩
theorem cornerNode100_1719 {n : ℕ} (big : 17<n) : Win n 7 (2,7) (4,1) (3,3) := by
  exact checkMove (k:=6) big (2,7) (4,1) (3,3) (1,6) (4,1) [(2,2),(2,4),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_1715 big),⟨(liftBudget (cornerNode100_1716 big) (by decide : 4≤6)),⟨(cornerNode100_1718 big),True.intro⟩⟩⟩
theorem cornerNode100_1720 {n : ℕ} (big : 17<n) : Win n 8 (2,7) (4,6) (2,2) := by
  exact checkMove (k:=7) big (2,7) (4,6) (2,2) (2,7) (4,1) [(1,2),(1,3),(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_1708 big),⟨(cornerNode100_1709 big),⟨(cornerNode100_1719 big),True.intro⟩⟩⟩
theorem cornerNode100_1721 {n : ℕ} (big : 17<n) : Win n 7 (2,7) (4,6) (2,3) := by
  exact checkMove (k:=6) big (2,7) (4,6) (2,3) (2,7) (4,2) [(1,3),(1,4),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_1638 big),⟨(liftBudget (cornerNode100_1646 big) (by decide : 5≤6)),⟨(liftBudget (cornerNode100_1647 big) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem cornerNode100_1722 {n : ℕ} (big : 17<n) : Win n 6 (1,6) (4,2) (1,0) := by
  exact checkMove (k:=5) big (1,6) (4,2) (1,0) (1,6) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_16 big),True.intro⟩
theorem cornerNode100_1723 {n : ℕ} (big : 17<n) : Win n 4 (0,5) (2,0) (0,1) := by
  exact checkMove (k:=3) big (0,5) (2,0) (0,1) (1,4) (2,0) [(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_858 big),True.intro⟩
theorem cornerNode100_1724 {n : ℕ} (big : 17<n) : Win n 5 (0,5) (4,2) (0,0) := by
  exact checkMove (k:=4) big (0,5) (4,2) (0,0) (0,5) (2,0) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_1723 big),True.intro⟩
theorem cornerNode100_1725 {n : ℕ} (big : 17<n) : Win n 2 (0,3) (1,5) (0,0) := by
  exact checkMove (k:=1) big (0,3) (1,5) (0,0) (1,2) (1,5) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_350 big),True.intro⟩
theorem cornerNode100_1726 {n : ℕ} (big : 17<n) : Win n 3 (0,4) (1,5) (0,1) := by
  exact checkMove (k:=2) big (0,4) (1,5) (0,1) (0,3) (1,5) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_1725 big),True.intro⟩
theorem cornerNode100_1727 {n : ℕ} (big : 17<n) : Win n 4 (0,5) (1,5) (0,0) := by
  exact checkMove (k:=3) big (0,5) (1,5) (0,0) (0,4) (1,5) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_1726 big),True.intro⟩
theorem cornerNode100_1728 {n : ℕ} (big : 17<n) : Win n 4 (0,5) (1,5) (0,2) := by
  exact checkMove (k:=3) big (0,5) (1,5) (0,2) (0,4) (1,5) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_1726 big),True.intro⟩
theorem cornerNode100_1729 {n : ℕ} (big : 17<n) : Win n 5 (0,5) (4,2) (0,1) := by
  exact checkMove (k:=4) big (0,5) (4,2) (0,1) (0,5) (1,5) [(0,0),(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_1727 big),⟨(cornerNode100_1728 big),True.intro⟩⟩
theorem cornerNode100_1730 {n : ℕ} (big : 17<n) : Win n 5 (0,5) (4,2) (1,0) := by
  exact checkMove (k:=4) big (0,5) (4,2) (1,0) (0,5) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_35 big),True.intro⟩
theorem cornerNode100_1731 {n : ℕ} (big : 17<n) : Win n 5 (0,5) (4,2) (2,1) := by
  exact checkMove (k:=4) big (0,5) (4,2) (2,1) (0,4) (4,2) [(1,0),(1,1),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1682 big),⟨(cornerNode100_1691 big),⟨(cornerNode100_1692 big),True.intro⟩⟩⟩
theorem cornerNode100_1732 {n : ℕ} (big : 17<n) : Win n 6 (1,6) (4,2) (1,1) := by
  exact checkMove (k:=5) big (1,6) (4,2) (1,1) (0,5) (4,2) [(0,0),(0,1),(1,0),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_1724 big),⟨(cornerNode100_1729 big),⟨(cornerNode100_1730 big),⟨(cornerNode100_1731 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1733 {n : ℕ} (big : 17<n) : Win n 6 (1,6) (4,2) (3,0) := by
  exact checkMove (k:=5) big (1,6) (4,2) (3,0) (0,5) (4,2) [(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_1731 big),True.intro⟩
theorem cornerNode100_1734 {n : ℕ} (big : 17<n) : Win n 7 (1,6) (4,6) (2,1) := by
  exact checkMove (k:=6) big (1,6) (4,6) (2,1) (1,6) (4,2) [(1,0),(1,1),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1722 big),⟨(cornerNode100_1732 big),⟨(cornerNode100_1733 big),True.intro⟩⟩⟩
theorem cornerNode100_1735 {n : ℕ} (big : 17<n) : Win n 6 (1,6) (4,6) (2,2) := by
  exact checkMove (k:=5) big (1,6) (4,6) (2,2) (1,6) (4,1) [(1,2),(1,3),(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_1599 big),⟨(cornerNode100_1605 big),⟨(cornerNode100_1606 big),True.intro⟩⟩⟩
theorem cornerNode100_1736 {n : ℕ} (big : 17<n) : Win n 6 (1,6) (4,6) (2,3) := by
  exact checkMove (k:=5) big (1,6) (4,6) (2,3) (1,6) (4,2) [(1,3),(1,4),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_99 big),⟨(liftBudget (cornerNode100_102 big) (by decide : 3≤5)),⟨(cornerNode100_107 big),True.intro⟩⟩⟩
theorem cornerNode100_1737 {n : ℕ} (big : 17<n) : Win n 7 (1,6) (4,6) (3,1) := by
  exact checkMove (k:=6) big (1,6) (4,6) (3,1) (1,6) (4,3) [(2,0),(2,2),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1598 big),⟨(cornerNode100_1607 big),⟨(cornerNode100_1628 big),True.intro⟩⟩⟩
theorem cornerNode100_1738 {n : ℕ} (big : 17<n) : Win n 7 (1,6) (4,6) (3,3) := by
  exact checkMove (k:=6) big (1,6) (4,6) (3,3) (1,6) (4,1) [(2,2),(2,4),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_1715 big),⟨(liftBudget (cornerNode100_1716 big) (by decide : 4≤6)),⟨(cornerNode100_1718 big),True.intro⟩⟩⟩
theorem cornerNode100_1739 {n : ℕ} (big : 17<n) : Win n 8 (2,7) (4,6) (3,2) := by
  exact checkMove (k:=7) big (2,7) (4,6) (3,2) (1,6) (4,6) [(2,1),(2,2),(2,3),(3,1),(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_1734 big),⟨(liftBudget (cornerNode100_1735 big) (by decide : 6≤7)),⟨(liftBudget (cornerNode100_1736 big) (by decide : 6≤7)),⟨(cornerNode100_1737 big),⟨(cornerNode100_1738 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_1740 {n : ℕ} (big : 17<n) : Win n 8 (2,7) (4,6) (3,4) := by
  exact checkMove (k:=7) big (2,7) (4,6) (3,4) (1,6) (4,6) [(2,3),(3,3)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1736 big) (by decide : 6≤7)),⟨(cornerNode100_1738 big),True.intro⟩⟩
theorem cornerNode100_1741 {n : ℕ} (big : 17<n) : Win n 9 (2,7) (2,6) (3,3) := by
  exact checkMove (k:=8) big (2,7) (2,6) (3,3) (2,7) (4,6) [(2,2),(2,3),(3,2),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_1720 big),⟨(liftBudget (cornerNode100_1721 big) (by decide : 7≤8)),⟨(cornerNode100_1739 big),⟨(cornerNode100_1740 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1742 {n : ℕ} (big : 17<n) : Win n 2 (2,7) (3,4) (0,5) := by
  exact checkMove (k:=1) big (2,7) (3,4) (0,5) (2,6) (3,4) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1011 big),True.intro⟩
theorem cornerNode100_1743 {n : ℕ} (big : 17<n) : Win n 1 (2,7) (3,4) (0,6) := by
  exact checkMove (k:=0) big (2,7) (3,4) (0,6) (2,7) (0,4) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1744 {n : ℕ} (big : 17<n) : Win n 3 (2,7) (4,4) (1,5) := by
  exact checkMove (k:=2) big (2,7) (4,4) (1,5) (2,7) (3,4) [(0,5),(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1742 big),⟨(liftBudget (cornerNode100_1743 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_1745 {n : ℕ} (big : 17<n) : Win n 4 (2,7) (4,6) (2,5) := by
  exact checkMove (k:=3) big (2,7) (4,6) (2,5) (2,7) (4,4) [(1,5)]
    (by decide) (by decide) ⟨(cornerNode100_1744 big),True.intro⟩
theorem cornerNode100_1746 {n : ℕ} (big : 17<n) : Win n 6 (2,7) (4,1) (2,2) := by
  exact checkMove (k:=5) big (2,7) (4,1) (2,2) (1,6) (4,1) [(1,2),(1,3),(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_1599 big),⟨(cornerNode100_1605 big),⟨(cornerNode100_1606 big),True.intro⟩⟩⟩
theorem cornerNode100_1747 {n : ℕ} (big : 17<n) : Win n 5 (2,6) (4,1) (3,4) := by
  exact checkMove (k:=4) big (2,6) (4,1) (3,4) (2,6) (4,2) [(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_106 big),True.intro⟩
theorem cornerNode100_1748 {n : ℕ} (big : 17<n) : Win n 6 (2,7) (4,1) (2,4) := by
  exact checkMove (k:=5) big (2,7) (4,1) (2,4) (2,6) (4,1) [(1,3),(3,3),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_830 big),⟨(cornerNode100_833 big),⟨(cornerNode100_1747 big),True.intro⟩⟩⟩

#print axioms cornerNode100_1748
end OMA.S_oeis_a225551.SolUpper100
