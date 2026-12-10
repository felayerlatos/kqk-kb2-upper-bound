import SolRing
import U100CornerPart00
import U100CornerPart01
import U100CornerPart02
import U100CornerPart03
import U100CornerPart04
import U100CornerPart05
import U100CornerPart06
import U100Track

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolHandoff.RingCert
set_option maxHeartbeats 3000000
set_option linter.unnecessarySeqFocus false

theorem cornerNode100_1749 {n : ℕ} (big : 17<n) : Win n 6 (2,7) (4,1) (3,4) := by
  exact checkMove (k:=5) big (2,7) (4,1) (3,4) (2,6) (4,1) [(2,4),(3,3)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1717 big) (by decide : 4≤5)),⟨(cornerNode100_833 big),True.intro⟩⟩
theorem cornerNode100_1750 {n : ℕ} (big : 17<n) : Win n 7 (2,7) (4,6) (3,3) := by
  exact checkMove (k:=6) big (2,7) (4,6) (3,3) (2,7) (4,1) [(2,2),(2,4),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_1746 big),⟨(cornerNode100_1748 big),⟨(cornerNode100_1749 big),True.intro⟩⟩⟩
theorem cornerNode100_1751 {n : ℕ} (big : 17<n) : Win n 8 (2,7) (2,6) (3,4) := by
  exact checkMove (k:=7) big (2,7) (2,6) (3,4) (2,7) (4,6) [(2,3),(2,5),(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_1721 big),⟨(liftBudget (cornerNode100_1745 big) (by decide : 4≤7)),⟨(cornerNode100_1750 big),True.intro⟩⟩⟩
theorem cornerNode100_1752 {n : ℕ} (big : 17<n) : Win n 5 (2,6) (7,1) (1,0) := by
  exact checkMove (k:=4) big (2,6) (7,1) (1,0) (1,5) (7,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1539 big),⟨(cornerNode100_1543 big),True.intro⟩⟩
theorem cornerNode100_1753 {n : ℕ} (big : 17<n) : Win n 5 (2,6) (7,1) (3,0) := by
  exact checkMove (k:=4) big (2,6) (7,1) (3,0) (1,5) (7,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1543 big),⟨(cornerNode100_1546 big),True.intro⟩⟩
theorem cornerNode100_1754 {n : ℕ} (big : 17<n) : Win n 6 (3,7) (7,1) (2,0) := by
  exact checkMove (k:=5) big (3,7) (7,1) (2,0) (2,6) (7,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1752 big),⟨(cornerNode100_1753 big),True.intro⟩⟩
theorem cornerNode100_1755 {n : ℕ} (big : 17<n) : Win n 5 (2,6) (7,1) (5,0) := by
  exact checkMove (k:=4) big (2,6) (7,1) (5,0) (1,5) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1546 big),True.intro⟩
theorem cornerNode100_1756 {n : ℕ} (big : 17<n) : Win n 6 (3,7) (7,1) (4,0) := by
  exact checkMove (k:=5) big (3,7) (7,1) (4,0) (2,6) (7,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1753 big),⟨(cornerNode100_1755 big),True.intro⟩⟩
theorem cornerNode100_1757 {n : ℕ} (big : 17<n) : Win n 7 (3,7) (2,6) (3,0) := by
  exact checkMove (k:=6) big (3,7) (2,6) (3,0) (3,7) (7,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1754 big),⟨(cornerNode100_1756 big),True.intro⟩⟩
theorem cornerNode100_1758 {n : ℕ} (big : 17<n) : Win n 5 (2,6) (3,1) (1,0) := by
  exact checkMove (k:=4) big (2,6) (3,1) (1,0) (1,5) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_123 big),True.intro⟩
theorem cornerNode100_1759 {n : ℕ} (big : 17<n) : Win n 6 (3,7) (3,1) (0,0) := by
  exact checkMove (k:=5) big (3,7) (3,1) (0,0) (2,6) (3,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1758 big),True.intro⟩
theorem cornerNode100_1760 {n : ℕ} (big : 17<n) : Win n 7 (3,7) (4,1) (1,0) := by
  exact checkMove (k:=6) big (3,7) (4,1) (1,0) (3,7) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_1759 big),True.intro⟩
theorem cornerNode100_1761 {n : ℕ} (big : 17<n) : Win n 8 (3,7) (4,4) (2,0) := by
  exact checkMove (k:=7) big (3,7) (4,4) (2,0) (3,7) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1760 big),True.intro⟩
theorem cornerNode100_1762 {n : ℕ} (big : 17<n) : Win n 7 (3,7) (3,3) (1,0) := by
  exact checkMove (k:=6) big (3,7) (3,3) (1,0) (3,7) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_1759 big),True.intro⟩
theorem cornerNode100_1763 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (1,3) (0,1) := by
  exact checkMove (k:=3) big (1,5) (1,3) (0,1) (1,4) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_1556 big),True.intro⟩
theorem cornerNode100_1764 {n : ℕ} (big : 17<n) : Win n 5 (2,6) (1,3) (0,0) := by
  exact checkMove (k:=4) big (2,6) (1,3) (0,0) (1,5) (1,3) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_1763 big),True.intro⟩
theorem cornerNode100_1765 {n : ℕ} (big : 17<n) : Win n 6 (2,6) (3,3) (0,1) := by
  exact checkMove (k:=5) big (2,6) (3,3) (0,1) (2,6) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_1764 big),True.intro⟩
theorem cornerNode100_1766 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (1,3) (0,0) := by
  exact checkMove (k:=3) big (1,5) (1,3) (0,0) (0,4) (1,3) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_1560 big),True.intro⟩
theorem cornerNode100_1767 {n : ℕ} (big : 17<n) : Win n 5 (1,5) (3,3) (0,1) := by
  exact checkMove (k:=4) big (1,5) (3,3) (0,1) (1,5) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_1766 big),True.intro⟩
theorem cornerNode100_1768 {n : ℕ} (big : 17<n) : Win n 5 (1,5) (3,3) (1,2) := by
  exact checkMove (k:=4) big (1,5) (3,3) (1,2) (0,4) (3,3) [(0,1),(0,2),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_1563 big),⟨(cornerNode100_1564 big),⟨(cornerNode100_1565 big),True.intro⟩⟩⟩
theorem cornerNode100_1769 {n : ℕ} (big : 17<n) : Win n 6 (2,6) (3,3) (0,2) := by
  exact checkMove (k:=5) big (2,6) (3,3) (0,2) (1,5) (3,3) [(0,1),(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_1767 big),⟨(cornerNode100_1768 big),True.intro⟩⟩
theorem cornerNode100_1770 {n : ℕ} (big : 17<n) : Win n 5 (1,5) (3,3) (2,0) := by
  exact checkMove (k:=4) big (1,5) (3,3) (2,0) (0,4) (3,3) [(1,0),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_1568 big),⟨(cornerNode100_1565 big),True.intro⟩⟩
theorem cornerNode100_1771 {n : ℕ} (big : 17<n) : Win n 6 (2,6) (3,3) (2,1) := by
  exact checkMove (k:=5) big (2,6) (3,3) (2,1) (1,5) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_124 big),⟨(cornerNode100_1768 big),⟨(cornerNode100_1770 big),True.intro⟩⟩⟩
theorem cornerNode100_1772 {n : ℕ} (big : 17<n) : Win n 7 (3,7) (3,3) (1,2) := by
  exact checkMove (k:=6) big (3,7) (3,3) (1,2) (2,6) (3,3) [(0,1),(0,2),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_1765 big),⟨(cornerNode100_1769 big),⟨(cornerNode100_1771 big),True.intro⟩⟩⟩
theorem cornerNode100_1773 {n : ℕ} (big : 17<n) : Win n 7 (3,7) (3,3) (2,0) := by
  exact checkMove (k:=6) big (3,7) (3,3) (2,0) (2,6) (3,3) [(1,0),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_116 big),⟨(cornerNode100_1771 big),True.intro⟩⟩
theorem cornerNode100_1774 {n : ℕ} (big : 17<n) : Win n 8 (3,7) (4,4) (2,1) := by
  exact checkMove (k:=7) big (3,7) (4,4) (2,1) (3,7) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1762 big),⟨(cornerNode100_1772 big),⟨(cornerNode100_1773 big),True.intro⟩⟩⟩
theorem cornerNode100_1775 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (6,1) (1,0) := by
  exact checkMove (k:=3) big (1,5) (6,1) (1,0) (1,4) (6,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1577 big),⟨(cornerNode100_1580 big),True.intro⟩⟩
theorem cornerNode100_1776 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (6,1) (3,0) := by
  exact checkMove (k:=3) big (1,5) (6,1) (3,0) (1,4) (6,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1580 big),⟨(cornerNode100_1582 big),True.intro⟩⟩
theorem cornerNode100_1777 {n : ℕ} (big : 17<n) : Win n 5 (2,6) (6,1) (2,0) := by
  exact checkMove (k:=4) big (2,6) (6,1) (2,0) (1,5) (6,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1775 big),⟨(cornerNode100_1776 big),True.intro⟩⟩
theorem cornerNode100_1778 {n : ℕ} (big : 17<n) : Win n 5 (2,6) (6,1) (4,0) := by
  exact checkMove (k:=4) big (2,6) (6,1) (4,0) (1,5) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1776 big),True.intro⟩
theorem cornerNode100_1779 {n : ℕ} (big : 17<n) : Win n 6 (3,7) (6,1) (3,0) := by
  exact checkMove (k:=5) big (3,7) (6,1) (3,0) (2,6) (6,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1777 big),⟨(cornerNode100_1778 big),True.intro⟩⟩
theorem cornerNode100_1780 {n : ℕ} (big : 17<n) : Win n 7 (3,7) (1,1) (4,0) := by
  exact checkMove (k:=6) big (3,7) (1,1) (4,0) (3,7) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1779 big),True.intro⟩
theorem cornerNode100_1781 {n : ℕ} (big : 17<n) : Win n 8 (3,7) (4,4) (3,0) := by
  exact checkMove (k:=7) big (3,7) (4,4) (3,0) (3,7) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1780 big),True.intro⟩
theorem cornerNode100_1782 {n : ℕ} (big : 17<n) : Win n 7 (2,6) (4,4) (2,1) := by
  exact checkMove (k:=6) big (2,6) (4,4) (2,1) (2,6) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_116 big),⟨(cornerNode100_122 big),⟨(cornerNode100_126 big),True.intro⟩⟩⟩
theorem cornerNode100_1783 {n : ℕ} (big : 17<n) : Win n 6 (2,6) (4,4) (2,3) := by
  exact checkMove (k:=5) big (2,6) (4,4) (2,3) (2,6) (4,2) [(1,3),(1,4),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_216 big),⟨(liftBudget (cornerNode100_219 big) (by decide : 3≤5)),⟨(cornerNode100_221 big),True.intro⟩⟩⟩
theorem cornerNode100_1784 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (4,1) (0,0) := by
  exact checkMove (k:=3) big (1,5) (4,1) (0,0) (0,4) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1594 big),True.intro⟩
theorem cornerNode100_1785 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (4,1) (2,0) := by
  exact checkMove (k:=3) big (1,5) (4,1) (2,0) (0,4) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1594 big),True.intro⟩
theorem cornerNode100_1786 {n : ℕ} (big : 17<n) : Win n 5 (2,6) (4,1) (1,0) := by
  exact checkMove (k:=4) big (2,6) (4,1) (1,0) (1,5) (4,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1784 big),⟨(cornerNode100_1785 big),True.intro⟩⟩
theorem cornerNode100_1787 {n : ℕ} (big : 17<n) : Win n 6 (2,6) (4,3) (2,0) := by
  exact checkMove (k:=5) big (2,6) (4,3) (2,0) (2,6) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1786 big),True.intro⟩
theorem cornerNode100_1788 {n : ℕ} (big : 17<n) : Win n 6 (2,6) (4,3) (2,2) := by
  exact checkMove (k:=5) big (2,6) (4,3) (2,2) (2,6) (4,1) [(1,2),(1,3),(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_822 big),⟨(cornerNode100_830 big),⟨(cornerNode100_833 big),True.intro⟩⟩⟩
theorem cornerNode100_1789 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (4,1) (1,0) := by
  exact checkMove (k:=3) big (1,5) (4,1) (1,0) (0,4) (4,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1611 big),⟨(cornerNode100_1612 big),True.intro⟩⟩
theorem cornerNode100_1790 {n : ℕ} (big : 17<n) : Win n 5 (1,5) (4,3) (2,0) := by
  exact checkMove (k:=4) big (1,5) (4,3) (2,0) (1,5) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1789 big),True.intro⟩
theorem cornerNode100_1791 {n : ℕ} (big : 17<n) : Win n 5 (1,5) (4,3) (3,1) := by
  exact checkMove (k:=4) big (1,5) (4,3) (3,1) (0,4) (4,3) [(2,0),(2,2),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1615 big),⟨(cornerNode100_1624 big),⟨(cornerNode100_1626 big),True.intro⟩⟩⟩
theorem cornerNode100_1792 {n : ℕ} (big : 17<n) : Win n 6 (2,6) (4,3) (3,0) := by
  exact checkMove (k:=5) big (2,6) (4,3) (3,0) (1,5) (4,3) [(2,0),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_1790 big),⟨(cornerNode100_1791 big),True.intro⟩⟩
theorem cornerNode100_1793 {n : ℕ} (big : 17<n) : Win n 7 (2,6) (4,4) (3,1) := by
  exact checkMove (k:=6) big (2,6) (4,4) (3,1) (2,6) (4,3) [(2,0),(2,2),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1787 big),⟨(cornerNode100_1788 big),⟨(cornerNode100_1792 big),True.intro⟩⟩⟩
theorem cornerNode100_1794 {n : ℕ} (big : 17<n) : Win n 8 (3,7) (4,4) (3,2) := by
  exact checkMove (k:=7) big (3,7) (4,4) (3,2) (2,6) (4,4) [(2,1),(2,3),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_1782 big),⟨(liftBudget (cornerNode100_1783 big) (by decide : 6≤7)),⟨(cornerNode100_1793 big),True.intro⟩⟩⟩
theorem cornerNode100_1795 {n : ℕ} (big : 17<n) : Win n 9 (3,7) (2,6) (3,1) := by
  exact checkMove (k:=8) big (3,7) (2,6) (3,1) (3,7) (4,4) [(2,0),(2,1),(3,0),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_1761 big),⟨(cornerNode100_1774 big),⟨(cornerNode100_1781 big),⟨(cornerNode100_1794 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1796 {n : ℕ} (big : 17<n) : Win n 4 (3,7) (2,2) (1,4) := by
  exact checkMove (k:=3) big (3,7) (2,2) (1,4) (2,6) (2,2) [(0,3),(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_826 big),⟨(liftBudget (cornerNode100_828 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_1797 {n : ℕ} (big : 17<n) : Win n 5 (3,7) (3,2) (0,3) := by
  exact checkMove (k:=4) big (3,7) (3,2) (0,3) (3,7) (2,2) [(1,4)]
    (by decide) (by decide) ⟨(cornerNode100_1796 big),True.intro⟩
theorem cornerNode100_1798 {n : ℕ} (big : 17<n) : Win n 2 (3,7) (1,4) (0,7) := by
  simpa [Prod.swap] using (p1211 big)
theorem cornerNode100_1799 {n : ℕ} (big : 17<n) : Win n 3 (3,7) (1,3) (0,6) := by
  simpa [Prod.swap] using (liftBudget (swapWin (p1138 big)) (by decide : 2≤3))
theorem cornerNode100_1800 {n : ℕ} (big : 17<n) : Win n 4 (3,7) (1,2) (0,5) := by
  exact checkMove (k:=3) big (3,7) (1,2) (0,5) (3,7) (1,3) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1799 big),True.intro⟩
theorem cornerNode100_1801 {n : ℕ} (big : 17<n) : Win n 5 (3,7) (3,2) (0,4) := by
  exact checkMove (k:=4) big (3,7) (3,2) (0,4) (3,7) (1,2) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_1800 big),True.intro⟩
theorem cornerNode100_1802 {n : ℕ} (big : 17<n) : Win n 4 (3,7) (3,2) (2,4) := by
  exact checkMove (k:=3) big (3,7) (3,2) (2,4) (2,6) (3,2) [(1,3)]
    (by decide) (by decide) ⟨(cornerNode100_876 big),True.intro⟩
theorem cornerNode100_1803 {n : ℕ} (big : 17<n) : Win n 6 (3,7) (4,2) (1,3) := by
  exact checkMove (k:=5) big (3,7) (4,2) (1,3) (3,7) (3,2) [(0,3),(0,4),(2,4)]
    (by decide) (by decide) ⟨(cornerNode100_1797 big),⟨(cornerNode100_1801 big),⟨(liftBudget (cornerNode100_1802 big) (by decide : 4≤5)),True.intro⟩⟩⟩
theorem cornerNode100_1804 {n : ℕ} (big : 17<n) : Win n 4 (3,7) (2,3) (1,5) := by
  exact checkMove (k:=3) big (3,7) (2,3) (1,5) (2,7) (2,3) [(0,4),(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1642 big),⟨(liftBudget (cornerNode100_1644 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_1805 {n : ℕ} (big : 17<n) : Win n 5 (3,7) (3,3) (0,4) := by
  exact checkMove (k:=4) big (3,7) (3,3) (0,4) (3,7) (2,3) [(1,5)]
    (by decide) (by decide) ⟨(cornerNode100_1804 big),True.intro⟩
theorem cornerNode100_1806 {n : ℕ} (big : 17<n) : Win n 5 (3,7) (3,3) (0,5) := by
  exact checkMove (k:=4) big (3,7) (3,3) (0,5) (3,7) (1,3) [(0,6)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1799 big) (by decide : 3≤4)),True.intro⟩
theorem cornerNode100_1807 {n : ℕ} (big : 17<n) : Win n 4 (3,7) (3,3) (2,5) := by
  exact checkMove (k:=3) big (3,7) (3,3) (2,5) (2,7) (3,3) [(1,4)]
    (by decide) (by decide) ⟨(cornerNode100_1172 big),True.intro⟩
theorem cornerNode100_1808 {n : ℕ} (big : 17<n) : Win n 6 (3,7) (4,2) (1,4) := by
  exact checkMove (k:=5) big (3,7) (4,2) (1,4) (3,7) (3,3) [(0,4),(0,5),(2,5)]
    (by decide) (by decide) ⟨(cornerNode100_1805 big),⟨(cornerNode100_1806 big),⟨(liftBudget (cornerNode100_1807 big) (by decide : 4≤5)),True.intro⟩⟩⟩
theorem cornerNode100_1809 {n : ℕ} (big : 17<n) : Win n 5 (3,7) (4,2) (3,4) := by
  exact checkMove (k:=4) big (3,7) (4,2) (3,4) (2,6) (4,2) [(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_106 big),True.intro⟩
theorem cornerNode100_1810 {n : ℕ} (big : 17<n) : Win n 8 (3,7) (4,4) (2,3) := by
  exact checkMove (k:=7) big (3,7) (4,4) (2,3) (3,7) (4,2) [(1,3),(1,4),(3,4)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1803 big) (by decide : 6≤7)),⟨(liftBudget (cornerNode100_1808 big) (by decide : 6≤7)),⟨(liftBudget (cornerNode100_1809 big) (by decide : 5≤7)),True.intro⟩⟩⟩
theorem cornerNode100_1811 {n : ℕ} (big : 17<n) : Win n 6 (2,6) (4,4) (2,0) := by
  exact checkMove (k:=5) big (2,6) (4,4) (2,0) (2,6) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1786 big),True.intro⟩
theorem cornerNode100_1812 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (6,1) (2,0) := by
  exact checkMove (k:=3) big (1,5) (6,1) (2,0) (0,4) (6,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1655 big),⟨(cornerNode100_1657 big),True.intro⟩⟩
theorem cornerNode100_1813 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (6,1) (4,0) := by
  exact checkMove (k:=3) big (1,5) (6,1) (4,0) (0,4) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1657 big),True.intro⟩
theorem cornerNode100_1814 {n : ℕ} (big : 17<n) : Win n 5 (2,6) (6,1) (3,0) := by
  exact checkMove (k:=4) big (2,6) (6,1) (3,0) (1,5) (6,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1812 big),⟨(cornerNode100_1813 big),True.intro⟩⟩
theorem cornerNode100_1815 {n : ℕ} (big : 17<n) : Win n 6 (2,6) (1,1) (4,0) := by
  exact checkMove (k:=5) big (2,6) (1,1) (4,0) (2,6) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1814 big),True.intro⟩
theorem cornerNode100_1816 {n : ℕ} (big : 17<n) : Win n 7 (2,6) (4,4) (3,0) := by
  exact checkMove (k:=6) big (2,6) (4,4) (3,0) (2,6) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1815 big),True.intro⟩
theorem cornerNode100_1817 {n : ℕ} (big : 17<n) : Win n 6 (1,5) (4,4) (2,1) := by
  exact checkMove (k:=5) big (1,5) (4,4) (2,1) (1,5) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_124 big),⟨(cornerNode100_1768 big),⟨(cornerNode100_1770 big),True.intro⟩⟩⟩
theorem cornerNode100_1818 {n : ℕ} (big : 17<n) : Win n 6 (1,5) (4,4) (2,3) := by
  exact checkMove (k:=5) big (1,5) (4,4) (2,3) (0,4) (4,4) [(1,2),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_1672 big),⟨(cornerNode100_1679 big),True.intro⟩⟩
theorem cornerNode100_1819 {n : ℕ} (big : 17<n) : Win n 6 (1,5) (4,4) (3,1) := by
  exact checkMove (k:=5) big (1,5) (4,4) (3,1) (0,4) (4,4) [(2,0),(2,1),(3,0),(3,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1681 big) (by decide : 4≤5)),⟨(cornerNode100_1693 big),⟨(cornerNode100_1695 big),⟨(cornerNode100_1679 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1820 {n : ℕ} (big : 17<n) : Win n 7 (2,6) (4,4) (3,2) := by
  exact checkMove (k:=6) big (2,6) (4,4) (3,2) (1,5) (4,4) [(2,1),(2,3),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_1817 big),⟨(cornerNode100_1818 big),⟨(cornerNode100_1819 big),True.intro⟩⟩⟩
theorem cornerNode100_1821 {n : ℕ} (big : 17<n) : Win n 8 (3,7) (4,4) (3,1) := by
  exact checkMove (k:=7) big (3,7) (4,4) (3,1) (2,6) (4,4) [(2,0),(2,1),(3,0),(3,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1811 big) (by decide : 6≤7)),⟨(cornerNode100_1782 big),⟨(cornerNode100_1816 big),⟨(cornerNode100_1820 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1822 {n : ℕ} (big : 17<n) : Win n 9 (3,7) (2,6) (3,2) := by
  exact checkMove (k:=8) big (3,7) (2,6) (3,2) (3,7) (4,4) [(2,1),(2,3),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_1774 big),⟨(cornerNode100_1810 big),⟨(cornerNode100_1821 big),True.intro⟩⟩⟩
theorem cornerNode100_1823 {n : ℕ} (big : 17<n) : Win n 7 (3,6) (4,4) (2,1) := by
  exact checkMove (k:=6) big (3,6) (4,4) (2,1) (3,6) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_232 big),⟨(cornerNode100_240 big),⟨(cornerNode100_242 big),True.intro⟩⟩⟩
theorem cornerNode100_1824 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (4,4) (2,3) := by
  exact checkMove (k:=5) big (3,6) (4,4) (2,3) (3,6) (4,2) [(1,3),(1,4),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_248 big),⟨(liftBudget (cornerNode100_253 big) (by decide : 4≤5)),⟨(cornerNode100_254 big),True.intro⟩⟩⟩
theorem cornerNode100_1825 {n : ℕ} (big : 17<n) : Win n 3 (1,4) (4,1) (1,0) := by
  exact checkMove (k:=2) big (1,4) (4,1) (1,0) (0,3) (4,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1592 big),⟨(cornerNode100_1593 big),True.intro⟩⟩
theorem cornerNode100_1826 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (4,1) (0,0) := by
  exact checkMove (k:=3) big (2,5) (4,1) (0,0) (1,4) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1825 big),True.intro⟩
theorem cornerNode100_1827 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (4,1) (2,0) := by
  exact checkMove (k:=3) big (2,5) (4,1) (2,0) (1,4) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1825 big),True.intro⟩
theorem cornerNode100_1828 {n : ℕ} (big : 17<n) : Win n 5 (3,6) (4,1) (1,0) := by
  exact checkMove (k:=4) big (3,6) (4,1) (1,0) (2,5) (4,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1826 big),⟨(cornerNode100_1827 big),True.intro⟩⟩
theorem cornerNode100_1829 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (4,3) (2,0) := by
  exact checkMove (k:=5) big (3,6) (4,3) (2,0) (3,6) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1828 big),True.intro⟩
theorem cornerNode100_1830 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (4,3) (2,2) := by
  exact checkMove (k:=5) big (3,6) (4,3) (2,2) (3,6) (4,1) [(1,2),(1,3),(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_914 big),⟨(cornerNode100_919 big),⟨(cornerNode100_920 big),True.intro⟩⟩⟩
theorem cornerNode100_1831 {n : ℕ} (big : 17<n) : Win n 3 (1,4) (4,1) (0,0) := by
  exact checkMove (k:=2) big (1,4) (4,1) (0,0) (0,3) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1610 big),True.intro⟩
theorem cornerNode100_1832 {n : ℕ} (big : 17<n) : Win n 3 (1,4) (4,1) (2,0) := by
  exact checkMove (k:=2) big (1,4) (4,1) (2,0) (0,3) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1610 big),True.intro⟩
theorem cornerNode100_1833 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (4,1) (1,0) := by
  exact checkMove (k:=3) big (2,5) (4,1) (1,0) (1,4) (4,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1831 big),⟨(cornerNode100_1832 big),True.intro⟩⟩
theorem cornerNode100_1834 {n : ℕ} (big : 17<n) : Win n 5 (2,5) (4,3) (2,0) := by
  exact checkMove (k:=4) big (2,5) (4,3) (2,0) (2,5) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1833 big),True.intro⟩
theorem cornerNode100_1835 {n : ℕ} (big : 17<n) : Win n 4 (1,4) (4,3) (2,0) := by
  exact checkMove (k:=3) big (1,4) (4,3) (2,0) (1,4) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1825 big),True.intro⟩
theorem cornerNode100_1836 {n : ℕ} (big : 17<n) : Win n 4 (1,4) (4,3) (2,2) := by
  exact checkMove (k:=3) big (1,4) (4,3) (2,2) (0,3) (4,3) [(1,1),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_1620 big),⟨(cornerNode100_1623 big),True.intro⟩⟩
theorem cornerNode100_1837 {n : ℕ} (big : 17<n) : Win n 4 (1,4) (4,3) (3,0) := by
  exact checkMove (k:=3) big (1,4) (4,3) (3,0) (0,3) (4,3) [(2,0),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_1625 big),⟨(cornerNode100_1623 big),True.intro⟩⟩
theorem cornerNode100_1838 {n : ℕ} (big : 17<n) : Win n 5 (2,5) (4,3) (3,1) := by
  exact checkMove (k:=4) big (2,5) (4,3) (3,1) (1,4) (4,3) [(2,0),(2,2),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1835 big),⟨(cornerNode100_1836 big),⟨(cornerNode100_1837 big),True.intro⟩⟩⟩
theorem cornerNode100_1839 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (4,3) (3,0) := by
  exact checkMove (k:=5) big (3,6) (4,3) (3,0) (2,5) (4,3) [(2,0),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_1834 big),⟨(cornerNode100_1838 big),True.intro⟩⟩
theorem cornerNode100_1840 {n : ℕ} (big : 17<n) : Win n 7 (3,6) (4,4) (3,1) := by
  exact checkMove (k:=6) big (3,6) (4,4) (3,1) (3,6) (4,3) [(2,0),(2,2),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1829 big),⟨(cornerNode100_1830 big),⟨(cornerNode100_1839 big),True.intro⟩⟩⟩
theorem cornerNode100_1841 {n : ℕ} (big : 17<n) : Win n 8 (3,6) (2,6) (3,2) := by
  exact checkMove (k:=7) big (3,6) (2,6) (3,2) (3,6) (4,4) [(2,1),(2,3),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_1823 big),⟨(liftBudget (cornerNode100_1824 big) (by decide : 6≤7)),⟨(cornerNode100_1840 big),True.intro⟩⟩⟩
theorem cornerNode100_1842 {n : ℕ} (big : 17<n) : Win n 4 (3,6) (4,3) (1,4) := by
  exact checkMove (k:=3) big (3,6) (4,3) (1,4) (3,6) (3,3) [(0,4),(0,5)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_249 big) (by decide : 2≤3)),⟨(cornerNode100_252 big),True.intro⟩⟩
theorem cornerNode100_1843 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (4,3) (1,5) := by
  exact checkMove (k:=2) big (3,6) (4,3) (1,5) (3,6) (1,3) [(0,5),(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_991 big),⟨(cornerNode100_992 big),True.intro⟩⟩
theorem cornerNode100_1844 {n : ℕ} (big : 17<n) : Win n 5 (3,6) (5,3) (2,4) := by
  exact checkMove (k:=4) big (3,6) (5,3) (2,4) (3,6) (4,3) [(1,4),(1,5)]
    (by decide) (by decide) ⟨(cornerNode100_1842 big),⟨(liftBudget (cornerNode100_1843 big) (by decide : 3≤4)),True.intro⟩⟩
theorem cornerNode100_1845 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (2,6) (3,4) := by
  exact checkMove (k:=5) big (3,6) (2,6) (3,4) (3,6) (5,3) [(2,4)]
    (by decide) (by decide) ⟨(cornerNode100_1844 big),True.intro⟩
theorem cornerNode100_1846 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (2,3) (3,0) := by
  exact checkMove (k:=1) big (3,3) (2,3) (3,0) (4,2) (2,3) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_716 big),True.intro⟩
theorem cornerNode100_1847 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (2,3) (4,0) := by
  exact checkMove (k:=2) big (3,3) (2,3) (4,0) (4,2) (2,3) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_766 big),True.intro⟩
theorem cornerNode100_1848 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (2,3) (3,1) := by
  exact checkMove (k:=3) big (4,4) (2,3) (3,1) (3,3) (2,3) [(3,0),(4,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1846 big) (by decide : 2≤3)),⟨(cornerNode100_1847 big),True.intro⟩⟩
theorem cornerNode100_1849 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (2,3) (4,0) := by
  exact checkMove (k:=3) big (4,4) (2,3) (4,0) (4,4) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_544 big),True.intro⟩
theorem cornerNode100_1850 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (2,3) (3,0) := by
  exact checkMove (k:=4) big (4,5) (2,3) (3,0) (4,4) (2,3) [(3,1),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1848 big),⟨(cornerNode100_1849 big),True.intro⟩⟩
theorem cornerNode100_1851 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (2,3) (4,0) := by
  exact checkMove (k:=4) big (4,5) (2,3) (4,0) (4,5) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_900 big),True.intro⟩
theorem cornerNode100_1852 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (2,3) (3,1) := by
  exact checkMove (k:=3) big (5,4) (2,3) (3,1) (4,3) (2,3) [(3,0),(4,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_803 big) (by decide : 2≤3)),⟨(cornerNode100_804 big),True.intro⟩⟩
theorem cornerNode100_1853 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (2,3) (5,1) := by
  exact checkMove (k:=4) big (5,4) (2,3) (5,1) (5,3) (2,3) [(4,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_767 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_768 big) (by decide : 3≤4)),⟨(cornerNode100_769 big),True.intro⟩⟩⟩
theorem cornerNode100_1854 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (2,3) (5,2) := by
  exact checkMove (k:=4) big (5,4) (2,3) (5,2) (5,4) (5,3) [(4,1),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_463 big),⟨(cornerNode100_469 big),True.intro⟩⟩
theorem cornerNode100_1855 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (2,3) (4,2) := by
  exact checkMove (k:=5) big (4,5) (2,3) (4,2) (5,4) (2,3) [(3,1),(5,1),(5,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1852 big) (by decide : 4≤5)),⟨(cornerNode100_1853 big),⟨(cornerNode100_1854 big),True.intro⟩⟩⟩
theorem cornerNode100_1856 {n : ℕ} (big : 17<n) : Win n 7 (4,5) (2,6) (3,1) := by
  exact checkMove (k:=6) big (4,5) (2,6) (3,1) (4,5) (2,3) [(3,0),(4,0),(4,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1850 big) (by decide : 5≤6)),⟨(liftBudget (cornerNode100_1851 big) (by decide : 5≤6)),⟨(cornerNode100_1855 big),True.intro⟩⟩⟩
theorem cornerNode100_1857 {n : ℕ} (big : 17<n) : Win n 1 (4,2) (2,6) (4,0) := by
  exact checkMove (k:=0) big (4,2) (2,6) (4,0) (4,2) (2,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1858 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (2,6) (3,0) := by
  exact checkMove (k:=1) big (4,3) (2,6) (3,0) (4,2) (2,6) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1857 big),True.intro⟩
theorem cornerNode100_1859 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (2,6) (4,0) := by
  exact checkMove (k:=2) big (4,3) (2,6) (4,0) (4,3) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_152 big),True.intro⟩
theorem cornerNode100_1860 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (6,4) (4,0) := by
  simpa [Prod.swap] using (p125 big)
theorem cornerNode100_1861 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (6,4) (4,1) := by
  exact checkMove (k:=2) big (4,3) (6,4) (4,1) (4,3) (6,1) [(3,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_478 big),⟨(cornerNode100_481 big),True.intro⟩⟩
theorem cornerNode100_1862 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (6,4) (5,0) := by
  simpa [Prod.swap] using (p126 big)
theorem cornerNode100_1863 {n : ℕ} (big : 17<n) : Win n 4 (4,3) (2,0) (5,1) := by
  exact checkMove (k:=3) big (4,3) (2,0) (5,1) (4,3) (6,4) [(4,0),(4,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1860 big),⟨(cornerNode100_1861 big),⟨(liftBudget (cornerNode100_1862 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_1864 {n : ℕ} (big : 17<n) : Win n 5 (4,3) (2,6) (4,1) := by
  exact checkMove (k:=4) big (4,3) (2,6) (4,1) (4,3) (2,0) [(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_1863 big),True.intro⟩
theorem cornerNode100_1865 {n : ℕ} (big : 17<n) : Win n 6 (3,4) (2,6) (3,1) := by
  exact checkMove (k:=5) big (3,4) (2,6) (3,1) (4,3) (2,6) [(3,0),(4,0),(4,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1858 big) (by decide : 2≤5)),⟨(liftBudget (cornerNode100_1859 big) (by decide : 3≤5)),⟨(cornerNode100_1864 big),True.intro⟩⟩⟩
theorem cornerNode100_1866 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (5,1) (2,0) := by
  exact checkMove (k:=2) big (3,4) (5,1) (2,0) (2,3) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_208 big),⟨(cornerNode100_161 big),True.intro⟩⟩
theorem cornerNode100_1867 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (5,3) (3,0) := by
  exact checkMove (k:=4) big (3,4) (5,3) (3,0) (3,4) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1866 big) (by decide : 3≤4)),True.intro⟩
theorem cornerNode100_1868 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (5,3) (3,2) := by
  exact checkMove (k:=4) big (3,4) (5,3) (3,2) (3,4) (3,3) [(2,1),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_173 big),⟨(cornerNode100_187 big),True.intro⟩⟩
theorem cornerNode100_1869 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (0,7) (2,0) := by
  exact checkMove (k:=0) big (2,2) (0,7) (2,0) (2,2) (0,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1870 {n : ℕ} (big : 17<n) : Win n 2 (2,2) (5,2) (1,0) := by
  exact checkMove (k:=1) big (2,2) (5,2) (1,0) (2,2) (0,7) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1869 big),True.intro⟩
theorem cornerNode100_1871 {n : ℕ} (big : 17<n) : Win n 3 (2,3) (5,2) (2,0) := by
  exact checkMove (k:=2) big (2,3) (5,2) (2,0) (2,2) (5,2) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1870 big),True.intro⟩
theorem cornerNode100_1872 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (4,1) (1,0) := by
  exact checkMove (k:=1) big (2,3) (4,1) (1,0) (1,2) (4,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1608 big),⟨(cornerNode100_1609 big),True.intro⟩⟩
theorem cornerNode100_1873 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (4,1) (1,0) := by
  exact checkMove (k:=0) big (1,2) (4,1) (1,0) (1,2) (1,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1874 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (4,1) (2,0) := by
  exact checkMove (k:=1) big (2,3) (4,1) (2,0) (1,2) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1873 big),True.intro⟩
theorem cornerNode100_1875 {n : ℕ} (big : 17<n) : Win n 3 (2,3) (5,2) (2,1) := by
  exact checkMove (k:=2) big (2,3) (5,2) (2,1) (2,3) (4,1) [(1,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1872 big),⟨(cornerNode100_1874 big),True.intro⟩⟩
theorem cornerNode100_1876 {n : ℕ} (big : 17<n) : Win n 3 (2,3) (5,2) (4,0) := by
  exact checkMove (k:=2) big (2,3) (5,2) (4,0) (2,3) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1579 big),True.intro⟩
theorem cornerNode100_1877 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (5,2) (3,1) := by
  exact checkMove (k:=3) big (3,4) (5,2) (3,1) (2,3) (5,2) [(2,0),(2,1),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1871 big),⟨(cornerNode100_1875 big),⟨(cornerNode100_1876 big),True.intro⟩⟩⟩
theorem cornerNode100_1878 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (5,3) (4,0) := by
  exact checkMove (k:=4) big (3,4) (5,3) (4,0) (3,4) (5,2) [(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_1877 big),True.intro⟩
theorem cornerNode100_1879 {n : ℕ} (big : 17<n) : Win n 6 (3,4) (2,6) (4,1) := by
  exact checkMove (k:=5) big (3,4) (2,6) (4,1) (3,4) (5,3) [(3,0),(3,2),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1867 big),⟨(cornerNode100_1868 big),⟨(cornerNode100_1878 big),True.intro⟩⟩⟩
theorem cornerNode100_1880 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (4,1) (0,0) := by
  exact checkMove (k:=1) big (2,3) (4,1) (0,0) (1,2) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1873 big),True.intro⟩
theorem cornerNode100_1881 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (4,1) (1,0) := by
  exact checkMove (k:=2) big (3,4) (4,1) (1,0) (2,3) (4,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1880 big),⟨(cornerNode100_1874 big),True.intro⟩⟩
theorem cornerNode100_1882 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (5,2) (2,0) := by
  exact checkMove (k:=3) big (3,4) (5,2) (2,0) (3,4) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1881 big),True.intro⟩
theorem cornerNode100_1883 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (5,2) (0,0) := by
  exact checkMove (k:=0) big (1,2) (5,2) (0,0) (1,2) (3,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1884 {n : ℕ} (big : 17<n) : Win n 2 (1,2) (5,2) (2,0) := by
  exact checkMove (k:=1) big (1,2) (5,2) (2,0) (1,2) (3,4) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_169 big),True.intro⟩
theorem cornerNode100_1885 {n : ℕ} (big : 17<n) : Win n 3 (2,3) (5,2) (1,0) := by
  exact checkMove (k:=2) big (2,3) (5,2) (1,0) (1,2) (5,2) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1883 big) (by decide : 1≤2)),⟨(cornerNode100_1884 big),True.intro⟩⟩
theorem cornerNode100_1886 {n : ℕ} (big : 17<n) : Win n 3 (2,3) (5,2) (1,1) := by
  exact checkMove (k:=2) big (2,3) (5,2) (1,1) (2,3) (3,0) [(0,1),(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_852 big),⟨(liftBudget (cornerNode100_853 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_1887 {n : ℕ} (big : 17<n) : Win n 3 (2,3) (5,2) (3,1) := by
  exact checkMove (k:=2) big (2,3) (5,2) (3,1) (2,3) (5,1) [(2,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_158 big),⟨(cornerNode100_161 big),True.intro⟩⟩
theorem cornerNode100_1888 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (5,2) (2,1) := by
  exact checkMove (k:=3) big (3,4) (5,2) (2,1) (2,3) (5,2) [(1,0),(1,1),(2,0),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_1885 big),⟨(cornerNode100_1886 big),⟨(cornerNode100_1871 big),⟨(cornerNode100_1887 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1889 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (5,2) (4,0) := by
  exact checkMove (k:=3) big (3,4) (5,2) (4,0) (2,3) (5,2) [(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_1887 big),True.intro⟩
theorem cornerNode100_1890 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (6,2) (3,1) := by
  exact checkMove (k:=4) big (3,4) (6,2) (3,1) (3,4) (5,2) [(2,0),(2,1),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1882 big),⟨(cornerNode100_1888 big),⟨(cornerNode100_1889 big),True.intro⟩⟩⟩
theorem cornerNode100_1891 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (6,2) (4,1) := by
  exact checkMove (k:=3) big (3,4) (6,2) (4,1) (3,3) (6,2) [(3,0),(3,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_548 big),⟨(cornerNode100_551 big),⟨(cornerNode100_553 big),True.intro⟩⟩⟩
theorem cornerNode100_1892 {n : ℕ} (big : 17<n) : Win n 6 (3,4) (2,6) (4,2) := by
  exact checkMove (k:=5) big (3,4) (2,6) (4,2) (3,4) (6,2) [(3,1),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_1890 big),⟨(liftBudget (cornerNode100_1891 big) (by decide : 4≤5)),True.intro⟩⟩
theorem cornerNode100_1893 {n : ℕ} (big : 17<n) : Win n 7 (4,5) (2,6) (3,2) := by
  exact checkMove (k:=6) big (4,5) (2,6) (3,2) (3,4) (2,6) [(3,1),(4,1),(4,2)]
    (by decide) (by decide) ⟨(cornerNode100_1865 big),⟨(cornerNode100_1879 big),⟨(cornerNode100_1892 big),True.intro⟩⟩⟩
theorem cornerNode100_1894 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (4,4) (2,3) := by
  exact checkMove (k:=5) big (4,5) (4,4) (2,3) (4,5) (4,2) [(1,3),(1,4)]
    (by decide) (by decide) ⟨(cornerNode100_365 big),⟨(cornerNode100_370 big),True.intro⟩⟩
theorem cornerNode100_1895 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (4,4) (2,1) := by
  exact checkMove (k:=4) big (3,4) (4,4) (2,1) (3,4) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_340 big),⟨(cornerNode100_168 big),⟨(cornerNode100_210 big),True.intro⟩⟩⟩
theorem cornerNode100_1896 {n : ℕ} (big : 17<n) : Win n 3 (2,3) (4,4) (2,0) := by
  exact checkMove (k:=2) big (2,3) (4,4) (2,0) (2,3) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1872 big),True.intro⟩
theorem cornerNode100_1897 {n : ℕ} (big : 17<n) : Win n 4 (2,3) (4,4) (2,1) := by
  exact checkMove (k:=3) big (2,3) (4,4) (2,1) (2,3) (4,0) [(1,1)]
    (by decide) (by decide) ⟨(cornerNode100_854 big),True.intro⟩
theorem cornerNode100_1898 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (4,4) (3,0) := by
  exact checkMove (k:=1) big (2,3) (4,4) (3,0) (2,2) (4,4) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_495 big),True.intro⟩
theorem cornerNode100_1899 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (4,4) (3,1) := by
  exact checkMove (k:=4) big (3,4) (4,4) (3,1) (2,3) (4,4) [(2,0),(2,1),(3,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1896 big) (by decide : 3≤4)),⟨(cornerNode100_1897 big),⟨(liftBudget (cornerNode100_1898 big) (by decide : 2≤4)),True.intro⟩⟩⟩
theorem cornerNode100_1900 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (4,4) (3,2) := by
  exact checkMove (k:=5) big (4,5) (4,4) (3,2) (3,4) (4,4) [(2,1),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_1895 big),⟨(cornerNode100_1899 big),True.intro⟩⟩
theorem cornerNode100_1901 {n : ℕ} (big : 17<n) : Win n 7 (4,5) (2,6) (3,3) := by
  exact checkMove (k:=6) big (4,5) (2,6) (3,3) (4,5) (4,4) [(2,3),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_1894 big),⟨(cornerNode100_1900 big),True.intro⟩⟩
theorem cornerNode100_1902 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (6,2) (3,0) := by
  exact checkMove (k:=4) big (4,5) (6,2) (3,0) (4,5) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_322 big),True.intro⟩
theorem cornerNode100_1903 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (6,2) (2,0) := by
  exact checkMove (k:=3) big (3,4) (6,2) (2,0) (3,4) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_319 big),⟨(cornerNode100_321 big),True.intro⟩⟩
theorem cornerNode100_1904 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (6,2) (0,0) := by
  exact checkMove (k:=0) big (1,2) (6,2) (0,0) (1,2) (4,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1905 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (6,2) (2,0) := by
  exact checkMove (k:=0) big (1,2) (6,2) (2,0) (1,2) (4,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1906 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (6,2) (1,0) := by
  exact checkMove (k:=1) big (2,3) (6,2) (1,0) (1,2) (6,2) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1904 big),⟨(cornerNode100_1905 big),True.intro⟩⟩
theorem cornerNode100_1907 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (5,1) (0,2) := by
  exact checkMove (k:=1) big (2,3) (5,1) (0,2) (2,3) (3,1) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_20 big),True.intro⟩
theorem cornerNode100_1908 {n : ℕ} (big : 17<n) : Win n 3 (2,3) (6,2) (1,1) := by
  exact checkMove (k:=2) big (2,3) (6,2) (1,1) (2,3) (5,1) [(0,0),(0,2),(1,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_318 big),⟨(cornerNode100_1907 big),⟨(cornerNode100_208 big),⟨(cornerNode100_158 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1909 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (0,8) (2,0) := by
  exact checkMove (k:=0) big (2,2) (0,8) (2,0) (2,2) (0,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1910 {n : ℕ} (big : 17<n) : Win n 2 (2,2) (6,2) (1,0) := by
  exact checkMove (k:=1) big (2,2) (6,2) (1,0) (2,2) (0,8) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1909 big),True.intro⟩
theorem cornerNode100_1911 {n : ℕ} (big : 17<n) : Win n 2 (2,2) (6,2) (3,0) := by
  exact checkMove (k:=1) big (2,2) (6,2) (3,0) (2,2) (4,4) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_495 big),True.intro⟩
theorem cornerNode100_1912 {n : ℕ} (big : 17<n) : Win n 3 (2,3) (6,2) (2,0) := by
  exact checkMove (k:=2) big (2,3) (6,2) (2,0) (2,2) (6,2) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1910 big),⟨(cornerNode100_1911 big),True.intro⟩⟩
theorem cornerNode100_1913 {n : ℕ} (big : 17<n) : Win n 3 (2,3) (6,2) (3,0) := by
  exact checkMove (k:=2) big (2,3) (6,2) (3,0) (2,3) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_158 big),True.intro⟩
theorem cornerNode100_1914 {n : ℕ} (big : 17<n) : Win n 3 (2,3) (6,2) (3,1) := by
  exact checkMove (k:=2) big (2,3) (6,2) (3,1) (2,3) (5,1) [(2,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_158 big),⟨(cornerNode100_161 big),True.intro⟩⟩
theorem cornerNode100_1915 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (6,2) (2,1) := by
  exact checkMove (k:=3) big (3,4) (6,2) (2,1) (2,3) (6,2) [(1,0),(1,1),(2,0),(3,0),(3,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1906 big) (by decide : 2≤3)),⟨(cornerNode100_1908 big),⟨(cornerNode100_1912 big),⟨(cornerNode100_1913 big),⟨(cornerNode100_1914 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_1916 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (6,2) (3,0) := by
  exact checkMove (k:=3) big (3,4) (6,2) (3,0) (3,4) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1866 big),True.intro⟩
theorem cornerNode100_1917 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (6,2) (3,1) := by
  exact checkMove (k:=4) big (4,5) (6,2) (3,1) (3,4) (6,2) [(2,0),(2,1),(3,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_1903 big),⟨(cornerNode100_1915 big),⟨(cornerNode100_1916 big),⟨(cornerNode100_1891 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1918 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (6,2) (5,0) := by
  exact checkMove (k:=4) big (4,5) (6,2) (5,0) (3,4) (6,2) [(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_1891 big),True.intro⟩
theorem cornerNode100_1919 {n : ℕ} (big : 17<n) : Win n 7 (4,5) (2,6) (4,1) := by
  exact checkMove (k:=6) big (4,5) (2,6) (4,1) (4,5) (6,2) [(3,0),(3,1),(5,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1902 big) (by decide : 5≤6)),⟨(liftBudget (cornerNode100_1917 big) (by decide : 5≤6)),⟨(liftBudget (cornerNode100_1918 big) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem cornerNode100_1920 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (4,4) (5,1) := by
  exact checkMove (k:=3) big (5,4) (4,4) (5,1) (6,3) (4,4) [(5,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1521 big) (by decide : 2≤3)),⟨(cornerNode100_1522 big),⟨(cornerNode100_1523 big),True.intro⟩⟩⟩
theorem cornerNode100_1921 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (4,4) (6,1) := by
  exact checkMove (k:=4) big (5,4) (4,4) (6,1) (6,3) (4,4) [(5,0),(5,1),(6,0),(7,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1521 big) (by decide : 2≤4)),⟨(cornerNode100_1525 big),⟨(liftBudget (cornerNode100_1522 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_1527 big) (by decide : 2≤4)),True.intro⟩⟩⟩⟩
theorem cornerNode100_1922 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (4,4) (5,2) := by
  exact checkMove (k:=5) big (4,5) (4,4) (5,2) (5,4) (4,4) [(5,1),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1920 big) (by decide : 4≤5)),⟨(cornerNode100_1921 big),True.intro⟩⟩
theorem cornerNode100_1923 {n : ℕ} (big : 17<n) : Win n 7 (4,5) (2,6) (4,3) := by
  exact checkMove (k:=6) big (4,5) (2,6) (4,3) (4,5) (4,4) [(3,2),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_1900 big),⟨(cornerNode100_1922 big),True.intro⟩⟩
theorem cornerNode100_1924 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (2,6) (4,0) := by
  exact checkMove (k:=3) big (5,4) (2,6) (4,0) (5,4) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_629 big),True.intro⟩
theorem cornerNode100_1925 {n : ℕ} (big : 17<n) : Win n 6 (5,4) (2,6) (4,1) := by
  exact checkMove (k:=5) big (5,4) (2,6) (4,1) (5,4) (2,2) [(3,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1404 big) (by decide : 4≤5)),⟨(liftBudget (cornerNode100_1405 big) (by decide : 4≤5)),⟨(cornerNode100_1406 big),True.intro⟩⟩⟩
theorem cornerNode100_1926 {n : ℕ} (big : 17<n) : Win n 6 (5,4) (2,6) (4,2) := by
  exact checkMove (k:=5) big (5,4) (2,6) (4,2) (5,4) (2,2) [(4,1),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_713 big) (by decide : 4≤5)),⟨(cornerNode100_1406 big),True.intro⟩⟩
theorem cornerNode100_1927 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (7,1) (4,0) := by
  simpa [Prod.swap] using (swapWin (p1254 big))
theorem cornerNode100_1928 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (2,6) (5,0) := by
  exact checkMove (k:=4) big (5,4) (2,6) (5,0) (5,4) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1927 big),True.intro⟩
theorem cornerNode100_1929 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (2,6) (5,2) := by
  exact checkMove (k:=4) big (5,4) (2,6) (5,2) (5,4) (5,3) [(4,1),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_463 big),⟨(cornerNode100_469 big),True.intro⟩⟩
theorem cornerNode100_1930 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (2,1) (7,0) := by
  exact checkMove (k:=3) big (5,4) (2,1) (7,0) (5,4) (9,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1369 big),True.intro⟩
theorem cornerNode100_1931 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (2,6) (6,0) := by
  exact checkMove (k:=4) big (5,4) (2,6) (6,0) (5,4) (2,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_629 big) (by decide : 3≤4)),⟨(cornerNode100_1930 big),True.intro⟩⟩
theorem cornerNode100_1932 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (7,1) (4,0) := by
  exact checkMove (k:=2) big (6,3) (7,1) (4,0) (6,3) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_533 big),True.intro⟩
theorem cornerNode100_1933 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (2,6) (5,0) := by
  exact checkMove (k:=3) big (6,3) (2,6) (5,0) (6,3) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1932 big),True.intro⟩
theorem cornerNode100_1934 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (2,6) (5,1) := by
  exact checkMove (k:=3) big (6,3) (2,6) (5,1) (6,3) (4,4) [(5,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1521 big) (by decide : 2≤3)),⟨(cornerNode100_1522 big),⟨(cornerNode100_1523 big),True.intro⟩⟩⟩
theorem cornerNode100_1935 {n : ℕ} (big : 17<n) : Win n 2 (6,2) (2,6) (5,0) := by
  exact checkMove (k:=1) big (6,2) (2,6) (5,0) (6,2) (4,4) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_503 big),True.intro⟩
theorem cornerNode100_1936 {n : ℕ} (big : 17<n) : Win n 1 (6,2) (8,6) (6,0) := by
  exact checkMove (k:=0) big (6,2) (8,6) (6,0) (6,2) (2,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1937 {n : ℕ} (big : 17<n) : Win n 2 (6,2) (2,6) (7,0) := by
  exact checkMove (k:=1) big (6,2) (2,6) (7,0) (6,2) (8,6) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1936 big),True.intro⟩
theorem cornerNode100_1938 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (2,6) (6,0) := by
  exact checkMove (k:=2) big (6,3) (2,6) (6,0) (6,2) (2,6) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1935 big),⟨(cornerNode100_1937 big),True.intro⟩⟩
theorem cornerNode100_1939 {n : ℕ} (big : 17<n) : Win n 2 (7,2) (2,6) (6,0) := by
  exact checkMove (k:=1) big (7,2) (2,6) (6,0) (7,2) (5,3) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_464 big),True.intro⟩
theorem cornerNode100_1940 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (2,6) (7,0) := by
  exact checkMove (k:=2) big (6,3) (2,6) (7,0) (7,2) (2,6) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1939 big),True.intro⟩
theorem cornerNode100_1941 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (2,6) (6,1) := by
  exact checkMove (k:=4) big (5,4) (2,6) (6,1) (6,3) (2,6) [(5,0),(5,1),(6,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1933 big),⟨(cornerNode100_1934 big),⟨(liftBudget (cornerNode100_1938 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_1940 big) (by decide : 3≤4)),True.intro⟩⟩⟩⟩
theorem cornerNode100_1942 {n : ℕ} (big : 17<n) : Win n 7 (4,5) (2,6) (5,1) := by
  exact checkMove (k:=6) big (4,5) (2,6) (5,1) (5,4) (2,6) [(4,0),(4,1),(4,2),(5,0),(5,2),(6,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1924 big) (by decide : 4≤6)),⟨(cornerNode100_1925 big),⟨(cornerNode100_1926 big),⟨(liftBudget (cornerNode100_1928 big) (by decide : 5≤6)),⟨(liftBudget (cornerNode100_1929 big) (by decide : 5≤6)),⟨(liftBudget (cornerNode100_1931 big) (by decide : 5≤6)),⟨(liftBudget (cornerNode100_1941 big) (by decide : 5≤6)),True.intro⟩⟩⟩⟩⟩⟩⟩
theorem cornerNode100_1943 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (5,3) (3,0) := by
  exact checkMove (k:=2) big (3,3) (5,3) (3,0) (3,2) (5,3) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_459 big),True.intro⟩
theorem cornerNode100_1944 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (5,3) (4,0) := by
  exact checkMove (k:=1) big (3,3) (5,3) (4,0) (3,2) (5,3) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_461 big),True.intro⟩
theorem cornerNode100_1945 {n : ℕ} (big : 17<n) : Win n 4 (4,3) (5,3) (4,1) := by
  exact checkMove (k:=3) big (4,3) (5,3) (4,1) (3,3) (5,3) [(3,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1943 big),⟨(liftBudget (cornerNode100_1944 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_1946 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (5,3) (4,0) := by
  exact checkMove (k:=4) big (5,4) (5,3) (4,0) (4,3) (5,3) [(3,0),(4,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_460 big) (by decide : 3≤4)),⟨(cornerNode100_1945 big),True.intro⟩⟩
theorem cornerNode100_1947 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (5,3) (6,1) := by
  exact checkMove (k:=3) big (6,3) (5,3) (6,1) (7,3) (5,3) [(6,0),(7,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1458 big) (by decide : 2≤3)),⟨(cornerNode100_1459 big),True.intro⟩⟩
theorem cornerNode100_1948 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (5,3) (6,0) := by
  exact checkMove (k:=4) big (5,4) (5,3) (6,0) (6,3) (5,3) [(6,1),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1947 big),⟨(liftBudget (cornerNode100_468 big) (by decide : 3≤4)),True.intro⟩⟩
theorem cornerNode100_1949 {n : ℕ} (big : 17<n) : Win n 6 (5,4) (2,6) (5,1) := by
  exact checkMove (k:=5) big (5,4) (2,6) (5,1) (5,4) (5,3) [(4,0),(4,1),(6,0),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_1946 big),⟨(liftBudget (cornerNode100_463 big) (by decide : 4≤5)),⟨(cornerNode100_1948 big),⟨(liftBudget (cornerNode100_469 big) (by decide : 4≤5)),True.intro⟩⟩⟩⟩
theorem cornerNode100_1950 {n : ℕ} (big : 17<n) : Win n 7 (4,5) (2,6) (5,2) := by
  exact checkMove (k:=6) big (4,5) (2,6) (5,2) (5,4) (2,6) [(4,1),(4,2),(5,1),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_1925 big),⟨(cornerNode100_1926 big),⟨(cornerNode100_1949 big),⟨(liftBudget (cornerNode100_1941 big) (by decide : 5≤6)),True.intro⟩⟩⟩⟩
theorem cornerNode100_1951 {n : ℕ} (big : 17<n) : Win n 8 (3,6) (2,6) (4,2) := by
  exact checkMove (k:=7) big (3,6) (2,6) (4,2) (4,5) (2,6) [(3,1),(3,2),(3,3),(4,1),(4,3),(5,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_1856 big),⟨(cornerNode100_1893 big),⟨(cornerNode100_1901 big),⟨(cornerNode100_1919 big),⟨(cornerNode100_1923 big),⟨(cornerNode100_1942 big),⟨(cornerNode100_1950 big),True.intro⟩⟩⟩⟩⟩⟩⟩
theorem cornerNode100_1952 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (4,4) (2,0) := by
  exact checkMove (k:=3) big (3,4) (4,4) (2,0) (3,4) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1881 big),True.intro⟩
theorem cornerNode100_1953 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (4,4) (3,0) := by
  exact checkMove (k:=3) big (3,4) (4,4) (3,0) (3,4) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_180 big),True.intro⟩
theorem cornerNode100_1954 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (4,0) (2,1) := by
  exact checkMove (k:=3) big (3,4) (4,0) (2,1) (2,3) (4,0) [(1,1)]
    (by decide) (by decide) ⟨(cornerNode100_854 big),True.intro⟩
theorem cornerNode100_1955 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (4,4) (3,2) := by
  exact checkMove (k:=4) big (3,4) (4,4) (3,2) (3,4) (4,0) [(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_1954 big),True.intro⟩
theorem cornerNode100_1956 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (4,4) (3,1) := by
  exact checkMove (k:=5) big (4,5) (4,4) (3,1) (3,4) (4,4) [(2,0),(2,1),(3,0),(3,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1952 big) (by decide : 4≤5)),⟨(cornerNode100_1895 big),⟨(liftBudget (cornerNode100_1953 big) (by decide : 4≤5)),⟨(cornerNode100_1955 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1957 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (4,4) (5,0) := by
  exact checkMove (k:=4) big (5,4) (4,4) (5,0) (5,4) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1927 big),True.intro⟩
theorem cornerNode100_1958 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (4,4) (5,2) := by
  exact checkMove (k:=4) big (5,4) (4,4) (5,2) (5,4) (5,3) [(4,1),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_463 big),⟨(cornerNode100_469 big),True.intro⟩⟩
theorem cornerNode100_1959 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (4,4) (6,0) := by
  exact checkMove (k:=4) big (5,4) (4,4) (6,0) (5,4) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1370 big),True.intro⟩
theorem cornerNode100_1960 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (4,4) (5,1) := by
  exact checkMove (k:=5) big (4,5) (4,4) (5,1) (5,4) (4,4) [(5,0),(5,2),(6,0),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_1957 big),⟨(cornerNode100_1958 big),⟨(cornerNode100_1959 big),⟨(cornerNode100_1921 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1961 {n : ℕ} (big : 17<n) : Win n 7 (4,5) (2,6) (4,2) := by
  exact checkMove (k:=6) big (4,5) (2,6) (4,2) (4,5) (4,4) [(3,1),(3,2),(5,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_1956 big),⟨(cornerNode100_1900 big),⟨(cornerNode100_1960 big),⟨(cornerNode100_1922 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1962 {n : ℕ} (big : 17<n) : Win n 8 (3,6) (2,6) (4,3) := by
  exact checkMove (k:=7) big (3,6) (2,6) (4,3) (4,5) (2,6) [(3,2),(3,3),(4,2),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_1893 big),⟨(cornerNode100_1901 big),⟨(cornerNode100_1961 big),⟨(cornerNode100_1950 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1963 {n : ℕ} (big : 17<n) : Win n 9 (3,7) (2,6) (3,3) := by
  exact checkMove (k:=8) big (3,7) (2,6) (3,3) (3,6) (2,6) [(3,2),(3,4),(4,2),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_1841 big),⟨(liftBudget (cornerNode100_1845 big) (by decide : 6≤8)),⟨(cornerNode100_1951 big),⟨(cornerNode100_1962 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1964 {n : ℕ} (big : 17<n) : Win n 7 (3,7) (4,6) (2,3) := by
  exact checkMove (k:=6) big (3,7) (4,6) (2,3) (3,7) (4,2) [(1,3),(1,4),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_1803 big),⟨(cornerNode100_1808 big),⟨(liftBudget (cornerNode100_1809 big) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem cornerNode100_1965 {n : ℕ} (big : 17<n) : Win n 2 (3,7) (3,4) (0,5) := by
  exact checkMove (k:=1) big (3,7) (3,4) (0,5) (2,6) (3,4) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1011 big),True.intro⟩
theorem cornerNode100_1966 {n : ℕ} (big : 17<n) : Win n 3 (3,7) (3,4) (0,6) := by
  exact checkMove (k:=2) big (3,7) (3,4) (0,6) (2,6) (3,4) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_1014 big),True.intro⟩
theorem cornerNode100_1967 {n : ℕ} (big : 17<n) : Win n 4 (3,7) (4,4) (1,5) := by
  exact checkMove (k:=3) big (3,7) (4,4) (1,5) (3,7) (3,4) [(0,5),(0,6)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1965 big) (by decide : 2≤3)),⟨(cornerNode100_1966 big),True.intro⟩⟩
theorem cornerNode100_1968 {n : ℕ} (big : 17<n) : Win n 2 (3,7) (1,4) (0,6) := by
  simpa [Prod.swap] using (swapWin (p1148 big))
theorem cornerNode100_1969 {n : ℕ} (big : 17<n) : Win n 3 (3,7) (4,4) (1,6) := by
  exact checkMove (k:=2) big (3,7) (4,4) (1,6) (3,7) (1,4) [(0,6),(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_1968 big),⟨(cornerNode100_1798 big),True.intro⟩⟩
theorem cornerNode100_1970 {n : ℕ} (big : 17<n) : Win n 5 (3,7) (4,6) (2,5) := by
  exact checkMove (k:=4) big (3,7) (4,6) (2,5) (3,7) (4,4) [(1,5),(1,6)]
    (by decide) (by decide) ⟨(cornerNode100_1967 big),⟨(liftBudget (cornerNode100_1969 big) (by decide : 3≤4)),True.intro⟩⟩
theorem cornerNode100_1971 {n : ℕ} (big : 17<n) : Win n 6 (3,7) (4,1) (2,2) := by
  exact checkMove (k:=5) big (3,7) (4,1) (2,2) (2,6) (4,1) [(1,2),(1,3),(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_822 big),⟨(cornerNode100_830 big),⟨(cornerNode100_833 big),True.intro⟩⟩⟩
theorem cornerNode100_1972 {n : ℕ} (big : 17<n) : Win n 6 (3,7) (4,1) (2,4) := by
  exact checkMove (k:=5) big (3,7) (4,1) (2,4) (2,6) (4,1) [(1,3),(3,3),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_830 big),⟨(cornerNode100_833 big),⟨(cornerNode100_1747 big),True.intro⟩⟩⟩
theorem cornerNode100_1973 {n : ℕ} (big : 17<n) : Win n 6 (3,7) (4,1) (3,4) := by
  exact checkMove (k:=5) big (3,7) (4,1) (3,4) (2,6) (4,1) [(2,4),(3,3)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1717 big) (by decide : 4≤5)),⟨(cornerNode100_833 big),True.intro⟩⟩
theorem cornerNode100_1974 {n : ℕ} (big : 17<n) : Win n 7 (3,7) (4,6) (3,3) := by
  exact checkMove (k:=6) big (3,7) (4,6) (3,3) (3,7) (4,1) [(2,2),(2,4),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_1971 big),⟨(cornerNode100_1972 big),⟨(cornerNode100_1973 big),True.intro⟩⟩⟩
theorem cornerNode100_1975 {n : ℕ} (big : 17<n) : Win n 8 (3,7) (2,6) (3,4) := by
  exact checkMove (k:=7) big (3,7) (2,6) (3,4) (3,7) (4,6) [(2,3),(2,5),(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_1964 big),⟨(liftBudget (cornerNode100_1970 big) (by decide : 5≤7)),⟨(cornerNode100_1974 big),True.intro⟩⟩⟩
theorem cornerNode100_1976 {n : ℕ} (big : 17<n) : Win n 3 (1,4) (7,1) (1,0) := by
  exact checkMove (k:=2) big (1,4) (7,1) (1,0) (1,3) (7,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1534 big),⟨(cornerNode100_1537 big),True.intro⟩⟩
theorem cornerNode100_1977 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (7,1) (0,0) := by
  exact checkMove (k:=3) big (2,5) (7,1) (0,0) (1,4) (7,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1976 big),True.intro⟩
theorem cornerNode100_1978 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (7,1) (2,0) := by
  exact checkMove (k:=3) big (2,5) (7,1) (2,0) (2,4) (7,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1540 big),⟨(cornerNode100_1542 big),True.intro⟩⟩
theorem cornerNode100_1979 {n : ℕ} (big : 17<n) : Win n 5 (3,6) (7,1) (1,0) := by
  exact checkMove (k:=4) big (3,6) (7,1) (1,0) (2,5) (7,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1977 big),⟨(cornerNode100_1978 big),True.intro⟩⟩
theorem cornerNode100_1980 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (7,1) (4,0) := by
  exact checkMove (k:=3) big (2,5) (7,1) (4,0) (2,4) (7,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1542 big),⟨(cornerNode100_1545 big),True.intro⟩⟩
theorem cornerNode100_1981 {n : ℕ} (big : 17<n) : Win n 5 (3,6) (7,1) (3,0) := by
  exact checkMove (k:=4) big (3,6) (7,1) (3,0) (2,5) (7,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1978 big),⟨(cornerNode100_1980 big),True.intro⟩⟩
theorem cornerNode100_1982 {n : ℕ} (big : 17<n) : Win n 6 (4,7) (7,1) (2,0) := by
  exact checkMove (k:=5) big (4,7) (7,1) (2,0) (3,6) (7,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1979 big),⟨(cornerNode100_1981 big),True.intro⟩⟩
theorem cornerNode100_1983 {n : ℕ} (big : 17<n) : Win n 5 (3,6) (7,1) (5,0) := by
  exact checkMove (k:=4) big (3,6) (7,1) (5,0) (2,5) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1980 big),True.intro⟩
theorem cornerNode100_1984 {n : ℕ} (big : 17<n) : Win n 6 (4,7) (7,1) (4,0) := by
  exact checkMove (k:=5) big (4,7) (7,1) (4,0) (3,6) (7,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1981 big),⟨(cornerNode100_1983 big),True.intro⟩⟩
theorem cornerNode100_1985 {n : ℕ} (big : 17<n) : Win n 7 (4,7) (2,6) (3,0) := by
  exact checkMove (k:=6) big (4,7) (2,6) (3,0) (4,7) (7,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1982 big),⟨(cornerNode100_1984 big),True.intro⟩⟩
theorem cornerNode100_1986 {n : ℕ} (big : 17<n) : Win n 5 (3,6) (3,1) (1,0) := by
  exact checkMove (k:=4) big (3,6) (3,1) (1,0) (2,5) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_128 big),True.intro⟩
theorem cornerNode100_1987 {n : ℕ} (big : 17<n) : Win n 6 (4,7) (3,1) (0,0) := by
  exact checkMove (k:=5) big (4,7) (3,1) (0,0) (3,6) (3,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1986 big),True.intro⟩
theorem cornerNode100_1988 {n : ℕ} (big : 17<n) : Win n 7 (4,7) (4,1) (1,0) := by
  exact checkMove (k:=6) big (4,7) (4,1) (1,0) (4,7) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_1987 big),True.intro⟩

#print axioms cornerNode100_1988
end OMA.S_oeis_a225551.SolUpper100
