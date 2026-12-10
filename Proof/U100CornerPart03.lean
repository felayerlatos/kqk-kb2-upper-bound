import SolRing
import U100CornerPart00
import U100CornerPart01
import U100CornerPart02
import U100Track

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolHandoff.RingCert
set_option maxHeartbeats 3000000
set_option linter.unnecessarySeqFocus false

theorem cornerNode100_736 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (2,3) (5,2) := by
  exact checkMove (k:=4) big (6,4) (2,3) (5,2) (7,3) (2,3) [(4,2),(5,1),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_729 big),⟨(cornerNode100_732 big),⟨(cornerNode100_735 big),True.intro⟩⟩⟩
theorem cornerNode100_737 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (4,1) (7,0) := by
  simpa [Prod.swap] using (p1149 big)
theorem cornerNode100_738 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (4,1) (9,0) := by
  simpa [Prod.swap] using (p1150 big)
theorem cornerNode100_739 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (4,1) (8,0) := by
  simpa [Prod.swap] using (p1151 big)
theorem cornerNode100_740 {n : ℕ} (big : 17<n) : Win n 3 (6,4) (4,1) (7,0) := by
  exact checkMove (k:=2) big (6,4) (4,1) (7,0) (7,3) (4,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_733 big),⟨(cornerNode100_739 big),True.intro⟩⟩
theorem cornerNode100_741 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (2,3) (6,0) := by
  exact checkMove (k:=4) big (6,4) (2,3) (6,0) (6,4) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_740 big) (by decide : 3≤4)),True.intro⟩
theorem cornerNode100_742 {n : ℕ} (big : 17<n) : Win n 2 (6,2) (2,3) (7,0) := by
  exact checkMove (k:=1) big (6,2) (2,3) (7,0) (6,2) (8,3) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_444 big),True.intro⟩
theorem cornerNode100_743 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (2,3) (6,0) := by
  exact checkMove (k:=2) big (6,3) (2,3) (6,0) (6,2) (2,3) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_742 big),True.intro⟩
theorem cornerNode100_744 {n : ℕ} (big : 17<n) : Win n 1 (7,2) (4,1) (7,0) := by
  exact checkMove (k:=0) big (7,2) (4,1) (7,0) (7,2) (3,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_745 {n : ℕ} (big : 17<n) : Win n 2 (7,2) (2,3) (6,0) := by
  exact checkMove (k:=1) big (7,2) (2,3) (6,0) (7,2) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_744 big),True.intro⟩
theorem cornerNode100_746 {n : ℕ} (big : 17<n) : Win n 1 (7,2) (9,3) (7,0) := by
  simpa [Prod.swap] using (p59 big)
theorem cornerNode100_747 {n : ℕ} (big : 17<n) : Win n 2 (7,2) (2,3) (8,0) := by
  exact checkMove (k:=1) big (7,2) (2,3) (8,0) (7,2) (9,3) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_746 big),True.intro⟩
theorem cornerNode100_748 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (2,3) (7,0) := by
  exact checkMove (k:=2) big (6,3) (2,3) (7,0) (7,2) (2,3) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_745 big),⟨(cornerNode100_747 big),True.intro⟩⟩
theorem cornerNode100_749 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (2,3) (7,1) := by
  exact checkMove (k:=3) big (6,3) (2,3) (7,1) (6,3) (8,9) [(6,0),(6,1),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_690 big),⟨(cornerNode100_691 big),⟨(liftBudget (cornerNode100_692 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_750 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (2,3) (6,1) := by
  exact checkMove (k:=4) big (6,4) (2,3) (6,1) (6,3) (2,3) [(5,1),(6,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_722 big),⟨(liftBudget (cornerNode100_743 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_748 big) (by decide : 3≤4)),⟨(cornerNode100_749 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_753 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (6,3) (4,0) := by
  simpa [Prod.swap] using (p186 big)
theorem cornerNode100_754 {n : ℕ} (big : 17<n) : Win n 1 (4,2) (6,3) (4,0) := by
  simpa [Prod.swap] using (p117 big)
theorem cornerNode100_756 {n : ℕ} (big : 17<n) : Win n 4 (6,4) (6,3) (5,1) := by
  simpa [Prod.swap] using (p1072 big)
theorem cornerNode100_757 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (6,3) (8,0) := by
  exact checkMove (k:=0) big (8,2) (6,3) (8,0) (8,2) (3,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_760 {n : ℕ} (big : 17<n) : Win n 2 (8,2) (6,3) (7,0) := by
  simpa [Prod.swap] using (p1076 big)
theorem cornerNode100_761 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (6,3) (8,0) := by
  simpa [Prod.swap] using (p1077 big)
theorem cornerNode100_762 {n : ℕ} (big : 17<n) : Win n 4 (6,4) (6,3) (7,1) := by
  simpa [Prod.swap] using (p1078 big)
theorem cornerNode100_763 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (2,3) (6,2) := by
  exact checkMove (k:=4) big (6,4) (2,3) (6,2) (6,4) (6,3) [(5,1),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_756 big),⟨(cornerNode100_762 big),True.intro⟩⟩
theorem cornerNode100_764 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (2,3) (5,1) := by
  exact checkMove (k:=5) big (6,5) (2,3) (5,1) (6,4) (2,3) [(4,0),(4,2),(5,2),(6,0),(6,1),(6,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_725 big) (by decide : 4≤5)),⟨(cornerNode100_726 big),⟨(cornerNode100_736 big),⟨(cornerNode100_741 big),⟨(cornerNode100_750 big),⟨(cornerNode100_763 big),True.intro⟩⟩⟩⟩⟩⟩
theorem cornerNode100_765 {n : ℕ} (big : 17<n) : Win n 1 (4,2) (2,4) (4,0) := by
  exact checkMove (k:=0) big (4,2) (2,4) (4,0) (4,2) (2,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_766 {n : ℕ} (big : 17<n) : Win n 2 (4,2) (2,3) (3,0) := by
  exact checkMove (k:=1) big (4,2) (2,3) (3,0) (4,2) (2,4) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_765 big),True.intro⟩
theorem cornerNode100_767 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (2,3) (4,0) := by
  exact checkMove (k:=2) big (5,3) (2,3) (4,0) (4,2) (2,3) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_766 big),True.intro⟩
theorem cornerNode100_768 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (2,3) (6,0) := by
  exact checkMove (k:=2) big (5,3) (2,3) (6,0) (6,2) (2,3) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_742 big),True.intro⟩
theorem cornerNode100_769 {n : ℕ} (big : 17<n) : Win n 4 (5,3) (2,3) (6,1) := by
  exact checkMove (k:=3) big (5,3) (2,3) (6,1) (5,3) (7,8) [(5,0),(5,1),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_566 big),⟨(cornerNode100_567 big),⟨(liftBudget (cornerNode100_568 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_770 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (2,3) (5,1) := by
  exact checkMove (k:=4) big (6,4) (2,3) (5,1) (5,3) (2,3) [(4,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_767 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_768 big) (by decide : 3≤4)),⟨(cornerNode100_769 big),True.intro⟩⟩⟩
theorem cornerNode100_771 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (2,3) (5,2) := by
  exact checkMove (k:=5) big (6,5) (2,3) (5,2) (6,4) (2,3) [(4,2),(5,1),(6,1),(6,2)]
    (by decide) (by decide) ⟨(cornerNode100_726 big),⟨(cornerNode100_770 big),⟨(cornerNode100_750 big),⟨(cornerNode100_763 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_772 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (1,4) (4,2) := by
  exact checkMove (k:=6) big (6,5) (1,4) (4,2) (6,5) (2,3) [(3,1),(5,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_724 big),⟨(cornerNode100_764 big),⟨(cornerNode100_771 big),True.intro⟩⟩⟩
theorem cornerNode100_773 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (1,4) (3,3) := by
  exact checkMove (k:=4) big (6,4) (1,4) (3,3) (5,3) (1,4) [(2,2)]
    (by decide) (by decide) ⟨(cornerNode100_701 big),True.intro⟩
theorem cornerNode100_774 {n : ℕ} (big : 17<n) : Win n 1 (4,2) (3,4) (5,0) := by
  exact checkMove (k:=0) big (4,2) (3,4) (5,0) (4,2) (7,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_775 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (3,4) (4,0) := by
  exact checkMove (k:=1) big (5,3) (3,4) (4,0) (4,2) (3,4) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_774 big),True.intro⟩
theorem cornerNode100_776 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (3,4) (5,0) := by
  exact checkMove (k:=2) big (5,3) (3,4) (5,0) (5,3) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_711 big),True.intro⟩
theorem cornerNode100_777 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (3,4) (5,1) := by
  exact checkMove (k:=2) big (5,3) (3,4) (5,1) (5,3) (3,1) [(5,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_708 big),⟨(cornerNode100_711 big),True.intro⟩⟩
theorem cornerNode100_778 {n : ℕ} (big : 17<n) : Win n 4 (6,4) (3,4) (4,1) := by
  exact checkMove (k:=3) big (6,4) (3,4) (4,1) (5,3) (3,4) [(4,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_775 big) (by decide : 2≤3)),⟨(cornerNode100_776 big),⟨(cornerNode100_777 big),True.intro⟩⟩⟩
theorem cornerNode100_779 {n : ℕ} (big : 17<n) : Win n 4 (5,3) (3,4) (4,1) := by
  exact checkMove (k:=3) big (5,3) (3,4) (4,1) (5,3) (3,3) [(4,0),(5,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_394 big) (by decide : 2≤3)),⟨(cornerNode100_395 big),True.intro⟩⟩
theorem cornerNode100_780 {n : ℕ} (big : 17<n) : Win n 1 (6,2) (3,4) (5,0) := by
  exact checkMove (k:=0) big (6,2) (3,4) (5,0) (6,2) (3,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_781 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (3,4) (6,0) := by
  exact checkMove (k:=1) big (5,3) (3,4) (6,0) (6,2) (3,4) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_780 big),True.intro⟩
theorem cornerNode100_782 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (3,4) (5,1) := by
  exact checkMove (k:=4) big (6,4) (3,4) (5,1) (5,3) (3,4) [(4,0),(4,1),(5,0),(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_775 big) (by decide : 2≤4)),⟨(cornerNode100_779 big),⟨(liftBudget (cornerNode100_776 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_781 big) (by decide : 2≤4)),True.intro⟩⟩⟩⟩
theorem cornerNode100_783 {n : ℕ} (big : 17<n) : Win n 6 (6,4) (1,4) (4,2) := by
  exact checkMove (k:=5) big (6,4) (1,4) (4,2) (6,4) (3,4) [(4,1),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_778 big) (by decide : 4≤5)),⟨(cornerNode100_782 big),True.intro⟩⟩
theorem cornerNode100_784 {n : ℕ} (big : 17<n) : Win n 4 (6,4) (3,2) (5,1) := by
  exact checkMove (k:=3) big (6,4) (3,2) (5,1) (6,3) (3,2) [(4,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_675 big),⟨(cornerNode100_678 big),⟨(cornerNode100_679 big),True.intro⟩⟩⟩
theorem cornerNode100_785 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (3,2) (5,1) := by
  exact checkMove (k:=3) big (6,3) (3,2) (5,1) (6,3) (3,1) [(5,0),(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_427 big) (by decide : 2≤3)),⟨(cornerNode100_431 big),True.intro⟩⟩
theorem cornerNode100_786 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (3,2) (7,0) := by
  exact checkMove (k:=3) big (6,3) (3,2) (7,0) (6,3) (8,2) [(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_688 big),True.intro⟩
theorem cornerNode100_787 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (8,7) (6,0) := by
  exact checkMove (k:=2) big (6,3) (8,7) (6,0) (6,3) (8,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_685 big),True.intro⟩
theorem cornerNode100_788 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (8,7) (6,1) := by
  exact checkMove (k:=2) big (6,3) (8,7) (6,1) (6,3) (8,1) [(5,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_685 big),⟨(cornerNode100_687 big),True.intro⟩⟩
theorem cornerNode100_789 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (8,7) (7,0) := by
  exact checkMove (k:=1) big (6,3) (8,7) (7,0) (6,2) (8,7) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_676 big),True.intro⟩
theorem cornerNode100_790 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (3,2) (7,1) := by
  exact checkMove (k:=3) big (6,3) (3,2) (7,1) (6,3) (8,7) [(6,0),(6,1),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_787 big),⟨(cornerNode100_788 big),⟨(liftBudget (cornerNode100_789 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_791 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (3,2) (6,1) := by
  exact checkMove (k:=4) big (6,4) (3,2) (6,1) (6,3) (3,2) [(5,1),(6,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_785 big),⟨(liftBudget (cornerNode100_678 big) (by decide : 3≤4)),⟨(cornerNode100_786 big),⟨(cornerNode100_790 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_792 {n : ℕ} (big : 17<n) : Win n 6 (6,4) (1,4) (5,2) := by
  exact checkMove (k:=5) big (6,4) (1,4) (5,2) (6,4) (3,2) [(5,1),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_784 big) (by decide : 4≤5)),⟨(cornerNode100_791 big),True.intro⟩⟩
theorem cornerNode100_793 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (1,4) (4,3) := by
  exact checkMove (k:=6) big (6,5) (1,4) (4,3) (6,4) (1,4) [(3,3),(4,2),(5,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_773 big) (by decide : 5≤6)),⟨(cornerNode100_783 big),⟨(cornerNode100_792 big),True.intro⟩⟩⟩
theorem cornerNode100_794 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (1,4) (3,3) := by
  exact checkMove (k:=7) big (7,6) (1,4) (3,3) (6,5) (1,4) [(2,2),(4,2),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_703 big),⟨(cornerNode100_772 big),⟨(cornerNode100_793 big),True.intro⟩⟩⟩
theorem cornerNode100_795 {n : ℕ} (big : 17<n) : Win n 9 (7,6) (1,5) (2,2) := by
  exact checkMove (k:=8) big (7,6) (1,5) (2,2) (7,6) (1,4) [(2,1),(3,1),(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_626 big),⟨(cornerNode100_697 big),⟨(cornerNode100_794 big),True.intro⟩⟩⟩
theorem cornerNode100_796 {n : ℕ} (big : 17<n) : Win n 6 (5,4) (1,5) (2,1) := by
  exact checkMove (k:=5) big (5,4) (1,5) (2,1) (5,4) (1,3) [(2,0),(3,0),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_612 big),⟨(cornerNode100_418 big),⟨(cornerNode100_419 big),True.intro⟩⟩⟩
theorem cornerNode100_797 {n : ℕ} (big : 17<n) : Win n 6 (5,4) (1,5) (3,1) := by
  exact checkMove (k:=5) big (5,4) (1,5) (3,1) (5,4) (1,2) [(2,0),(4,0),(4,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_640 big) (by decide : 4≤5)),⟨(liftBudget (cornerNode100_641 big) (by decide : 4≤5)),⟨(cornerNode100_642 big),True.intro⟩⟩⟩
theorem cornerNode100_798 {n : ℕ} (big : 17<n) : Win n 1 (3,2) (2,4) (4,0) := by
  exact checkMove (k:=0) big (3,2) (2,4) (4,0) (3,2) (6,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_799 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (2,4) (3,0) := by
  exact checkMove (k:=1) big (4,3) (2,4) (3,0) (3,2) (2,4) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_798 big),True.intro⟩
theorem cornerNode100_800 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (2,4) (4,0) := by
  exact checkMove (k:=2) big (4,3) (2,4) (4,0) (4,3) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_152 big),True.intro⟩
theorem cornerNode100_801 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (2,4) (4,1) := by
  exact checkMove (k:=2) big (4,3) (2,4) (4,1) (4,3) (2,1) [(4,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_149 big),⟨(cornerNode100_152 big),True.intro⟩⟩
theorem cornerNode100_802 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (2,4) (3,1) := by
  exact checkMove (k:=3) big (5,4) (2,4) (3,1) (4,3) (2,4) [(3,0),(4,0),(4,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_799 big) (by decide : 2≤3)),⟨(cornerNode100_800 big),⟨(cornerNode100_801 big),True.intro⟩⟩⟩
theorem cornerNode100_803 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (2,3) (3,0) := by
  exact checkMove (k:=1) big (4,3) (2,3) (3,0) (4,2) (2,3) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_716 big),True.intro⟩
theorem cornerNode100_804 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (2,3) (4,0) := by
  exact checkMove (k:=2) big (4,3) (2,3) (4,0) (4,2) (2,3) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_766 big),True.intro⟩
theorem cornerNode100_805 {n : ℕ} (big : 17<n) : Win n 4 (4,3) (2,4) (3,1) := by
  exact checkMove (k:=3) big (4,3) (2,4) (3,1) (4,3) (2,3) [(3,0),(4,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_803 big) (by decide : 2≤3)),⟨(cornerNode100_804 big),True.intro⟩⟩
theorem cornerNode100_806 {n : ℕ} (big : 17<n) : Win n 1 (5,2) (2,4) (4,0) := by
  exact checkMove (k:=0) big (5,2) (2,4) (4,0) (5,2) (2,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_807 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (2,4) (5,0) := by
  exact checkMove (k:=1) big (4,3) (2,4) (5,0) (5,2) (2,4) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_806 big),True.intro⟩
theorem cornerNode100_808 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (2,4) (4,1) := by
  exact checkMove (k:=4) big (5,4) (2,4) (4,1) (4,3) (2,4) [(3,0),(3,1),(4,0),(5,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_799 big) (by decide : 2≤4)),⟨(cornerNode100_805 big),⟨(liftBudget (cornerNode100_800 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_807 big) (by decide : 2≤4)),True.intro⟩⟩⟩⟩
theorem cornerNode100_809 {n : ℕ} (big : 17<n) : Win n 6 (5,4) (1,5) (3,2) := by
  exact checkMove (k:=5) big (5,4) (1,5) (3,2) (5,4) (2,4) [(3,1),(4,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_802 big) (by decide : 4≤5)),⟨(cornerNode100_808 big),True.intro⟩⟩
theorem cornerNode100_810 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (1,5) (2,2) := by
  exact checkMove (k:=6) big (6,5) (1,5) (2,2) (5,4) (1,5) [(2,1),(2,3),(3,1),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_796 big),⟨(cornerNode100_592 big),⟨(cornerNode100_797 big),⟨(cornerNode100_809 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_811 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (1,5) (3,2) := by
  exact checkMove (k:=6) big (6,5) (1,5) (3,2) (6,5) (1,3) [(2,1),(4,1),(4,2)]
    (by decide) (by decide) ⟨(cornerNode100_613 big),⟨(cornerNode100_622 big),⟨(cornerNode100_623 big),True.intro⟩⟩⟩
theorem cornerNode100_812 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (1,5) (3,4) := by
  exact checkMove (k:=6) big (6,5) (1,5) (3,4) (5,4) (1,5) [(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_592 big),True.intro⟩
theorem cornerNode100_813 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (1,5) (2,3) := by
  exact checkMove (k:=7) big (7,6) (1,5) (2,3) (6,5) (1,5) [(2,2),(3,2),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_810 big),⟨(cornerNode100_811 big),⟨(cornerNode100_812 big),True.intro⟩⟩⟩
theorem cornerNode100_814 {n : ℕ} (big : 17<n) : Win n 2 (0,3) (5,1) (1,0) := by
  exact checkMove (k:=1) big (0,3) (5,1) (1,0) (1,2) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_207 big),⟨(cornerNode100_160 big),True.intro⟩⟩
theorem cornerNode100_815 {n : ℕ} (big : 17<n) : Win n 3 (0,4) (5,1) (0,0) := by
  exact checkMove (k:=2) big (0,4) (5,1) (0,0) (0,3) (5,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_814 big),True.intro⟩
theorem cornerNode100_816 {n : ℕ} (big : 17<n) : Win n 2 (0,3) (5,1) (3,0) := by
  exact checkMove (k:=1) big (0,3) (5,1) (3,0) (1,2) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_160 big),True.intro⟩
theorem cornerNode100_817 {n : ℕ} (big : 17<n) : Win n 3 (0,4) (5,1) (2,0) := by
  exact checkMove (k:=2) big (0,4) (5,1) (2,0) (0,3) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_814 big),⟨(cornerNode100_816 big),True.intro⟩⟩
theorem cornerNode100_818 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (5,1) (1,0) := by
  exact checkMove (k:=3) big (1,5) (5,1) (1,0) (0,4) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_815 big),⟨(cornerNode100_817 big),True.intro⟩⟩
theorem cornerNode100_819 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (5,1) (3,0) := by
  exact checkMove (k:=3) big (1,5) (5,1) (3,0) (0,4) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_817 big),True.intro⟩
theorem cornerNode100_820 {n : ℕ} (big : 17<n) : Win n 5 (2,6) (5,1) (2,0) := by
  exact checkMove (k:=4) big (2,6) (5,1) (2,0) (1,5) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_818 big),⟨(cornerNode100_819 big),True.intro⟩⟩
theorem cornerNode100_821 {n : ℕ} (big : 17<n) : Win n 6 (2,6) (1,5) (3,0) := by
  exact checkMove (k:=5) big (2,6) (1,5) (3,0) (2,6) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_820 big),True.intro⟩
theorem cornerNode100_822 {n : ℕ} (big : 17<n) : Win n 5 (2,6) (4,1) (1,2) := by
  exact checkMove (k:=4) big (2,6) (4,1) (1,2) (2,6) (3,1) [(0,2),(0,3),(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_117 big),⟨(liftBudget (cornerNode100_120 big) (by decide : 3≤4)),⟨(cornerNode100_121 big),True.intro⟩⟩⟩
theorem cornerNode100_823 {n : ℕ} (big : 17<n) : Win n 3 (1,5) (2,1) (1,3) := by
  exact checkMove (k:=2) big (1,5) (2,1) (1,3) (1,5) (3,2) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_53 big),True.intro⟩
theorem cornerNode100_824 {n : ℕ} (big : 17<n) : Win n 4 (2,6) (2,1) (0,2) := by
  exact checkMove (k:=3) big (2,6) (2,1) (0,2) (1,5) (2,1) [(1,3)]
    (by decide) (by decide) ⟨(cornerNode100_823 big),True.intro⟩
theorem cornerNode100_825 {n : ℕ} (big : 17<n) : Win n 2 (2,6) (2,1) (0,4) := by
  exact checkMove (k:=1) big (2,6) (2,1) (0,4) (2,6) (1,2) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_118 big),True.intro⟩
theorem cornerNode100_826 {n : ℕ} (big : 17<n) : Win n 3 (2,6) (2,2) (0,3) := by
  exact checkMove (k:=2) big (2,6) (2,2) (0,3) (2,6) (1,1) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_119 big),True.intro⟩
theorem cornerNode100_827 {n : ℕ} (big : 17<n) : Win n 1 (2,6) (1,3) (0,6) := by
  exact checkMove (k:=0) big (2,6) (1,3) (0,6) (2,6) (0,2) []
    (by decide) (by decide) True.intro
theorem cornerNode100_828 {n : ℕ} (big : 17<n) : Win n 2 (2,6) (2,2) (0,5) := by
  exact checkMove (k:=1) big (2,6) (2,2) (0,5) (2,6) (1,3) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_827 big),True.intro⟩
theorem cornerNode100_829 {n : ℕ} (big : 17<n) : Win n 4 (2,6) (2,1) (1,4) := by
  exact checkMove (k:=3) big (2,6) (2,1) (1,4) (2,6) (2,2) [(0,3),(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_826 big),⟨(liftBudget (cornerNode100_828 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_830 {n : ℕ} (big : 17<n) : Win n 5 (2,6) (4,1) (1,3) := by
  exact checkMove (k:=4) big (2,6) (4,1) (1,3) (2,6) (2,1) [(0,2),(0,4),(1,4)]
    (by decide) (by decide) ⟨(cornerNode100_824 big),⟨(liftBudget (cornerNode100_825 big) (by decide : 2≤4)),⟨(cornerNode100_829 big),True.intro⟩⟩⟩
theorem cornerNode100_831 {n : ℕ} (big : 17<n) : Win n 3 (2,4) (4,1) (1,2) := by
  exact checkMove (k:=2) big (2,4) (4,1) (1,2) (2,4) (3,1) [(0,2),(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_79 big),⟨(liftBudget (cornerNode100_80 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_832 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (4,1) (2,2) := by
  exact checkMove (k:=3) big (2,5) (4,1) (2,2) (2,4) (4,1) [(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_831 big),True.intro⟩
theorem cornerNode100_833 {n : ℕ} (big : 17<n) : Win n 5 (2,6) (4,1) (3,3) := by
  exact checkMove (k:=4) big (2,6) (4,1) (3,3) (2,5) (4,1) [(2,2)]
    (by decide) (by decide) ⟨(cornerNode100_832 big),True.intro⟩
theorem cornerNode100_834 {n : ℕ} (big : 17<n) : Win n 7 (2,6) (5,1) (2,2) := by
  exact checkMove (k:=6) big (2,6) (5,1) (2,2) (2,6) (4,1) [(1,2),(1,3),(3,3)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_822 big) (by decide : 5≤6)),⟨(liftBudget (cornerNode100_830 big) (by decide : 5≤6)),⟨(liftBudget (cornerNode100_833 big) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem cornerNode100_835 {n : ℕ} (big : 17<n) : Win n 1 (2,4) (1,0) (0,3) := by
  exact checkMove (k:=0) big (2,4) (1,0) (0,3) (2,4) (0,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_836 {n : ℕ} (big : 17<n) : Win n 2 (2,4) (3,0) (0,2) := by
  exact checkMove (k:=1) big (2,4) (3,0) (0,2) (2,4) (1,0) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_835 big),True.intro⟩
theorem cornerNode100_837 {n : ℕ} (big : 17<n) : Win n 3 (2,4) (3,0) (1,1) := by
  exact checkMove (k:=2) big (2,4) (3,0) (1,1) (1,3) (3,0) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_87 big),True.intro⟩
theorem cornerNode100_838 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (3,0) (0,1) := by
  exact checkMove (k:=3) big (1,5) (3,0) (0,1) (2,4) (3,0) [(0,2),(1,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_836 big) (by decide : 2≤3)),⟨(cornerNode100_837 big),True.intro⟩⟩
theorem cornerNode100_839 {n : ℕ} (big : 17<n) : Win n 1 (2,3) (1,0) (0,3) := by
  exact checkMove (k:=0) big (2,3) (1,0) (0,3) (2,3) (0,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_840 {n : ℕ} (big : 17<n) : Win n 2 (2,4) (1,0) (0,2) := by
  exact checkMove (k:=1) big (2,4) (1,0) (0,2) (2,3) (1,0) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_839 big),True.intro⟩
theorem cornerNode100_841 {n : ℕ} (big : 17<n) : Win n 1 (2,4) (1,0) (0,4) := by
  exact checkMove (k:=0) big (2,4) (1,0) (0,4) (2,4) (0,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_842 {n : ℕ} (big : 17<n) : Win n 3 (1,5) (1,0) (0,3) := by
  exact checkMove (k:=2) big (1,5) (1,0) (0,3) (2,4) (1,0) [(0,2),(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_840 big),⟨(liftBudget (cornerNode100_841 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_843 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (3,0) (0,2) := by
  exact checkMove (k:=3) big (1,5) (3,0) (0,2) (1,5) (1,0) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_842 big),True.intro⟩
theorem cornerNode100_844 {n : ℕ} (big : 17<n) : Win n 3 (1,4) (3,0) (1,1) := by
  exact checkMove (k:=2) big (1,4) (3,0) (1,1) (1,3) (3,0) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_87 big),True.intro⟩
theorem cornerNode100_845 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (3,0) (2,2) := by
  exact checkMove (k:=3) big (1,5) (3,0) (2,2) (1,4) (3,0) [(1,1)]
    (by decide) (by decide) ⟨(cornerNode100_844 big),True.intro⟩
theorem cornerNode100_846 {n : ℕ} (big : 17<n) : Win n 5 (1,5) (4,0) (1,1) := by
  exact checkMove (k:=4) big (1,5) (4,0) (1,1) (1,5) (3,0) [(0,1),(0,2),(2,2)]
    (by decide) (by decide) ⟨(cornerNode100_838 big),⟨(cornerNode100_843 big),⟨(cornerNode100_845 big),True.intro⟩⟩⟩
theorem cornerNode100_847 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (3,1) (0,2) := by
  exact checkMove (k:=3) big (1,5) (3,1) (0,2) (0,4) (3,1) [(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_50 big),True.intro⟩
theorem cornerNode100_848 {n : ℕ} (big : 17<n) : Win n 3 (1,5) (3,2) (1,3) := by
  exact checkMove (k:=2) big (1,5) (3,2) (1,3) (2,5) (3,2) [(0,3),(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_103 big),⟨(liftBudget (cornerNode100_104 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_849 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (3,1) (0,3) := by
  exact checkMove (k:=3) big (1,5) (3,1) (0,3) (1,5) (3,2) [(1,3)]
    (by decide) (by decide) ⟨(cornerNode100_848 big),True.intro⟩
theorem cornerNode100_850 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (3,1) (2,3) := by
  exact checkMove (k:=3) big (1,5) (3,1) (2,3) (2,5) (3,1) [(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_22 big),True.intro⟩
theorem cornerNode100_851 {n : ℕ} (big : 17<n) : Win n 5 (1,5) (4,0) (1,2) := by
  exact checkMove (k:=4) big (1,5) (4,0) (1,2) (1,5) (3,1) [(0,2),(0,3),(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_847 big),⟨(cornerNode100_849 big),⟨(cornerNode100_850 big),True.intro⟩⟩⟩
theorem cornerNode100_852 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (3,0) (0,1) := by
  exact checkMove (k:=1) big (2,3) (3,0) (0,1) (2,2) (3,0) [(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_86 big),True.intro⟩
theorem cornerNode100_853 {n : ℕ} (big : 17<n) : Win n 1 (2,3) (3,0) (0,2) := by
  exact checkMove (k:=0) big (2,3) (3,0) (0,2) (2,3) (0,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_854 {n : ℕ} (big : 17<n) : Win n 3 (2,3) (4,0) (1,1) := by
  exact checkMove (k:=2) big (2,3) (4,0) (1,1) (2,3) (3,0) [(0,1),(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_852 big),⟨(liftBudget (cornerNode100_853 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_855 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (4,0) (2,1) := by
  exact checkMove (k:=3) big (2,4) (4,0) (2,1) (2,3) (4,0) [(1,1)]
    (by decide) (by decide) ⟨(cornerNode100_854 big),True.intro⟩
theorem cornerNode100_856 {n : ℕ} (big : 17<n) : Win n 5 (1,5) (4,0) (3,2) := by
  exact checkMove (k:=4) big (1,5) (4,0) (3,2) (2,4) (4,0) [(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_855 big),True.intro⟩
theorem cornerNode100_857 {n : ℕ} (big : 17<n) : Win n 6 (2,6) (4,0) (2,1) := by
  exact checkMove (k:=5) big (2,6) (4,0) (2,1) (1,5) (4,0) [(1,1),(1,2),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_846 big),⟨(cornerNode100_851 big),⟨(cornerNode100_856 big),True.intro⟩⟩⟩
theorem cornerNode100_858 {n : ℕ} (big : 17<n) : Win n 3 (1,4) (2,0) (1,2) := by
  exact checkMove (k:=2) big (1,4) (2,0) (1,2) (1,4) (3,1) [(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_21 big),True.intro⟩
theorem cornerNode100_859 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (2,0) (0,1) := by
  exact checkMove (k:=3) big (2,5) (2,0) (0,1) (1,4) (2,0) [(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_858 big),True.intro⟩
theorem cornerNode100_860 {n : ℕ} (big : 17<n) : Win n 2 (2,5) (2,0) (0,3) := by
  exact checkMove (k:=1) big (2,5) (2,0) (0,3) (2,5) (1,1) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_18 big),True.intro⟩
theorem cornerNode100_861 {n : ℕ} (big : 17<n) : Win n 2 (2,5) (1,0) (0,3) := by
  exact checkMove (k:=1) big (2,5) (1,0) (0,3) (2,5) (1,1) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_18 big),True.intro⟩
theorem cornerNode100_862 {n : ℕ} (big : 17<n) : Win n 3 (2,5) (2,1) (0,2) := by
  exact checkMove (k:=2) big (2,5) (2,1) (0,2) (2,5) (1,0) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_861 big),True.intro⟩
theorem cornerNode100_863 {n : ℕ} (big : 17<n) : Win n 1 (2,5) (1,2) (0,5) := by
  exact checkMove (k:=0) big (2,5) (1,2) (0,5) (2,5) (0,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_864 {n : ℕ} (big : 17<n) : Win n 2 (2,5) (2,1) (0,4) := by
  exact checkMove (k:=1) big (2,5) (2,1) (0,4) (2,5) (1,2) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_863 big),True.intro⟩
theorem cornerNode100_865 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (2,0) (1,3) := by
  exact checkMove (k:=3) big (2,5) (2,0) (1,3) (2,5) (2,1) [(0,2),(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_862 big),⟨(liftBudget (cornerNode100_864 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_866 {n : ℕ} (big : 17<n) : Win n 5 (2,5) (4,0) (1,2) := by
  exact checkMove (k:=4) big (2,5) (4,0) (1,2) (2,5) (2,0) [(0,1),(0,3),(1,3)]
    (by decide) (by decide) ⟨(cornerNode100_859 big),⟨(liftBudget (cornerNode100_860 big) (by decide : 2≤4)),⟨(cornerNode100_865 big),True.intro⟩⟩⟩
theorem cornerNode100_867 {n : ℕ} (big : 17<n) : Win n 5 (2,5) (4,0) (3,2) := by
  exact checkMove (k:=4) big (2,5) (4,0) (3,2) (2,4) (4,0) [(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_855 big),True.intro⟩
theorem cornerNode100_868 {n : ℕ} (big : 17<n) : Win n 5 (2,5) (4,0) (3,3) := by
  exact checkMove (k:=4) big (2,5) (4,0) (3,3) (2,5) (4,1) [(2,2)]
    (by decide) (by decide) ⟨(cornerNode100_832 big),True.intro⟩
theorem cornerNode100_869 {n : ℕ} (big : 17<n) : Win n 6 (2,6) (4,0) (2,3) := by
  exact checkMove (k:=5) big (2,6) (4,0) (2,3) (2,5) (4,0) [(1,2),(3,2),(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_866 big),⟨(cornerNode100_867 big),⟨(cornerNode100_868 big),True.intro⟩⟩⟩
theorem cornerNode100_870 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (4,0) (2,3) := by
  exact checkMove (k:=3) big (2,5) (4,0) (2,3) (2,5) (3,1) [(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_22 big),True.intro⟩
theorem cornerNode100_871 {n : ℕ} (big : 17<n) : Win n 6 (2,6) (4,0) (3,3) := by
  exact checkMove (k:=5) big (2,6) (4,0) (3,3) (2,5) (4,0) [(2,3),(3,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_870 big) (by decide : 4≤5)),⟨(cornerNode100_867 big),True.intro⟩⟩
theorem cornerNode100_872 {n : ℕ} (big : 17<n) : Win n 7 (2,6) (5,1) (3,2) := by
  exact checkMove (k:=6) big (2,6) (5,1) (3,2) (2,6) (4,0) [(2,1),(2,3),(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_857 big),⟨(cornerNode100_869 big),⟨(cornerNode100_871 big),True.intro⟩⟩⟩
theorem cornerNode100_873 {n : ℕ} (big : 17<n) : Win n 8 (2,6) (1,5) (3,1) := by
  exact checkMove (k:=7) big (2,6) (1,5) (3,1) (2,6) (5,1) [(2,0),(2,2),(3,0),(3,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_820 big) (by decide : 5≤7)),⟨(cornerNode100_834 big),⟨(liftBudget (cornerNode100_112 big) (by decide : 5≤7)),⟨(cornerNode100_872 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_874 {n : ℕ} (big : 17<n) : Win n 5 (2,6) (3,1) (1,2) := by
  exact checkMove (k:=4) big (2,6) (3,1) (1,2) (1,5) (3,1) [(0,2),(0,3),(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_847 big),⟨(cornerNode100_849 big),⟨(cornerNode100_850 big),True.intro⟩⟩⟩
theorem cornerNode100_875 {n : ℕ} (big : 17<n) : Win n 3 (2,6) (3,1) (1,4) := by
  exact checkMove (k:=2) big (2,6) (3,1) (1,4) (2,6) (3,3) [(0,4),(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_217 big),⟨(liftBudget (cornerNode100_218 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_876 {n : ℕ} (big : 17<n) : Win n 3 (2,6) (3,2) (1,3) := by
  exact checkMove (k:=2) big (2,6) (3,2) (1,3) (1,5) (3,2) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_53 big),True.intro⟩
theorem cornerNode100_877 {n : ℕ} (big : 17<n) : Win n 4 (2,6) (3,1) (2,4) := by
  exact checkMove (k:=3) big (2,6) (3,1) (2,4) (2,6) (3,2) [(1,3)]
    (by decide) (by decide) ⟨(cornerNode100_876 big),True.intro⟩
theorem cornerNode100_878 {n : ℕ} (big : 17<n) : Win n 6 (2,6) (5,1) (2,3) := by
  exact checkMove (k:=5) big (2,6) (5,1) (2,3) (2,6) (3,1) [(1,2),(1,4),(2,4)]
    (by decide) (by decide) ⟨(cornerNode100_874 big),⟨(liftBudget (cornerNode100_875 big) (by decide : 3≤5)),⟨(liftBudget (cornerNode100_877 big) (by decide : 4≤5)),True.intro⟩⟩⟩
theorem cornerNode100_879 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (5,1) (2,2) := by
  exact checkMove (k:=4) big (3,4) (5,1) (2,2) (3,4) (3,3) [(1,2),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_168 big),⟨(cornerNode100_173 big),True.intro⟩⟩
theorem cornerNode100_880 {n : ℕ} (big : 17<n) : Win n 6 (3,5) (5,1) (3,2) := by
  exact checkMove (k:=5) big (3,5) (5,1) (3,2) (3,4) (5,1) [(2,2)]
    (by decide) (by decide) ⟨(cornerNode100_879 big),True.intro⟩
theorem cornerNode100_881 {n : ℕ} (big : 17<n) : Win n 7 (2,6) (5,1) (4,3) := by
  exact checkMove (k:=6) big (2,6) (5,1) (4,3) (3,5) (5,1) [(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_880 big),True.intro⟩
theorem cornerNode100_882 {n : ℕ} (big : 17<n) : Win n 8 (2,6) (1,5) (3,2) := by
  exact checkMove (k:=7) big (2,6) (1,5) (3,2) (2,6) (5,1) [(2,2),(2,3),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_834 big),⟨(liftBudget (cornerNode100_878 big) (by decide : 6≤7)),⟨(cornerNode100_881 big),True.intro⟩⟩⟩
theorem cornerNode100_883 {n : ℕ} (big : 17<n) : Win n 5 (2,6) (1,5) (3,4) := by
  exact checkMove (k:=4) big (2,6) (1,5) (3,4) (2,6) (4,2) [(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_106 big),True.intro⟩
theorem cornerNode100_884 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (1,1) (3,0) := by
  exact checkMove (k:=3) big (4,5) (1,1) (3,0) (3,4) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_180 big),True.intro⟩
theorem cornerNode100_885 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (1,1) (5,0) := by
  exact checkMove (k:=3) big (4,5) (1,1) (5,0) (5,4) (1,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_409 big),⟨(cornerNode100_414 big),True.intro⟩⟩
theorem cornerNode100_886 {n : ℕ} (big : 17<n) : Win n 5 (3,6) (1,1) (4,0) := by
  exact checkMove (k:=4) big (3,6) (1,1) (4,0) (4,5) (1,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_884 big),⟨(cornerNode100_885 big),True.intro⟩⟩
theorem cornerNode100_887 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (1,5) (3,0) := by
  exact checkMove (k:=5) big (3,6) (1,5) (3,0) (3,6) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_886 big),True.intro⟩
theorem cornerNode100_888 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (0,1) (3,0) := by
  exact checkMove (k:=5) big (3,6) (0,1) (3,0) (3,6) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_886 big),True.intro⟩
theorem cornerNode100_889 {n : ℕ} (big : 17<n) : Win n 7 (3,6) (1,2) (2,0) := by
  exact checkMove (k:=6) big (3,6) (1,2) (2,0) (3,6) (0,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_888 big),True.intro⟩
theorem cornerNode100_890 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (7,1) (3,0) := by
  exact checkMove (k:=3) big (2,5) (7,1) (3,0) (1,4) (7,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_72 big),⟨(cornerNode100_75 big),True.intro⟩⟩
theorem cornerNode100_891 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (7,1) (5,0) := by
  exact checkMove (k:=3) big (2,5) (7,1) (5,0) (1,4) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_75 big),True.intro⟩
theorem cornerNode100_892 {n : ℕ} (big : 17<n) : Win n 5 (3,6) (7,1) (4,0) := by
  exact checkMove (k:=4) big (3,6) (7,1) (4,0) (2,5) (7,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_890 big),⟨(cornerNode100_891 big),True.intro⟩⟩
theorem cornerNode100_893 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (2,1) (5,0) := by
  exact checkMove (k:=5) big (3,6) (2,1) (5,0) (3,6) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_892 big),True.intro⟩
theorem cornerNode100_894 {n : ℕ} (big : 17<n) : Win n 7 (3,6) (1,2) (4,0) := by
  exact checkMove (k:=6) big (3,6) (1,2) (4,0) (3,6) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_893 big),True.intro⟩
theorem cornerNode100_895 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (1,2) (2,0) := by
  exact checkMove (k:=4) big (3,4) (1,2) (2,0) (3,3) (1,2) [(3,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_588 big) (by decide : 3≤4)),True.intro⟩
theorem cornerNode100_896 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (2,1) (5,0) := by
  exact checkMove (k:=3) big (3,4) (2,1) (5,0) (3,4) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_193 big),True.intro⟩
theorem cornerNode100_897 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (1,2) (4,0) := by
  exact checkMove (k:=4) big (3,4) (1,2) (4,0) (3,4) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_896 big),True.intro⟩
theorem cornerNode100_898 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (1,2) (4,1) := by
  exact checkMove (k:=4) big (3,4) (1,2) (4,1) (4,3) (1,2) [(3,1),(4,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_521 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_147 big) (by decide : 3≤4)),⟨(cornerNode100_523 big),⟨(cornerNode100_527 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_899 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (1,2) (3,1) := by
  exact checkMove (k:=5) big (4,5) (1,2) (3,1) (3,4) (1,2) [(2,0),(4,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_895 big),⟨(cornerNode100_897 big),⟨(cornerNode100_898 big),True.intro⟩⟩⟩
theorem cornerNode100_900 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (2,1) (5,0) := by
  exact checkMove (k:=3) big (4,5) (2,1) (5,0) (5,4) (2,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_532 big),⟨(cornerNode100_537 big),True.intro⟩⟩
theorem cornerNode100_901 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (1,2) (4,0) := by
  exact checkMove (k:=5) big (4,5) (1,2) (4,0) (4,5) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_900 big) (by decide : 4≤5)),True.intro⟩
theorem cornerNode100_902 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (0,1) (4,0) := by
  exact checkMove (k:=4) big (4,5) (0,1) (4,0) (4,5) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_900 big),True.intro⟩
theorem cornerNode100_903 {n : ℕ} (big : 17<n) : Win n 1 (3,2) (8,1) (2,0) := by
  exact checkMove (k:=0) big (3,2) (8,1) (2,0) (3,2) (2,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_904 {n : ℕ} (big : 17<n) : Win n 1 (3,2) (8,1) (4,0) := by
  exact checkMove (k:=0) big (3,2) (8,1) (4,0) (3,2) (4,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_905 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (8,1) (3,0) := by
  exact checkMove (k:=1) big (4,3) (8,1) (3,0) (3,2) (8,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_903 big),⟨(cornerNode100_904 big),True.intro⟩⟩
theorem cornerNode100_906 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (8,1) (4,0) := by
  exact checkMove (k:=2) big (3,4) (8,1) (4,0) (4,3) (8,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_905 big),⟨(cornerNode100_667 big),True.intro⟩⟩
theorem cornerNode100_907 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (8,1) (6,0) := by
  exact checkMove (k:=2) big (3,4) (8,1) (6,0) (4,3) (8,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_667 big),True.intro⟩
theorem cornerNode100_908 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (8,1) (5,0) := by
  exact checkMove (k:=3) big (4,5) (8,1) (5,0) (3,4) (8,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_906 big),⟨(cornerNode100_907 big),True.intro⟩⟩
theorem cornerNode100_909 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (0,1) (6,0) := by
  exact checkMove (k:=4) big (4,5) (0,1) (6,0) (4,5) (8,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_908 big),True.intro⟩
theorem cornerNode100_910 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (1,2) (5,0) := by
  exact checkMove (k:=5) big (4,5) (1,2) (5,0) (4,5) (0,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_902 big),⟨(cornerNode100_909 big),True.intro⟩⟩
theorem cornerNode100_911 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (1,2) (5,1) := by
  exact checkMove (k:=5) big (4,5) (1,2) (5,1) (5,4) (1,2) [(4,0),(4,1),(5,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_641 big) (by decide : 4≤5)),⟨(cornerNode100_642 big),⟨(cornerNode100_660 big),⟨(cornerNode100_670 big),⟨(cornerNode100_694 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_912 {n : ℕ} (big : 17<n) : Win n 7 (3,6) (1,2) (4,1) := by
  exact checkMove (k:=6) big (3,6) (1,2) (4,1) (4,5) (1,2) [(3,1),(4,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_899 big),⟨(cornerNode100_901 big),⟨(cornerNode100_910 big),⟨(cornerNode100_911 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_913 {n : ℕ} (big : 17<n) : Win n 8 (3,6) (1,5) (3,1) := by
  exact checkMove (k:=7) big (3,6) (1,5) (3,1) (3,6) (1,2) [(2,0),(4,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_889 big),⟨(cornerNode100_894 big),⟨(cornerNode100_912 big),True.intro⟩⟩⟩
theorem cornerNode100_914 {n : ℕ} (big : 17<n) : Win n 5 (3,6) (4,1) (1,2) := by
  exact checkMove (k:=4) big (3,6) (4,1) (1,2) (3,6) (3,1) [(0,2),(0,3),(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_233 big),⟨(cornerNode100_238 big),⟨(cornerNode100_239 big),True.intro⟩⟩⟩
theorem cornerNode100_915 {n : ℕ} (big : 17<n) : Win n 3 (2,5) (3,2) (1,3) := by
  exact checkMove (k:=2) big (2,5) (3,2) (1,3) (1,5) (3,2) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_53 big),True.intro⟩
theorem cornerNode100_916 {n : ℕ} (big : 17<n) : Win n 4 (3,6) (3,2) (0,3) := by
  exact checkMove (k:=3) big (3,6) (3,2) (0,3) (2,5) (3,2) [(0,4),(1,3)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_104 big) (by decide : 1≤3)),⟨(cornerNode100_915 big),True.intro⟩⟩
theorem cornerNode100_917 {n : ℕ} (big : 17<n) : Win n 4 (3,6) (3,2) (0,4) := by
  exact checkMove (k:=3) big (3,6) (3,2) (0,4) (3,6) (1,2) [(0,5)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_236 big) (by decide : 2≤3)),True.intro⟩
theorem cornerNode100_918 {n : ℕ} (big : 17<n) : Win n 4 (3,6) (3,2) (2,4) := by
  exact checkMove (k:=3) big (3,6) (3,2) (2,4) (2,6) (3,2) [(1,3)]
    (by decide) (by decide) ⟨(cornerNode100_876 big),True.intro⟩
theorem cornerNode100_919 {n : ℕ} (big : 17<n) : Win n 5 (3,6) (4,1) (1,3) := by
  exact checkMove (k:=4) big (3,6) (4,1) (1,3) (3,6) (3,2) [(0,3),(0,4),(2,4)]
    (by decide) (by decide) ⟨(cornerNode100_916 big),⟨(cornerNode100_917 big),⟨(cornerNode100_918 big),True.intro⟩⟩⟩
theorem cornerNode100_920 {n : ℕ} (big : 17<n) : Win n 5 (3,6) (4,1) (3,3) := by
  exact checkMove (k:=4) big (3,6) (4,1) (3,3) (2,5) (4,1) [(2,2)]
    (by decide) (by decide) ⟨(cornerNode100_832 big),True.intro⟩
theorem cornerNode100_921 {n : ℕ} (big : 17<n) : Win n 7 (3,6) (5,1) (2,2) := by
  exact checkMove (k:=6) big (3,6) (5,1) (2,2) (3,6) (4,1) [(1,2),(1,3),(3,3)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_914 big) (by decide : 5≤6)),⟨(liftBudget (cornerNode100_919 big) (by decide : 5≤6)),⟨(liftBudget (cornerNode100_920 big) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem cornerNode100_922 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (3,1) (0,2) := by
  exact checkMove (k:=3) big (2,5) (3,1) (0,2) (1,4) (3,1) [(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_81 big),True.intro⟩
theorem cornerNode100_923 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (3,1) (2,3) := by
  exact checkMove (k:=3) big (2,5) (3,1) (2,3) (1,5) (3,1) [(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_29 big),True.intro⟩
theorem cornerNode100_924 {n : ℕ} (big : 17<n) : Win n 5 (3,6) (3,1) (1,2) := by
  exact checkMove (k:=4) big (3,6) (3,1) (1,2) (2,5) (3,1) [(0,2),(0,3),(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_922 big),⟨(liftBudget (cornerNode100_19 big) (by decide : 2≤4)),⟨(cornerNode100_923 big),True.intro⟩⟩⟩
theorem cornerNode100_925 {n : ℕ} (big : 17<n) : Win n 4 (3,6) (3,1) (1,4) := by
  exact checkMove (k:=3) big (3,6) (3,1) (1,4) (3,6) (3,3) [(0,4),(0,5)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_249 big) (by decide : 2≤3)),⟨(cornerNode100_252 big),True.intro⟩⟩
theorem cornerNode100_926 {n : ℕ} (big : 17<n) : Win n 5 (3,6) (3,1) (2,4) := by
  exact checkMove (k:=4) big (3,6) (3,1) (2,4) (2,6) (3,1) [(1,4),(2,3)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_875 big) (by decide : 3≤4)),⟨(cornerNode100_121 big),True.intro⟩⟩
theorem cornerNode100_927 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (5,1) (2,3) := by
  exact checkMove (k:=5) big (3,6) (5,1) (2,3) (3,6) (3,1) [(1,2),(1,4),(2,4)]
    (by decide) (by decide) ⟨(cornerNode100_924 big),⟨(liftBudget (cornerNode100_925 big) (by decide : 4≤5)),⟨(cornerNode100_926 big),True.intro⟩⟩⟩
theorem cornerNode100_928 {n : ℕ} (big : 17<n) : Win n 7 (3,6) (5,1) (4,3) := by
  exact checkMove (k:=6) big (3,6) (5,1) (4,3) (3,5) (5,1) [(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_880 big),True.intro⟩
theorem cornerNode100_929 {n : ℕ} (big : 17<n) : Win n 8 (3,6) (1,5) (3,2) := by
  exact checkMove (k:=7) big (3,6) (1,5) (3,2) (3,6) (5,1) [(2,2),(2,3),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_921 big),⟨(liftBudget (cornerNode100_927 big) (by decide : 6≤7)),⟨(cornerNode100_928 big),True.intro⟩⟩⟩
theorem cornerNode100_930 {n : ℕ} (big : 17<n) : Win n 5 (3,6) (1,5) (3,4) := by
  exact checkMove (k:=4) big (3,6) (1,5) (3,4) (3,6) (4,2) [(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_220 big),True.intro⟩
theorem cornerNode100_931 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (1,1) (4,0) := by
  exact checkMove (k:=4) big (4,6) (1,1) (4,0) (4,5) (1,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_884 big),⟨(cornerNode100_885 big),True.intro⟩⟩
theorem cornerNode100_932 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (1,5) (3,0) := by
  exact checkMove (k:=5) big (4,6) (1,5) (3,0) (4,6) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_931 big),True.intro⟩
theorem cornerNode100_933 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (0,1) (3,0) := by
  exact checkMove (k:=5) big (4,6) (0,1) (3,0) (4,6) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_931 big),True.intro⟩
theorem cornerNode100_934 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (1,2) (2,0) := by
  exact checkMove (k:=6) big (4,6) (1,2) (2,0) (4,6) (0,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_933 big),True.intro⟩
theorem cornerNode100_935 {n : ℕ} (big : 17<n) : Win n 4 (5,5) (2,1) (4,0) := by
  exact checkMove (k:=3) big (5,5) (2,1) (4,0) (4,4) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_544 big),True.intro⟩
theorem cornerNode100_936 {n : ℕ} (big : 17<n) : Win n 4 (5,5) (2,1) (6,0) := by
  exact checkMove (k:=3) big (5,5) (2,1) (6,0) (6,4) (2,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_631 big),⟨(cornerNode100_636 big),True.intro⟩⟩
theorem cornerNode100_937 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (2,1) (5,0) := by
  exact checkMove (k:=4) big (4,6) (2,1) (5,0) (5,5) (2,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_935 big),⟨(cornerNode100_936 big),True.intro⟩⟩
theorem cornerNode100_938 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (1,2) (4,0) := by
  exact checkMove (k:=6) big (4,6) (1,2) (4,0) (4,6) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_937 big) (by decide : 5≤6)),True.intro⟩
theorem cornerNode100_939 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (1,2) (4,1) := by
  exact checkMove (k:=6) big (4,6) (1,2) (4,1) (4,5) (1,2) [(3,1),(4,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_899 big),⟨(cornerNode100_901 big),⟨(cornerNode100_910 big),⟨(cornerNode100_911 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_940 {n : ℕ} (big : 17<n) : Win n 8 (4,6) (1,5) (3,1) := by
  exact checkMove (k:=7) big (4,6) (1,5) (3,1) (4,6) (1,2) [(2,0),(4,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_934 big),⟨(cornerNode100_938 big),⟨(cornerNode100_939 big),True.intro⟩⟩⟩
theorem cornerNode100_941 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (3,1) (0,2) := by
  exact checkMove (k:=4) big (4,6) (3,1) (0,2) (3,5) (3,1) [(0,3),(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_275 big),⟨(liftBudget (cornerNode100_276 big) (by decide : 3≤4)),True.intro⟩⟩
theorem cornerNode100_942 {n : ℕ} (big : 17<n) : Win n 2 (3,5) (1,1) (0,3) := by
  exact checkMove (k:=1) big (3,5) (1,1) (0,3) (2,4) (1,1) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_24 big),True.intro⟩
theorem cornerNode100_943 {n : ℕ} (big : 17<n) : Win n 1 (2,5) (1,1) (0,6) := by
  exact checkMove (k:=0) big (2,5) (1,1) (0,6) (2,5) (1,6) []
    (by decide) (by decide) True.intro
theorem cornerNode100_944 {n : ℕ} (big : 17<n) : Win n 2 (3,5) (1,1) (0,5) := by
  exact checkMove (k:=1) big (3,5) (1,1) (0,5) (2,5) (1,1) [(0,4),(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_18 big),⟨(cornerNode100_943 big),True.intro⟩⟩
theorem cornerNode100_945 {n : ℕ} (big : 17<n) : Win n 3 (4,6) (1,1) (0,4) := by
  exact checkMove (k:=2) big (4,6) (1,1) (0,4) (3,5) (1,1) [(0,3),(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_942 big),⟨(cornerNode100_944 big),True.intro⟩⟩
theorem cornerNode100_946 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (3,1) (0,3) := by
  exact checkMove (k:=4) big (4,6) (3,1) (0,3) (4,6) (1,1) [(0,4)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_945 big) (by decide : 3≤4)),True.intro⟩
theorem cornerNode100_947 {n : ℕ} (big : 17<n) : Win n 2 (3,5) (3,3) (0,4) := by
  exact checkMove (k:=1) big (3,5) (3,3) (0,4) (2,5) (3,3) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_100 big),True.intro⟩
theorem cornerNode100_948 {n : ℕ} (big : 17<n) : Win n 3 (3,5) (3,3) (0,5) := by
  exact checkMove (k:=2) big (3,5) (3,3) (0,5) (2,5) (3,3) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_251 big),True.intro⟩
theorem cornerNode100_949 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (3,1) (1,4) := by
  exact checkMove (k:=3) big (3,5) (3,1) (1,4) (3,5) (3,3) [(0,4),(0,5)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_947 big) (by decide : 2≤3)),⟨(cornerNode100_948 big),True.intro⟩⟩
theorem cornerNode100_950 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (3,1) (2,3) := by
  exact checkMove (k:=4) big (4,6) (3,1) (2,3) (3,5) (3,1) [(1,2),(1,4)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_276 big) (by decide : 3≤4)),⟨(cornerNode100_949 big),True.intro⟩⟩
theorem cornerNode100_951 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (4,1) (1,2) := by
  exact checkMove (k:=5) big (4,6) (4,1) (1,2) (4,6) (3,1) [(0,2),(0,3),(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_941 big),⟨(cornerNode100_946 big),⟨(cornerNode100_950 big),True.intro⟩⟩⟩
theorem cornerNode100_952 {n : ℕ} (big : 17<n) : Win n 4 (4,6) (1,0) (0,3) := by
  exact checkMove (k:=3) big (4,6) (1,0) (0,3) (4,6) (1,1) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_945 big),True.intro⟩
theorem cornerNode100_953 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (2,1) (0,2) := by
  exact checkMove (k:=4) big (4,6) (2,1) (0,2) (4,6) (1,0) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_952 big),True.intro⟩
theorem cornerNode100_954 {n : ℕ} (big : 17<n) : Win n 1 (2,6) (1,2) (0,7) := by
  simpa [Prod.swap] using (p1251 big)
theorem cornerNode100_956 {n : ℕ} (big : 17<n) : Win n 3 (4,6) (1,2) (0,5) := by
  simpa [Prod.swap] using (p1354 big)
theorem cornerNode100_957 {n : ℕ} (big : 17<n) : Win n 4 (4,6) (2,1) (0,4) := by
  exact checkMove (k:=3) big (4,6) (2,1) (0,4) (4,6) (1,2) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_956 big),True.intro⟩
theorem cornerNode100_958 {n : ℕ} (big : 17<n) : Win n 1 (2,4) (7,6) (0,4) := by
  exact checkMove (k:=0) big (2,4) (7,6) (0,4) (2,4) (0,6) []
    (by decide) (by decide) True.intro
theorem cornerNode100_959 {n : ℕ} (big : 17<n) : Win n 2 (2,4) (2,1) (0,5) := by
  exact checkMove (k:=1) big (2,4) (2,1) (0,5) (2,4) (7,6) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_958 big),True.intro⟩
theorem cornerNode100_960 {n : ℕ} (big : 17<n) : Win n 3 (3,5) (2,1) (0,4) := by
  exact checkMove (k:=2) big (3,5) (2,1) (0,4) (2,4) (2,1) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_959 big),True.intro⟩
theorem cornerNode100_961 {n : ℕ} (big : 17<n) : Win n 1 (2,5) (8,7) (0,5) := by
  exact checkMove (k:=0) big (2,5) (8,7) (0,5) (2,5) (0,7) []
    (by decide) (by decide) True.intro
theorem cornerNode100_962 {n : ℕ} (big : 17<n) : Win n 2 (2,5) (2,1) (0,6) := by
  exact checkMove (k:=1) big (2,5) (2,1) (0,6) (2,5) (8,7) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_961 big),True.intro⟩
theorem cornerNode100_963 {n : ℕ} (big : 17<n) : Win n 3 (3,5) (2,1) (0,5) := by
  exact checkMove (k:=2) big (3,5) (2,1) (0,5) (2,5) (2,1) [(0,4),(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_864 big),⟨(cornerNode100_962 big),True.intro⟩⟩
theorem cornerNode100_964 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (2,1) (1,3) := by
  exact checkMove (k:=3) big (3,5) (2,1) (1,3) (2,5) (2,1) [(0,2),(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_862 big),⟨(liftBudget (cornerNode100_864 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_965 {n : ℕ} (big : 17<n) : Win n 3 (3,5) (1,0) (0,4) := by
  exact checkMove (k:=2) big (3,5) (1,0) (0,4) (3,5) (1,2) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_303 big),True.intro⟩
theorem cornerNode100_968 {n : ℕ} (big : 17<n) : Win n 2 (3,5) (1,3) (0,6) := by
  simpa [Prod.swap] using (p1305 big)
theorem cornerNode100_969 {n : ℕ} (big : 17<n) : Win n 3 (3,5) (1,0) (0,5) := by
  exact checkMove (k:=2) big (3,5) (1,0) (0,5) (3,5) (1,3) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_968 big),True.intro⟩
theorem cornerNode100_970 {n : ℕ} (big : 17<n) : Win n 1 (2,5) (1,8) (0,4) := by
  simpa [Prod.swap] using (p1517 big)
theorem cornerNode100_971 {n : ℕ} (big : 17<n) : Win n 1 (2,5) (1,8) (0,6) := by
  simpa [Prod.swap] using (p1518 big)
theorem cornerNode100_972 {n : ℕ} (big : 17<n) : Win n 2 (3,5) (1,8) (0,5) := by
  simpa [Prod.swap] using (p1519 big)
theorem cornerNode100_973 {n : ℕ} (big : 17<n) : Win n 3 (3,5) (1,0) (0,6) := by
  exact checkMove (k:=2) big (3,5) (1,0) (0,6) (3,5) (1,8) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_972 big),True.intro⟩
theorem cornerNode100_974 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (2,1) (1,5) := by
  exact checkMove (k:=3) big (3,5) (2,1) (1,5) (3,5) (1,0) [(0,4),(0,5),(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_965 big),⟨(cornerNode100_969 big),⟨(cornerNode100_973 big),True.intro⟩⟩⟩
theorem cornerNode100_975 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (2,1) (1,4) := by
  exact checkMove (k:=4) big (4,6) (2,1) (1,4) (3,5) (2,1) [(0,4),(0,5),(1,3),(1,5)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_960 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_963 big) (by decide : 3≤4)),⟨(cornerNode100_964 big),⟨(cornerNode100_974 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_976 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (4,1) (1,3) := by
  exact checkMove (k:=5) big (4,6) (4,1) (1,3) (4,6) (2,1) [(0,2),(0,4),(1,4)]
    (by decide) (by decide) ⟨(cornerNode100_953 big),⟨(liftBudget (cornerNode100_957 big) (by decide : 4≤5)),⟨(cornerNode100_975 big),True.intro⟩⟩⟩
theorem cornerNode100_977 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (4,1) (2,2) := by
  exact checkMove (k:=3) big (3,5) (4,1) (2,2) (2,4) (4,1) [(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_831 big),True.intro⟩
theorem cornerNode100_978 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (4,1) (3,3) := by
  exact checkMove (k:=4) big (4,6) (4,1) (3,3) (3,5) (4,1) [(2,2)]
    (by decide) (by decide) ⟨(cornerNode100_977 big),True.intro⟩
theorem cornerNode100_979 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (5,1) (2,2) := by
  exact checkMove (k:=6) big (4,6) (5,1) (2,2) (4,6) (4,1) [(1,2),(1,3),(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_951 big),⟨(cornerNode100_976 big),⟨(liftBudget (cornerNode100_978 big) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem cornerNode100_980 {n : ℕ} (big : 17<n) : Win n 3 (2,4) (3,1) (1,2) := by
  exact checkMove (k:=2) big (2,4) (3,1) (1,2) (1,4) (3,1) [(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_21 big),True.intro⟩
theorem cornerNode100_981 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (3,1) (0,2) := by
  exact checkMove (k:=3) big (3,5) (3,1) (0,2) (2,4) (3,1) [(0,3),(1,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_80 big) (by decide : 1≤3)),⟨(cornerNode100_980 big),True.intro⟩⟩
theorem cornerNode100_982 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (3,1) (2,3) := by
  exact checkMove (k:=3) big (3,5) (3,1) (2,3) (2,5) (3,1) [(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_22 big),True.intro⟩
theorem cornerNode100_983 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (3,1) (1,2) := by
  exact checkMove (k:=4) big (4,6) (3,1) (1,2) (3,5) (3,1) [(0,2),(0,3),(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_981 big),⟨(cornerNode100_275 big),⟨(cornerNode100_982 big),True.intro⟩⟩⟩

#print axioms cornerNode100_983
end OMA.S_oeis_a225551.SolUpper100
