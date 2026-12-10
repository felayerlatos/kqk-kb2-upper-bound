import SolRing
import U100CornerPart00
import U100CornerPart01
import U100CornerPart02
import U100CornerPart03
import U100CornerPart04
import U100CornerPart05
import U100CornerPart07
import U100CornerPart08
import U100CornerPart09
import U100CornerPart10
import U100Track

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolHandoff.RingCert
set_option maxHeartbeats 3000000
set_option linter.unnecessarySeqFocus false

theorem cornerNode100_2733 {n : ℕ} (big : 17<n) : Win n 5 (6,6) (4,1) (7,0) := by
  exact checkMove (k:=4) big (6,6) (4,1) (7,0) (7,5) (4,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2725 big),⟨(cornerNode100_2732 big),True.intro⟩⟩
theorem cornerNode100_2734 {n : ℕ} (big : 17<n) : Win n 6 (6,6) (3,2) (6,0) := by
  exact checkMove (k:=5) big (6,6) (3,2) (6,0) (6,6) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2733 big),True.intro⟩
theorem cornerNode100_2735 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (3,2) (5,1) := by
  exact checkMove (k:=5) big (6,5) (3,2) (5,1) (5,4) (3,2) [(4,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1364 big) (by decide : 4≤5)),⟨(cornerNode100_1371 big),⟨(cornerNode100_1372 big),True.intro⟩⟩⟩
theorem cornerNode100_2736 {n : ℕ} (big : 17<n) : Win n 5 (6,5) (3,2) (6,0) := by
  exact checkMove (k:=4) big (6,5) (3,2) (6,0) (6,5) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_652 big),True.intro⟩
theorem cornerNode100_2737 {n : ℕ} (big : 17<n) : Win n 5 (6,5) (2,1) (8,0) := by
  exact checkMove (k:=4) big (6,5) (2,1) (8,0) (6,5) (10,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2518 big),True.intro⟩
theorem cornerNode100_2738 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (3,2) (7,0) := by
  exact checkMove (k:=5) big (6,5) (3,2) (7,0) (6,5) (2,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_637 big) (by decide : 4≤5)),⟨(cornerNode100_2737 big),True.intro⟩⟩
theorem cornerNode100_2739 {n : ℕ} (big : 17<n) : Win n 4 (7,4) (3,2) (6,0) := by
  exact checkMove (k:=3) big (7,4) (3,2) (6,0) (7,4) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2531 big),True.intro⟩
theorem cornerNode100_2740 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (3,2) (6,1) := by
  exact checkMove (k:=4) big (7,4) (3,2) (6,1) (6,3) (3,2) [(5,1),(6,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_785 big),⟨(liftBudget (cornerNode100_678 big) (by decide : 3≤4)),⟨(cornerNode100_786 big),⟨(cornerNode100_790 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2741 {n : ℕ} (big : 17<n) : Win n 4 (7,4) (3,2) (7,0) := by
  exact checkMove (k:=3) big (7,4) (3,2) (7,0) (7,4) (2,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2112 big),⟨(cornerNode100_2117 big),True.intro⟩⟩
theorem cornerNode100_2742 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (3,2) (8,0) := by
  exact checkMove (k:=4) big (7,4) (3,2) (8,0) (7,4) (9,2) [(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_2545 big),True.intro⟩
theorem cornerNode100_2743 {n : ℕ} (big : 17<n) : Win n 4 (8,3) (3,2) (7,0) := by
  exact checkMove (k:=3) big (8,3) (3,2) (7,0) (8,3) (6,2) [(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_2547 big),True.intro⟩
theorem cornerNode100_2744 {n : ℕ} (big : 17<n) : Win n 4 (8,3) (3,2) (7,1) := by
  exact checkMove (k:=3) big (8,3) (3,2) (7,1) (8,3) (5,2) [(6,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_2521 big),⟨(cornerNode100_2524 big),⟨(cornerNode100_2527 big),True.intro⟩⟩⟩
theorem cornerNode100_2745 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (3,2) (7,0) := by
  exact checkMove (k:=0) big (8,2) (3,2) (7,0) (8,2) (5,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2746 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (10,9) (8,0) := by
  exact checkMove (k:=0) big (8,2) (10,9) (8,0) (8,2) (1,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2747 {n : ℕ} (big : 17<n) : Win n 2 (8,2) (3,2) (9,0) := by
  exact checkMove (k:=1) big (8,2) (3,2) (9,0) (8,2) (10,9) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2746 big),True.intro⟩
theorem cornerNode100_2748 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (3,2) (8,0) := by
  exact checkMove (k:=2) big (8,3) (3,2) (8,0) (8,2) (3,2) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2745 big) (by decide : 1≤2)),⟨(cornerNode100_2747 big),True.intro⟩⟩
theorem cornerNode100_2749 {n : ℕ} (big : 17<n) : Win n 4 (8,3) (3,2) (9,0) := by
  exact checkMove (k:=3) big (8,3) (3,2) (9,0) (8,3) (10,2) [(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_2558 big),True.intro⟩
theorem cornerNode100_2750 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (10,9) (8,0) := by
  exact checkMove (k:=2) big (8,3) (10,9) (8,0) (8,3) (10,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2555 big),True.intro⟩
theorem cornerNode100_2751 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (10,9) (8,1) := by
  exact checkMove (k:=2) big (8,3) (10,9) (8,1) (8,3) (10,1) [(7,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2555 big),⟨(cornerNode100_2557 big),True.intro⟩⟩
theorem cornerNode100_2752 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (10,9) (9,0) := by
  exact checkMove (k:=1) big (8,3) (10,9) (9,0) (8,2) (10,9) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2746 big),True.intro⟩
theorem cornerNode100_2753 {n : ℕ} (big : 17<n) : Win n 4 (8,3) (3,2) (9,1) := by
  exact checkMove (k:=3) big (8,3) (3,2) (9,1) (8,3) (10,9) [(8,0),(8,1),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2750 big),⟨(cornerNode100_2751 big),⟨(liftBudget (cornerNode100_2752 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_2754 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (3,2) (8,1) := by
  exact checkMove (k:=4) big (7,4) (3,2) (8,1) (8,3) (3,2) [(7,0),(7,1),(8,0),(9,0),(9,1)]
    (by decide) (by decide) ⟨(cornerNode100_2743 big),⟨(cornerNode100_2744 big),⟨(liftBudget (cornerNode100_2748 big) (by decide : 3≤4)),⟨(cornerNode100_2749 big),⟨(cornerNode100_2753 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_2755 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (3,2) (7,1) := by
  exact checkMove (k:=5) big (6,5) (3,2) (7,1) (7,4) (3,2) [(6,0),(6,1),(7,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2739 big) (by decide : 4≤5)),⟨(cornerNode100_2740 big),⟨(liftBudget (cornerNode100_2741 big) (by decide : 4≤5)),⟨(cornerNode100_2742 big),⟨(cornerNode100_2754 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_2756 {n : ℕ} (big : 17<n) : Win n 7 (6,6) (3,2) (6,1) := by
  exact checkMove (k:=6) big (6,6) (3,2) (6,1) (6,5) (3,2) [(5,1),(6,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_2735 big),⟨(liftBudget (cornerNode100_2736 big) (by decide : 5≤6)),⟨(cornerNode100_2738 big),⟨(cornerNode100_2755 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2757 {n : ℕ} (big : 17<n) : Win n 8 (6,6) (2,3) (5,1) := by
  exact checkMove (k:=7) big (6,6) (2,3) (5,1) (6,6) (3,2) [(4,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2724 big) (by decide : 6≤7)),⟨(liftBudget (cornerNode100_2734 big) (by decide : 6≤7)),⟨(cornerNode100_2756 big),True.intro⟩⟩⟩
theorem cornerNode100_2758 {n : ℕ} (big : 17<n) : Win n 5 (5,5) (7,3) (5,0) := by
  exact checkMove (k:=4) big (5,5) (7,3) (5,0) (5,5) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2364 big),True.intro⟩
theorem cornerNode100_2759 {n : ℕ} (big : 17<n) : Win n 2 (3,2) (7,3) (2,0) := by
  exact checkMove (k:=1) big (3,2) (7,3) (2,0) (3,2) (1,3) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_390 big),True.intro⟩
theorem cornerNode100_2760 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (7,3) (3,0) := by
  exact checkMove (k:=2) big (4,3) (7,3) (3,0) (3,2) (7,3) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_2759 big),True.intro⟩
theorem cornerNode100_2761 {n : ℕ} (big : 17<n) : Win n 1 (4,2) (2,8) (4,0) := by
  simpa [Prod.swap] using (p970 big)
theorem cornerNode100_2762 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (2,8) (3,0) := by
  exact checkMove (k:=1) big (4,3) (2,8) (3,0) (4,2) (2,8) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2761 big),True.intro⟩
theorem cornerNode100_2763 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (2,8) (4,0) := by
  exact checkMove (k:=2) big (4,3) (2,8) (4,0) (4,3) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_152 big),True.intro⟩
theorem cornerNode100_2764 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (2,8) (4,1) := by
  exact checkMove (k:=2) big (4,3) (2,8) (4,1) (4,3) (2,1) [(4,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_149 big),⟨(cornerNode100_152 big),True.intro⟩⟩
theorem cornerNode100_2765 {n : ℕ} (big : 17<n) : Win n 4 (4,3) (7,3) (3,1) := by
  exact checkMove (k:=3) big (4,3) (7,3) (3,1) (4,3) (2,8) [(3,0),(4,0),(4,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2762 big) (by decide : 2≤3)),⟨(cornerNode100_2763 big),⟨(cornerNode100_2764 big),True.intro⟩⟩⟩
theorem cornerNode100_2766 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (7,3) (5,0) := by
  simpa [Prod.swap] using (p364 big)
theorem cornerNode100_2767 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (7,3) (4,1) := by
  exact checkMove (k:=4) big (4,4) (7,3) (4,1) (4,3) (7,3) [(3,0),(3,1),(5,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2760 big) (by decide : 3≤4)),⟨(cornerNode100_2765 big),⟨(liftBudget (cornerNode100_2766 big) (by decide : 3≤4)),True.intro⟩⟩⟩
theorem cornerNode100_2768 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (7,3) (4,2) := by
  exact checkMove (k:=4) big (4,4) (7,3) (4,2) (4,4) (4,3) [(3,1),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_500 big),⟨(cornerNode100_506 big),True.intro⟩⟩
theorem cornerNode100_2769 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (7,3) (6,0) := by
  simpa [Prod.swap] using (p365 big)
theorem cornerNode100_2770 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (7,3) (6,1) := by
  simpa [Prod.swap] using (liftBudget (swapWin (p1765 big)) (by decide : 4≤5))
theorem cornerNode100_2771 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (7,3) (5,2) := by
  exact checkMove (k:=5) big (5,5) (7,3) (5,2) (4,4) (7,3) [(4,1),(4,2),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_2767 big),⟨(cornerNode100_2768 big),⟨(cornerNode100_2770 big),True.intro⟩⟩⟩
theorem cornerNode100_2772 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (7,1) (4,0) := by
  simpa [Prod.swap] using (liftBudget (swapWin (p1768 big)) (by decide : 3≤4))
theorem cornerNode100_2773 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (7,3) (5,0) := by
  exact checkMove (k:=4) big (4,4) (7,3) (5,0) (4,4) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2772 big),True.intro⟩
theorem cornerNode100_2774 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (7,3) (6,0) := by
  exact checkMove (k:=5) big (5,5) (7,3) (6,0) (4,4) (7,3) [(5,0),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_2773 big),⟨(cornerNode100_2770 big),True.intro⟩⟩
theorem cornerNode100_2775 {n : ℕ} (big : 17<n) : Win n 7 (5,5) (2,3) (6,1) := by
  exact checkMove (k:=6) big (5,5) (2,3) (6,1) (5,5) (7,3) [(5,0),(5,2),(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2758 big) (by decide : 5≤6)),⟨(cornerNode100_2771 big),⟨(cornerNode100_2774 big),True.intro⟩⟩⟩
theorem cornerNode100_2792 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (6,3) (4,0) := by
  simpa [Prod.swap] using (p936 big)
theorem cornerNode100_2793 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (6,3) (5,0) := by
  simpa [Prod.swap] using (p937 big)
theorem cornerNode100_2799 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (8,3) (6,0) := by
  simpa [Prod.swap] using (p944 big)
theorem cornerNode100_2804 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (8,3) (5,1) := by
  simpa [Prod.swap] using (p945 big)
theorem cornerNode100_2805 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (8,3) (4,0) := by
  simpa [Prod.swap] using (p929 big)
theorem cornerNode100_2810 {n : ℕ} (big : 17<n) : Win n 4 (5,3) (8,3) (4,1) := by
  simpa [Prod.swap] using (p928 big)
theorem cornerNode100_2811 {n : ℕ} (big : 17<n) : Win n 4 (5,3) (8,3) (6,0) := by
  simpa [Prod.swap] using (liftBudget (p23 big) (by decide : 3≤4))
theorem cornerNode100_2813 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (8,3) (5,2) := by
  simpa [Prod.swap] using (p931 big)
theorem cornerNode100_2816 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (8,3) (7,1) := by
  simpa [Prod.swap] using (p952 big)
theorem cornerNode100_2817 {n : ℕ} (big : 17<n) : Win n 7 (5,5) (2,3) (6,2) := by
  exact checkMove (k:=6) big (5,5) (2,3) (6,2) (5,5) (8,3) [(5,1),(5,2),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_2804 big),⟨(cornerNode100_2813 big),⟨(cornerNode100_2816 big),True.intro⟩⟩⟩
theorem cornerNode100_2818 {n : ℕ} (big : 17<n) : Win n 8 (6,6) (2,3) (5,2) := by
  exact checkMove (k:=7) big (6,6) (2,3) (5,2) (5,5) (2,3) [(4,2),(5,1),(6,1),(6,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2457 big) (by decide : 6≤7)),⟨(liftBudget (cornerNode100_2645 big) (by decide : 6≤7)),⟨(cornerNode100_2775 big),⟨(cornerNode100_2817 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2819 {n : ℕ} (big : 17<n) : Win n 9 (6,6) (2,6) (4,2) := by
  exact checkMove (k:=8) big (6,6) (2,6) (4,2) (6,6) (2,3) [(3,1),(5,1),(5,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2723 big) (by decide : 7≤8)),⟨(cornerNode100_2757 big),⟨(cornerNode100_2818 big),True.intro⟩⟩⟩
theorem cornerNode100_2820 {n : ℕ} (big : 17<n) : Win n 9 (6,6) (2,6) (4,3) := by
  exact checkMove (k:=8) big (6,6) (2,6) (4,3) (6,6) (2,4) [(3,2),(5,2),(5,3)]
    (by decide) (by decide) ⟨(cornerNode100_2474 big),⟨(cornerNode100_2635 big),⟨(cornerNode100_2637 big),True.intro⟩⟩⟩
theorem cornerNode100_2821 {n : ℕ} (big : 17<n) : Win n 10 (7,7) (2,6) (3,3) := by
  exact checkMove (k:=9) big (7,7) (2,6) (3,3) (6,6) (2,6) [(3,2),(3,4),(4,2),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_2683 big),⟨(cornerNode100_2722 big),⟨(cornerNode100_2819 big),⟨(cornerNode100_2820 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2822 {n : ℕ} (big : 17<n) : Win n 6 (4,4) (2,6) (3,1) := by
  exact checkMove (k:=5) big (4,4) (2,6) (3,1) (4,3) (2,6) [(3,0),(4,0),(4,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1858 big) (by decide : 2≤5)),⟨(liftBudget (cornerNode100_1859 big) (by decide : 3≤5)),⟨(cornerNode100_1864 big),True.intro⟩⟩⟩
theorem cornerNode100_2823 {n : ℕ} (big : 17<n) : Win n 6 (4,4) (2,6) (4,1) := by
  exact checkMove (k:=5) big (4,4) (2,6) (4,1) (4,4) (2,2) [(3,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1258 big) (by decide : 4≤5)),⟨(cornerNode100_1265 big),⟨(cornerNode100_1272 big),True.intro⟩⟩⟩
theorem cornerNode100_2824 {n : ℕ} (big : 17<n) : Win n 7 (4,4) (2,6) (4,2) := by
  exact checkMove (k:=6) big (4,4) (2,6) (4,2) (4,4) (2,1) [(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_2718 big),True.intro⟩
theorem cornerNode100_2825 {n : ℕ} (big : 17<n) : Win n 8 (5,5) (2,6) (3,2) := by
  exact checkMove (k:=7) big (5,5) (2,6) (3,2) (4,4) (2,6) [(3,1),(4,1),(4,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2822 big) (by decide : 6≤7)),⟨(liftBudget (cornerNode100_2823 big) (by decide : 6≤7)),⟨(cornerNode100_2824 big),True.intro⟩⟩⟩
theorem cornerNode100_2826 {n : ℕ} (big : 17<n) : Win n 6 (5,4) (2,5) (3,2) := by
  exact checkMove (k:=5) big (5,4) (2,5) (3,2) (5,4) (2,4) [(3,1),(4,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_802 big) (by decide : 4≤5)),⟨(cornerNode100_808 big),True.intro⟩⟩
theorem cornerNode100_2827 {n : ℕ} (big : 17<n) : Win n 6 (5,4) (2,5) (4,2) := by
  exact checkMove (k:=5) big (5,4) (2,5) (4,2) (5,4) (2,2) [(4,1),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_713 big) (by decide : 4≤5)),⟨(cornerNode100_1406 big),True.intro⟩⟩
theorem cornerNode100_2828 {n : ℕ} (big : 17<n) : Win n 7 (5,4) (2,6) (3,3) := by
  exact checkMove (k:=6) big (5,4) (2,6) (3,3) (5,4) (2,5) [(3,2),(4,2)]
    (by decide) (by decide) ⟨(cornerNode100_2826 big),⟨(cornerNode100_2827 big),True.intro⟩⟩
theorem cornerNode100_2829 {n : ℕ} (big : 17<n) : Win n 8 (5,5) (2,6) (3,4) := by
  exact checkMove (k:=7) big (5,5) (2,6) (3,4) (5,4) (2,6) [(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_2828 big),True.intro⟩
theorem cornerNode100_2830 {n : ℕ} (big : 17<n) : Win n 7 (5,5) (2,6) (4,2) := by
  exact checkMove (k:=6) big (5,5) (2,6) (4,2) (5,5) (2,3) [(3,1),(5,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_2644 big),⟨(cornerNode100_2645 big),⟨(cornerNode100_2472 big),True.intro⟩⟩⟩
theorem cornerNode100_2831 {n : ℕ} (big : 17<n) : Win n 9 (6,6) (2,6) (3,3) := by
  exact checkMove (k:=8) big (6,6) (2,6) (3,3) (5,5) (2,6) [(3,2),(3,4),(4,2),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_2825 big),⟨(cornerNode100_2829 big),⟨(liftBudget (cornerNode100_2830 big) (by decide : 7≤8)),⟨(liftBudget (cornerNode100_2721 big) (by decide : 7≤8)),True.intro⟩⟩⟩⟩
theorem cornerNode100_2832 {n : ℕ} (big : 17<n) : Win n 8 (6,5) (2,6) (3,4) := by
  exact checkMove (k:=7) big (6,5) (2,6) (3,4) (5,4) (2,6) [(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_2828 big),True.intro⟩
theorem cornerNode100_2833 {n : ℕ} (big : 17<n) : Win n 9 (6,6) (2,6) (4,5) := by
  exact checkMove (k:=8) big (6,6) (2,6) (4,5) (6,5) (2,6) [(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_2832 big),True.intro⟩
theorem cornerNode100_2834 {n : ℕ} (big : 17<n) : Win n 10 (7,7) (2,6) (3,4) := by
  exact checkMove (k:=9) big (7,7) (2,6) (3,4) (6,6) (2,6) [(3,3),(4,3),(4,5)]
    (by decide) (by decide) ⟨(cornerNode100_2831 big),⟨(cornerNode100_2820 big),⟨(cornerNode100_2833 big),True.intro⟩⟩⟩
theorem cornerNode100_2835 {n : ℕ} (big : 17<n) : Win n 5 (7,6) (0,1) (2,0) := by
  exact checkMove (k:=4) big (7,6) (0,1) (2,0) (6,5) (0,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_606 big),True.intro⟩
theorem cornerNode100_2836 {n : ℕ} (big : 17<n) : Win n 4 (6,5) (0,1) (5,0) := by
  exact checkMove (k:=3) big (6,5) (0,1) (5,0) (5,4) (0,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_605 big),⟨(cornerNode100_659 big),True.intro⟩⟩
theorem cornerNode100_2837 {n : ℕ} (big : 17<n) : Win n 5 (7,6) (0,1) (4,0) := by
  exact checkMove (k:=4) big (7,6) (0,1) (4,0) (6,5) (0,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_606 big),⟨(cornerNode100_2836 big),True.intro⟩⟩
theorem cornerNode100_2838 {n : ℕ} (big : 17<n) : Win n 6 (8,7) (0,1) (3,0) := by
  exact checkMove (k:=5) big (8,7) (0,1) (3,0) (7,6) (0,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2835 big),⟨(cornerNode100_2837 big),True.intro⟩⟩
theorem cornerNode100_2839 {n : ℕ} (big : 17<n) : Win n 7 (8,7) (7,1) (2,0) := by
  exact checkMove (k:=6) big (8,7) (7,1) (2,0) (8,7) (0,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_2838 big),True.intro⟩
theorem cornerNode100_2840 {n : ℕ} (big : 17<n) : Win n 5 (7,6) (2,1) (4,0) := by
  exact checkMove (k:=4) big (7,6) (2,1) (4,0) (6,5) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_614 big),True.intro⟩
theorem cornerNode100_2841 {n : ℕ} (big : 17<n) : Win n 5 (7,6) (2,1) (6,0) := by
  exact checkMove (k:=4) big (7,6) (2,1) (6,0) (6,5) (2,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_614 big),⟨(cornerNode100_2118 big),True.intro⟩⟩
theorem cornerNode100_2842 {n : ℕ} (big : 17<n) : Win n 6 (8,7) (2,1) (5,0) := by
  exact checkMove (k:=5) big (8,7) (2,1) (5,0) (7,6) (2,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_2840 big),⟨(cornerNode100_2841 big),True.intro⟩⟩
theorem cornerNode100_2843 {n : ℕ} (big : 17<n) : Win n 7 (8,7) (7,1) (4,0) := by
  exact checkMove (k:=6) big (8,7) (7,1) (4,0) (8,7) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2842 big),True.intro⟩
theorem cornerNode100_2844 {n : ℕ} (big : 17<n) : Win n 8 (8,7) (2,6) (3,0) := by
  exact checkMove (k:=7) big (8,7) (2,6) (3,0) (8,7) (7,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2839 big),⟨(cornerNode100_2843 big),True.intro⟩⟩
theorem cornerNode100_2845 {n : ℕ} (big : 17<n) : Win n 8 (8,7) (2,2) (4,1) := by
  exact checkMove (k:=7) big (8,7) (2,2) (4,1) (7,6) (2,2) [(3,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1401 big) (by decide : 6≤7)),⟨(cornerNode100_1403 big),⟨(cornerNode100_1421 big),True.intro⟩⟩⟩
theorem cornerNode100_2846 {n : ℕ} (big : 17<n) : Win n 9 (8,7) (2,3) (3,0) := by
  exact checkMove (k:=8) big (8,7) (2,3) (3,0) (8,7) (2,2) [(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_2845 big),True.intro⟩
theorem cornerNode100_2847 {n : ℕ} (big : 17<n) : Win n 7 (8,7) (2,3) (4,0) := by
  exact checkMove (k:=6) big (8,7) (2,3) (4,0) (8,7) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2842 big),True.intro⟩
theorem cornerNode100_2848 {n : ℕ} (big : 17<n) : Win n 5 (6,5) (2,3) (3,0) := by
  exact checkMove (k:=4) big (6,5) (2,3) (3,0) (5,4) (2,3) [(3,1),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1852 big),⟨(cornerNode100_715 big),True.intro⟩⟩
theorem cornerNode100_2849 {n : ℕ} (big : 17<n) : Win n 5 (6,5) (2,3) (4,0) := by
  exact checkMove (k:=4) big (6,5) (2,3) (4,0) (6,5) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_614 big),True.intro⟩
theorem cornerNode100_2850 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (2,3) (4,2) := by
  exact checkMove (k:=5) big (6,5) (2,3) (4,2) (5,4) (2,3) [(3,1),(5,1),(5,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1852 big) (by decide : 4≤5)),⟨(cornerNode100_1853 big),⟨(cornerNode100_1854 big),True.intro⟩⟩⟩
theorem cornerNode100_2851 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (2,3) (3,1) := by
  exact checkMove (k:=7) big (7,6) (2,3) (3,1) (6,5) (2,3) [(3,0),(4,0),(4,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2848 big) (by decide : 5≤7)),⟨(liftBudget (cornerNode100_2849 big) (by decide : 5≤7)),⟨(liftBudget (cornerNode100_2850 big) (by decide : 6≤7)),True.intro⟩⟩⟩
theorem cornerNode100_2852 {n : ℕ} (big : 17<n) : Win n 6 (7,6) (3,2) (4,0) := by
  exact checkMove (k:=5) big (7,6) (3,2) (4,0) (7,6) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_638 big),True.intro⟩
theorem cornerNode100_2853 {n : ℕ} (big : 17<n) : Win n 5 (7,6) (4,1) (7,0) := by
  exact checkMove (k:=4) big (7,6) (4,1) (7,0) (7,5) (4,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2725 big),⟨(cornerNode100_2732 big),True.intro⟩⟩
theorem cornerNode100_2854 {n : ℕ} (big : 17<n) : Win n 6 (7,6) (3,2) (6,0) := by
  exact checkMove (k:=5) big (7,6) (3,2) (6,0) (7,6) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2853 big),True.intro⟩
theorem cornerNode100_2855 {n : ℕ} (big : 17<n) : Win n 7 (7,6) (3,2) (6,1) := by
  exact checkMove (k:=6) big (7,6) (3,2) (6,1) (6,5) (3,2) [(5,1),(6,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_2735 big),⟨(liftBudget (cornerNode100_2736 big) (by decide : 5≤6)),⟨(cornerNode100_2738 big),⟨(cornerNode100_2755 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2856 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (2,3) (5,1) := by
  exact checkMove (k:=7) big (7,6) (2,3) (5,1) (7,6) (3,2) [(4,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2852 big) (by decide : 6≤7)),⟨(liftBudget (cornerNode100_2854 big) (by decide : 6≤7)),⟨(cornerNode100_2855 big),True.intro⟩⟩⟩
theorem cornerNode100_2857 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (2,3) (6,1) := by
  exact checkMove (k:=6) big (6,5) (2,3) (6,1) (6,5) (3,2) [(5,1),(6,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_2735 big),⟨(liftBudget (cornerNode100_2736 big) (by decide : 5≤6)),⟨(cornerNode100_2738 big),⟨(cornerNode100_2755 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2858 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (3,2) (4,0) := by
  exact checkMove (k:=4) big (7,4) (3,2) (4,0) (6,3) (3,2) [(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_785 big),True.intro⟩
theorem cornerNode100_2859 {n : ℕ} (big : 17<n) : Win n 6 (7,4) (2,3) (5,1) := by
  exact checkMove (k:=5) big (7,4) (2,3) (5,1) (7,4) (3,2) [(4,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_2858 big),⟨(liftBudget (cornerNode100_2739 big) (by decide : 4≤5)),⟨(cornerNode100_2740 big),True.intro⟩⟩⟩
theorem cornerNode100_2860 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (2,3) (5,2) := by
  exact checkMove (k:=4) big (7,4) (2,3) (5,2) (7,3) (2,3) [(4,2),(5,1),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_729 big),⟨(cornerNode100_732 big),⟨(cornerNode100_735 big),True.intro⟩⟩⟩
theorem cornerNode100_2861 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (5,3) (6,0) := by
  exact checkMove (k:=4) big (7,4) (5,3) (6,0) (7,4) (5,2) [(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_2528 big),True.intro⟩
theorem cornerNode100_2862 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (5,3) (7,0) := by
  exact checkMove (k:=4) big (7,4) (5,3) (7,0) (7,4) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1478 big) (by decide : 3≤4)),True.intro⟩
theorem cornerNode100_2863 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (5,3) (7,2) := by
  exact checkMove (k:=4) big (7,4) (5,3) (7,2) (7,4) (7,3) [(6,1),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_1439 big),⟨(cornerNode100_1445 big),True.intro⟩⟩
theorem cornerNode100_2864 {n : ℕ} (big : 17<n) : Win n 6 (7,4) (2,3) (6,1) := by
  exact checkMove (k:=5) big (7,4) (2,3) (6,1) (7,4) (5,3) [(6,0),(7,0),(7,2)]
    (by decide) (by decide) ⟨(cornerNode100_2861 big),⟨(cornerNode100_2862 big),⟨(cornerNode100_2863 big),True.intro⟩⟩⟩
theorem cornerNode100_2865 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (7,3) (5,0) := by
  simpa [Prod.swap] using (p64 big)
theorem cornerNode100_2866 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (7,3) (6,0) := by
  simpa [Prod.swap] using (p66 big)
theorem cornerNode100_2867 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (7,3) (6,1) := by
  exact checkMove (k:=3) big (6,3) (7,3) (6,1) (5,3) (7,3) [(5,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_2865 big),⟨(liftBudget (cornerNode100_2866 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_2868 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (7,3) (6,0) := by
  exact checkMove (k:=4) big (7,4) (7,3) (6,0) (6,3) (7,3) [(5,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1437 big) (by decide : 3≤4)),⟨(cornerNode100_2867 big),True.intro⟩⟩
theorem cornerNode100_2869 {n : ℕ} (big : 17<n) : Win n 2 (9,3) (7,3) (8,0) := by
  exact checkMove (k:=1) big (9,3) (7,3) (8,0) (9,2) (7,3) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_1440 big),True.intro⟩
theorem cornerNode100_2870 {n : ℕ} (big : 17<n) : Win n 3 (9,3) (7,3) (9,0) := by
  exact checkMove (k:=2) big (9,3) (7,3) (9,0) (9,2) (7,3) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1443 big),True.intro⟩
theorem cornerNode100_2871 {n : ℕ} (big : 17<n) : Win n 4 (8,3) (7,3) (8,1) := by
  exact checkMove (k:=3) big (8,3) (7,3) (8,1) (9,3) (7,3) [(8,0),(9,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2869 big) (by decide : 2≤3)),⟨(cornerNode100_2870 big),True.intro⟩⟩
theorem cornerNode100_2872 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (7,3) (8,0) := by
  exact checkMove (k:=4) big (7,4) (7,3) (8,0) (8,3) (7,3) [(8,1),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2871 big),⟨(liftBudget (cornerNode100_1444 big) (by decide : 3≤4)),True.intro⟩⟩
theorem cornerNode100_2873 {n : ℕ} (big : 17<n) : Win n 6 (7,4) (2,3) (7,1) := by
  exact checkMove (k:=5) big (7,4) (2,3) (7,1) (7,4) (7,3) [(6,0),(6,1),(8,0),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_2868 big),⟨(liftBudget (cornerNode100_1439 big) (by decide : 4≤5)),⟨(cornerNode100_2872 big),⟨(liftBudget (cornerNode100_1445 big) (by decide : 4≤5)),True.intro⟩⟩⟩⟩
theorem cornerNode100_2874 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (2,3) (7,2) := by
  exact checkMove (k:=4) big (7,4) (2,3) (7,2) (7,4) (7,3) [(6,1),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_1439 big),⟨(cornerNode100_1445 big),True.intro⟩⟩
theorem cornerNode100_2875 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (2,3) (6,2) := by
  exact checkMove (k:=6) big (6,5) (2,3) (6,2) (7,4) (2,3) [(5,1),(5,2),(6,1),(7,1),(7,2)]
    (by decide) (by decide) ⟨(cornerNode100_2859 big),⟨(liftBudget (cornerNode100_2860 big) (by decide : 5≤6)),⟨(cornerNode100_2864 big),⟨(cornerNode100_2873 big),⟨(liftBudget (cornerNode100_2874 big) (by decide : 5≤6)),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_2876 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (2,3) (5,2) := by
  exact checkMove (k:=7) big (7,6) (2,3) (5,2) (6,5) (2,3) [(4,2),(5,1),(6,1),(6,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2850 big) (by decide : 6≤7)),⟨(liftBudget (cornerNode100_764 big) (by decide : 6≤7)),⟨(cornerNode100_2857 big),⟨(cornerNode100_2875 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2877 {n : ℕ} (big : 17<n) : Win n 9 (8,7) (2,3) (4,2) := by
  exact checkMove (k:=8) big (8,7) (2,3) (4,2) (7,6) (2,3) [(3,1),(5,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_2851 big),⟨(cornerNode100_2856 big),⟨(cornerNode100_2876 big),True.intro⟩⟩⟩
theorem cornerNode100_2878 {n : ℕ} (big : 17<n) : Win n 10 (8,7) (2,6) (3,1) := by
  exact checkMove (k:=9) big (8,7) (2,6) (3,1) (8,7) (2,3) [(3,0),(4,0),(4,2)]
    (by decide) (by decide) ⟨(cornerNode100_2846 big),⟨(liftBudget (cornerNode100_2847 big) (by decide : 7≤9)),⟨(cornerNode100_2877 big),True.intro⟩⟩⟩
theorem cornerNode100_2879 {n : ℕ} (big : 17<n) : Win n 7 (7,6) (5,1) (2,0) := by
  exact checkMove (k:=6) big (7,6) (5,1) (2,0) (7,6) (0,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_627 big),True.intro⟩
theorem cornerNode100_2880 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (2,4) (3,0) := by
  exact checkMove (k:=7) big (7,6) (2,4) (3,0) (7,6) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_2879 big),True.intro⟩
theorem cornerNode100_2881 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (2,4) (3,1) := by
  exact checkMove (k:=6) big (6,5) (2,4) (3,1) (6,5) (2,3) [(3,0),(4,0),(4,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2848 big) (by decide : 5≤6)),⟨(liftBudget (cornerNode100_2849 big) (by decide : 5≤6)),⟨(cornerNode100_2850 big),True.intro⟩⟩⟩
theorem cornerNode100_2882 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (2,4) (3,2) := by
  exact checkMove (k:=7) big (7,6) (2,4) (3,2) (6,5) (2,4) [(3,1),(4,1),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_2881 big),⟨(cornerNode100_2570 big),⟨(cornerNode100_2571 big),True.intro⟩⟩⟩
theorem cornerNode100_2883 {n : ℕ} (big : 17<n) : Win n 6 (7,6) (2,4) (4,0) := by
  exact checkMove (k:=5) big (7,6) (2,4) (4,0) (7,6) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_638 big),True.intro⟩
theorem cornerNode100_2884 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (2,4) (4,1) := by
  exact checkMove (k:=7) big (7,6) (2,4) (4,1) (7,6) (2,2) [(3,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1401 big) (by decide : 6≤7)),⟨(cornerNode100_1403 big),⟨(cornerNode100_1421 big),True.intro⟩⟩⟩
theorem cornerNode100_2885 {n : ℕ} (big : 17<n) : Win n 9 (8,7) (2,4) (3,1) := by
  exact checkMove (k:=8) big (8,7) (2,4) (3,1) (7,6) (2,4) [(3,0),(3,2),(4,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_2880 big),⟨(cornerNode100_2882 big),⟨(liftBudget (cornerNode100_2883 big) (by decide : 6≤8)),⟨(cornerNode100_2884 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2886 {n : ℕ} (big : 17<n) : Win n 7 (8,7) (1,1) (4,0) := by
  exact checkMove (k:=6) big (8,7) (1,1) (4,0) (8,7) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2842 big),True.intro⟩
theorem cornerNode100_2887 {n : ℕ} (big : 17<n) : Win n 8 (8,7) (2,2) (3,0) := by
  exact checkMove (k:=7) big (8,7) (2,2) (3,0) (8,7) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2886 big),True.intro⟩
theorem cornerNode100_2888 {n : ℕ} (big : 17<n) : Win n 6 (8,7) (4,1) (7,0) := by
  exact checkMove (k:=5) big (8,7) (4,1) (7,0) (7,6) (4,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2483 big),⟨(cornerNode100_2492 big),True.intro⟩⟩
theorem cornerNode100_2889 {n : ℕ} (big : 17<n) : Win n 7 (8,7) (3,1) (6,0) := by
  exact checkMove (k:=6) big (8,7) (3,1) (6,0) (8,7) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2888 big),True.intro⟩
theorem cornerNode100_2890 {n : ℕ} (big : 17<n) : Win n 8 (8,7) (2,2) (5,0) := by
  exact checkMove (k:=7) big (8,7) (2,2) (5,0) (8,7) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_2889 big),True.intro⟩
theorem cornerNode100_2891 {n : ℕ} (big : 17<n) : Win n 7 (7,6) (2,2) (4,1) := by
  exact checkMove (k:=6) big (7,6) (2,2) (4,1) (6,5) (2,2) [(3,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2569 big) (by decide : 5≤6)),⟨(cornerNode100_1414 big),⟨(cornerNode100_2508 big),True.intro⟩⟩⟩
theorem cornerNode100_2892 {n : ℕ} (big : 17<n) : Win n 6 (7,6) (1,1) (5,0) := by
  exact checkMove (k:=5) big (7,6) (1,1) (5,0) (7,6) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1402 big),True.intro⟩
theorem cornerNode100_2893 {n : ℕ} (big : 17<n) : Win n 4 (8,5) (5,1) (7,0) := by
  exact checkMove (k:=3) big (8,5) (5,1) (7,0) (7,4) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1478 big),True.intro⟩
theorem cornerNode100_2894 {n : ℕ} (big : 17<n) : Win n 3 (9,4) (5,1) (8,0) := by
  exact checkMove (k:=2) big (9,4) (5,1) (8,0) (8,3) (5,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_1468 big),⟨(cornerNode100_1477 big),True.intro⟩⟩
theorem cornerNode100_2895 {n : ℕ} (big : 17<n) : Win n 2 (10,3) (5,1) (9,0) := by
  exact checkMove (k:=1) big (10,3) (5,1) (9,0) (9,2) (5,1) [(8,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_1475 big),⟨(cornerNode100_1476 big),True.intro⟩⟩
theorem cornerNode100_2896 {n : ℕ} (big : 17<n) : Win n 1 (11,2) (5,1) (10,0) := by
  exact checkMove (k:=0) big (11,2) (5,1) (10,0) (11,2) (10,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2897 {n : ℕ} (big : 17<n) : Win n 1 (11,2) (5,1) (12,0) := by
  exact checkMove (k:=0) big (11,2) (5,1) (12,0) (11,2) (12,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2898 {n : ℕ} (big : 17<n) : Win n 2 (10,3) (5,1) (11,0) := by
  exact checkMove (k:=1) big (10,3) (5,1) (11,0) (11,2) (5,1) [(10,0),(12,0)]
    (by decide) (by decide) ⟨(cornerNode100_2896 big),⟨(cornerNode100_2897 big),True.intro⟩⟩
theorem cornerNode100_2899 {n : ℕ} (big : 17<n) : Win n 3 (9,4) (5,1) (10,0) := by
  exact checkMove (k:=2) big (9,4) (5,1) (10,0) (10,3) (5,1) [(9,0),(11,0)]
    (by decide) (by decide) ⟨(cornerNode100_2895 big),⟨(cornerNode100_2898 big),True.intro⟩⟩
theorem cornerNode100_2900 {n : ℕ} (big : 17<n) : Win n 4 (8,5) (5,1) (9,0) := by
  exact checkMove (k:=3) big (8,5) (5,1) (9,0) (9,4) (5,1) [(8,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_2894 big),⟨(cornerNode100_2899 big),True.intro⟩⟩
theorem cornerNode100_2901 {n : ℕ} (big : 17<n) : Win n 5 (7,6) (5,1) (8,0) := by
  exact checkMove (k:=4) big (7,6) (5,1) (8,0) (8,5) (5,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2893 big),⟨(cornerNode100_2900 big),True.intro⟩⟩
theorem cornerNode100_2902 {n : ℕ} (big : 17<n) : Win n 6 (7,6) (1,1) (7,0) := by
  exact checkMove (k:=5) big (7,6) (1,1) (7,0) (7,6) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2901 big),True.intro⟩
theorem cornerNode100_2903 {n : ℕ} (big : 17<n) : Win n 7 (7,6) (2,2) (6,0) := by
  exact checkMove (k:=6) big (7,6) (2,2) (6,0) (7,6) (1,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2892 big),⟨(cornerNode100_2902 big),True.intro⟩⟩
theorem cornerNode100_2904 {n : ℕ} (big : 17<n) : Win n 7 (7,6) (2,2) (6,1) := by
  exact checkMove (k:=6) big (7,6) (2,2) (6,1) (6,5) (2,2) [(5,0),(5,1),(6,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_1414 big),⟨(cornerNode100_2508 big),⟨(cornerNode100_1419 big),⟨(cornerNode100_2520 big),⟨(cornerNode100_2565 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_2905 {n : ℕ} (big : 17<n) : Win n 8 (8,7) (2,2) (5,1) := by
  exact checkMove (k:=7) big (8,7) (2,2) (5,1) (7,6) (2,2) [(4,1),(5,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_2891 big),⟨(cornerNode100_1403 big),⟨(cornerNode100_2903 big),⟨(cornerNode100_2904 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2906 {n : ℕ} (big : 17<n) : Win n 9 (8,7) (2,4) (4,1) := by
  exact checkMove (k:=8) big (8,7) (2,4) (4,1) (8,7) (2,2) [(3,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_2887 big),⟨(cornerNode100_2890 big),⟨(cornerNode100_2905 big),True.intro⟩⟩⟩
theorem cornerNode100_2907 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (2,4) (5,2) := by
  exact checkMove (k:=7) big (7,6) (2,4) (5,2) (6,5) (2,4) [(4,1),(4,3),(5,3),(6,1),(6,2),(6,3)]
    (by decide) (by decide) ⟨(cornerNode100_2570 big),⟨(cornerNode100_2571 big),⟨(cornerNode100_2576 big),⟨(cornerNode100_2596 big),⟨(cornerNode100_2633 big),⟨(cornerNode100_2634 big),True.intro⟩⟩⟩⟩⟩⟩
theorem cornerNode100_2908 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (2,4) (5,3) := by
  exact checkMove (k:=7) big (7,6) (2,4) (5,3) (6,5) (2,4) [(4,3),(5,2),(6,2),(6,3)]
    (by decide) (by decide) ⟨(cornerNode100_2571 big),⟨(cornerNode100_2636 big),⟨(cornerNode100_2633 big),⟨(cornerNode100_2634 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2909 {n : ℕ} (big : 17<n) : Win n 9 (8,7) (2,4) (4,3) := by
  exact checkMove (k:=8) big (8,7) (2,4) (4,3) (7,6) (2,4) [(3,2),(5,2),(5,3)]
    (by decide) (by decide) ⟨(cornerNode100_2882 big),⟨(cornerNode100_2907 big),⟨(cornerNode100_2908 big),True.intro⟩⟩⟩
theorem cornerNode100_2910 {n : ℕ} (big : 17<n) : Win n 10 (8,7) (2,6) (3,2) := by
  exact checkMove (k:=9) big (8,7) (2,6) (3,2) (8,7) (2,4) [(3,1),(4,1),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_2885 big),⟨(cornerNode100_2906 big),⟨(cornerNode100_2909 big),True.intro⟩⟩⟩
theorem cornerNode100_2911 {n : ℕ} (big : 17<n) : Win n 10 (8,7) (2,5) (3,2) := by
  exact checkMove (k:=9) big (8,7) (2,5) (3,2) (8,7) (2,4) [(3,1),(4,1),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_2885 big),⟨(cornerNode100_2906 big),⟨(cornerNode100_2909 big),True.intro⟩⟩⟩
theorem cornerNode100_2912 {n : ℕ} (big : 17<n) : Win n 6 (7,6) (2,3) (3,0) := by
  exact checkMove (k:=5) big (7,6) (2,3) (3,0) (7,6) (0,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2835 big),⟨(cornerNode100_2837 big),True.intro⟩⟩
theorem cornerNode100_2913 {n : ℕ} (big : 17<n) : Win n 6 (7,6) (2,3) (4,0) := by
  exact checkMove (k:=5) big (7,6) (2,3) (4,0) (7,6) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_638 big),True.intro⟩
theorem cornerNode100_2914 {n : ℕ} (big : 17<n) : Win n 7 (7,6) (2,3) (4,2) := by
  exact checkMove (k:=6) big (7,6) (2,3) (4,2) (6,5) (2,3) [(3,1),(5,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_724 big),⟨(cornerNode100_764 big),⟨(cornerNode100_771 big),True.intro⟩⟩⟩
theorem cornerNode100_2915 {n : ℕ} (big : 17<n) : Win n 9 (8,7) (2,3) (3,1) := by
  exact checkMove (k:=8) big (8,7) (2,3) (3,1) (7,6) (2,3) [(3,0),(4,0),(4,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2912 big) (by decide : 6≤8)),⟨(liftBudget (cornerNode100_2913 big) (by decide : 6≤8)),⟨(liftBudget (cornerNode100_2914 big) (by decide : 7≤8)),True.intro⟩⟩⟩
theorem cornerNode100_2916 {n : ℕ} (big : 17<n) : Win n 7 (8,7) (3,2) (4,0) := by
  exact checkMove (k:=6) big (8,7) (3,2) (4,0) (8,7) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2842 big),True.intro⟩
theorem cornerNode100_2917 {n : ℕ} (big : 17<n) : Win n 7 (8,7) (3,2) (6,0) := by
  exact checkMove (k:=6) big (8,7) (3,2) (6,0) (8,7) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2888 big),True.intro⟩
theorem cornerNode100_2918 {n : ℕ} (big : 17<n) : Win n 5 (6,5) (3,2) (4,0) := by
  exact checkMove (k:=4) big (6,5) (3,2) (4,0) (5,4) (3,2) [(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_1449 big),True.intro⟩
theorem cornerNode100_2919 {n : ℕ} (big : 17<n) : Win n 4 (6,4) (3,2) (6,0) := by
  exact checkMove (k:=3) big (6,4) (3,2) (6,0) (6,4) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_740 big),True.intro⟩
theorem cornerNode100_2920 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (3,2) (7,0) := by
  exact checkMove (k:=4) big (6,4) (3,2) (7,0) (6,4) (8,2) [(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_1302 big),True.intro⟩
theorem cornerNode100_2921 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (3,2) (6,0) := by
  exact checkMove (k:=2) big (7,3) (3,2) (6,0) (6,2) (3,2) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_677 big),True.intro⟩
theorem cornerNode100_2922 {n : ℕ} (big : 17<n) : Win n 4 (7,3) (3,2) (6,1) := by
  exact checkMove (k:=3) big (7,3) (3,2) (6,1) (7,3) (4,1) [(6,0),(7,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_733 big) (by decide : 2≤3)),⟨(liftBudget (cornerNode100_734 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_2923 {n : ℕ} (big : 17<n) : Win n 2 (7,2) (3,2) (6,0) := by
  exact checkMove (k:=1) big (7,2) (3,2) (6,0) (7,2) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_744 big),True.intro⟩
theorem cornerNode100_2924 {n : ℕ} (big : 17<n) : Win n 2 (7,2) (3,2) (8,0) := by
  exact checkMove (k:=1) big (7,2) (3,2) (8,0) (7,2) (9,8) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1432 big),True.intro⟩
theorem cornerNode100_2925 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (3,2) (7,0) := by
  exact checkMove (k:=2) big (7,3) (3,2) (7,0) (7,2) (3,2) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2923 big),⟨(cornerNode100_2924 big),True.intro⟩⟩
theorem cornerNode100_2926 {n : ℕ} (big : 17<n) : Win n 4 (7,3) (3,2) (8,0) := by
  exact checkMove (k:=3) big (7,3) (3,2) (8,0) (7,3) (9,2) [(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_1325 big),True.intro⟩
theorem cornerNode100_2927 {n : ℕ} (big : 17<n) : Win n 4 (7,3) (3,2) (8,1) := by
  exact checkMove (k:=3) big (7,3) (3,2) (8,1) (7,3) (9,8) [(7,0),(7,1),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1430 big),⟨(cornerNode100_1431 big),⟨(liftBudget (cornerNode100_1433 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_2928 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (3,2) (7,1) := by
  exact checkMove (k:=4) big (6,4) (3,2) (7,1) (7,3) (3,2) [(6,0),(6,1),(7,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2921 big) (by decide : 3≤4)),⟨(cornerNode100_2922 big),⟨(liftBudget (cornerNode100_2925 big) (by decide : 3≤4)),⟨(cornerNode100_2926 big),⟨(cornerNode100_2927 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_2929 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (3,2) (6,1) := by
  exact checkMove (k:=5) big (6,5) (3,2) (6,1) (6,4) (3,2) [(5,1),(6,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_784 big) (by decide : 4≤5)),⟨(liftBudget (cornerNode100_2919 big) (by decide : 4≤5)),⟨(cornerNode100_2920 big),⟨(cornerNode100_2928 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2930 {n : ℕ} (big : 17<n) : Win n 7 (7,6) (3,2) (5,1) := by
  exact checkMove (k:=6) big (7,6) (3,2) (5,1) (6,5) (3,2) [(4,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2918 big) (by decide : 5≤6)),⟨(liftBudget (cornerNode100_2736 big) (by decide : 5≤6)),⟨(cornerNode100_2929 big),True.intro⟩⟩⟩
theorem cornerNode100_2931 {n : ℕ} (big : 17<n) : Win n 1 (4,2) (10,1) (3,0) := by
  exact checkMove (k:=0) big (4,2) (10,1) (3,0) (4,2) (3,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2932 {n : ℕ} (big : 17<n) : Win n 1 (4,2) (10,1) (5,0) := by
  exact checkMove (k:=0) big (4,2) (10,1) (5,0) (4,2) (5,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2933 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (10,1) (4,0) := by
  exact checkMove (k:=1) big (5,3) (10,1) (4,0) (4,2) (10,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2931 big),⟨(cornerNode100_2932 big),True.intro⟩⟩
theorem cornerNode100_2934 {n : ℕ} (big : 17<n) : Win n 3 (5,4) (10,1) (5,0) := by
  exact checkMove (k:=2) big (5,4) (10,1) (5,0) (5,3) (10,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_2933 big),⟨(cornerNode100_2664 big),True.intro⟩⟩
theorem cornerNode100_2935 {n : ℕ} (big : 17<n) : Win n 3 (5,4) (10,1) (7,0) := by
  simpa [Prod.swap] using (swapWin (p1506 big))
theorem cornerNode100_2936 {n : ℕ} (big : 17<n) : Win n 4 (6,5) (10,1) (6,0) := by
  exact checkMove (k:=3) big (6,5) (10,1) (6,0) (5,4) (10,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2934 big),⟨(cornerNode100_2935 big),True.intro⟩⟩
theorem cornerNode100_2937 {n : ℕ} (big : 17<n) : Win n 4 (6,5) (10,1) (8,0) := by
  exact checkMove (k:=3) big (6,5) (10,1) (8,0) (5,4) (10,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2935 big),True.intro⟩
theorem cornerNode100_2938 {n : ℕ} (big : 17<n) : Win n 5 (7,6) (10,1) (7,0) := by
  exact checkMove (k:=4) big (7,6) (10,1) (7,0) (6,5) (10,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2936 big),⟨(cornerNode100_2937 big),True.intro⟩⟩
theorem cornerNode100_2939 {n : ℕ} (big : 17<n) : Win n 6 (7,6) (2,1) (8,0) := by
  exact checkMove (k:=5) big (7,6) (2,1) (8,0) (7,6) (10,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2938 big),True.intro⟩
theorem cornerNode100_2940 {n : ℕ} (big : 17<n) : Win n 7 (7,6) (3,2) (7,0) := by
  exact checkMove (k:=6) big (7,6) (3,2) (7,0) (7,6) (2,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2841 big) (by decide : 5≤6)),⟨(cornerNode100_2939 big),True.intro⟩⟩
theorem cornerNode100_2941 {n : ℕ} (big : 17<n) : Win n 4 (7,5) (4,1) (7,0) := by
  exact checkMove (k:=3) big (7,5) (4,1) (7,0) (7,4) (4,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_646 big),⟨(cornerNode100_651 big),True.intro⟩⟩
theorem cornerNode100_2942 {n : ℕ} (big : 17<n) : Win n 6 (7,5) (3,2) (6,0) := by
  exact checkMove (k:=5) big (7,5) (3,2) (6,0) (7,5) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2941 big) (by decide : 4≤5)),True.intro⟩
theorem cornerNode100_2943 {n : ℕ} (big : 17<n) : Win n 6 (7,5) (3,2) (6,1) := by
  exact checkMove (k:=5) big (7,5) (3,2) (6,1) (6,4) (3,2) [(5,1),(6,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_784 big) (by decide : 4≤5)),⟨(liftBudget (cornerNode100_2919 big) (by decide : 4≤5)),⟨(cornerNode100_2920 big),⟨(cornerNode100_2928 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2944 {n : ℕ} (big : 17<n) : Win n 5 (7,5) (2,1) (6,0) := by
  exact checkMove (k:=4) big (7,5) (2,1) (6,0) (7,5) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2941 big),True.intro⟩
theorem cornerNode100_2945 {n : ℕ} (big : 17<n) : Win n 3 (6,4) (10,1) (6,0) := by
  exact checkMove (k:=2) big (6,4) (10,1) (6,0) (6,3) (10,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2512 big),⟨(cornerNode100_2515 big),True.intro⟩⟩
theorem cornerNode100_2946 {n : ℕ} (big : 17<n) : Win n 3 (6,4) (10,1) (8,0) := by
  exact checkMove (k:=2) big (6,4) (10,1) (8,0) (6,3) (10,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2515 big),True.intro⟩
theorem cornerNode100_2947 {n : ℕ} (big : 17<n) : Win n 4 (7,5) (10,1) (7,0) := by
  exact checkMove (k:=3) big (7,5) (10,1) (7,0) (6,4) (10,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2945 big),⟨(cornerNode100_2946 big),True.intro⟩⟩
theorem cornerNode100_2948 {n : ℕ} (big : 17<n) : Win n 5 (7,5) (2,1) (8,0) := by
  exact checkMove (k:=4) big (7,5) (2,1) (8,0) (7,5) (10,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2947 big),True.intro⟩
theorem cornerNode100_2949 {n : ℕ} (big : 17<n) : Win n 6 (7,5) (3,2) (7,0) := by
  exact checkMove (k:=5) big (7,5) (3,2) (7,0) (7,5) (2,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2944 big),⟨(cornerNode100_2948 big),True.intro⟩⟩
theorem cornerNode100_2950 {n : ℕ} (big : 17<n) : Win n 3 (8,4) (5,1) (7,0) := by
  exact checkMove (k:=2) big (8,4) (5,1) (7,0) (7,3) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1308 big),True.intro⟩
theorem cornerNode100_2951 {n : ℕ} (big : 17<n) : Win n 2 (9,3) (5,1) (8,0) := by
  exact checkMove (k:=1) big (9,3) (5,1) (8,0) (8,2) (5,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_1306 big),⟨(cornerNode100_1307 big),True.intro⟩⟩
theorem cornerNode100_2952 {n : ℕ} (big : 17<n) : Win n 1 (10,2) (5,1) (9,0) := by
  exact checkMove (k:=0) big (10,2) (5,1) (9,0) (10,2) (9,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2953 {n : ℕ} (big : 17<n) : Win n 1 (10,2) (5,1) (11,0) := by
  exact checkMove (k:=0) big (10,2) (5,1) (11,0) (10,2) (11,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2954 {n : ℕ} (big : 17<n) : Win n 2 (9,3) (5,1) (10,0) := by
  exact checkMove (k:=1) big (9,3) (5,1) (10,0) (10,2) (5,1) [(9,0),(11,0)]
    (by decide) (by decide) ⟨(cornerNode100_2952 big),⟨(cornerNode100_2953 big),True.intro⟩⟩
theorem cornerNode100_2955 {n : ℕ} (big : 17<n) : Win n 3 (8,4) (5,1) (9,0) := by
  exact checkMove (k:=2) big (8,4) (5,1) (9,0) (9,3) (5,1) [(8,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_2951 big),⟨(cornerNode100_2954 big),True.intro⟩⟩
theorem cornerNode100_2956 {n : ℕ} (big : 17<n) : Win n 4 (7,5) (5,1) (8,0) := by
  exact checkMove (k:=3) big (7,5) (5,1) (8,0) (8,4) (5,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2950 big),⟨(cornerNode100_2955 big),True.intro⟩⟩
theorem cornerNode100_2957 {n : ℕ} (big : 17<n) : Win n 5 (7,5) (2,1) (7,0) := by
  exact checkMove (k:=4) big (7,5) (2,1) (7,0) (7,5) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2956 big),True.intro⟩
theorem cornerNode100_2958 {n : ℕ} (big : 17<n) : Win n 1 (6,2) (11,1) (5,0) := by
  exact checkMove (k:=0) big (6,2) (11,1) (5,0) (6,2) (5,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2959 {n : ℕ} (big : 17<n) : Win n 1 (6,2) (11,1) (7,0) := by
  simpa [Prod.swap] using (p88 big)
theorem cornerNode100_2960 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (11,1) (6,0) := by
  exact checkMove (k:=1) big (7,3) (11,1) (6,0) (6,2) (11,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2958 big),⟨(cornerNode100_2959 big),True.intro⟩⟩
theorem cornerNode100_2961 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (11,1) (7,0) := by
  simpa [Prod.swap] using (swapWin (p1379 big))
theorem cornerNode100_2962 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (11,1) (9,0) := by
  simpa [Prod.swap] using (swapWin (p1380 big))
theorem cornerNode100_2963 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (11,1) (8,0) := by
  exact checkMove (k:=1) big (7,3) (11,1) (8,0) (8,2) (11,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2961 big),⟨(cornerNode100_2962 big),True.intro⟩⟩
theorem cornerNode100_2964 {n : ℕ} (big : 17<n) : Win n 3 (6,4) (11,1) (7,0) := by
  exact checkMove (k:=2) big (6,4) (11,1) (7,0) (7,3) (11,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2960 big),⟨(cornerNode100_2963 big),True.intro⟩⟩
theorem cornerNode100_2965 {n : ℕ} (big : 17<n) : Win n 3 (6,4) (11,1) (9,0) := by
  exact checkMove (k:=2) big (6,4) (11,1) (9,0) (7,3) (11,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2963 big),True.intro⟩
theorem cornerNode100_2966 {n : ℕ} (big : 17<n) : Win n 4 (7,5) (11,1) (8,0) := by
  exact checkMove (k:=3) big (7,5) (11,1) (8,0) (6,4) (11,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2964 big),⟨(cornerNode100_2965 big),True.intro⟩⟩
theorem cornerNode100_2967 {n : ℕ} (big : 17<n) : Win n 5 (7,5) (2,1) (9,0) := by
  exact checkMove (k:=4) big (7,5) (2,1) (9,0) (7,5) (11,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2966 big),True.intro⟩
theorem cornerNode100_2968 {n : ℕ} (big : 17<n) : Win n 6 (7,5) (3,2) (8,0) := by
  exact checkMove (k:=5) big (7,5) (3,2) (8,0) (7,5) (2,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2957 big),⟨(cornerNode100_2967 big),True.intro⟩⟩
theorem cornerNode100_2969 {n : ℕ} (big : 17<n) : Win n 3 (9,3) (6,2) (7,0) := by
  exact checkMove (k:=2) big (9,3) (6,2) (7,0) (9,3) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2951 big),True.intro⟩
theorem cornerNode100_2970 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (11,7) (9,0) := by
  exact checkMove (k:=0) big (9,2) (11,7) (9,0) (9,2) (4,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2971 {n : ℕ} (big : 17<n) : Win n 2 (9,2) (6,2) (10,0) := by
  exact checkMove (k:=1) big (9,2) (6,2) (10,0) (9,2) (11,7) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2970 big),True.intro⟩
theorem cornerNode100_2972 {n : ℕ} (big : 17<n) : Win n 3 (9,3) (6,2) (9,0) := by
  exact checkMove (k:=2) big (9,3) (6,2) (9,0) (9,2) (6,2) [(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_2971 big),True.intro⟩
theorem cornerNode100_2973 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (7,1) (10,0) := by
  exact checkMove (k:=0) big (9,2) (7,1) (10,0) (9,2) (10,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2974 {n : ℕ} (big : 17<n) : Win n 2 (9,3) (7,1) (9,0) := by
  exact checkMove (k:=1) big (9,3) (7,1) (9,0) (9,2) (7,1) [(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_2973 big),True.intro⟩
theorem cornerNode100_2975 {n : ℕ} (big : 17<n) : Win n 1 (10,2) (7,1) (9,0) := by
  exact checkMove (k:=0) big (10,2) (7,1) (9,0) (10,2) (7,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2976 {n : ℕ} (big : 17<n) : Win n 1 (10,2) (7,1) (11,0) := by
  exact checkMove (k:=0) big (10,2) (7,1) (11,0) (10,2) (11,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2977 {n : ℕ} (big : 17<n) : Win n 2 (9,3) (7,1) (10,0) := by
  exact checkMove (k:=1) big (9,3) (7,1) (10,0) (10,2) (7,1) [(9,0),(11,0)]
    (by decide) (by decide) ⟨(cornerNode100_2975 big),⟨(cornerNode100_2976 big),True.intro⟩⟩
theorem cornerNode100_2978 {n : ℕ} (big : 17<n) : Win n 3 (9,3) (6,2) (9,1) := by
  exact checkMove (k:=2) big (9,3) (6,2) (9,1) (9,3) (7,1) [(9,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_2974 big),⟨(cornerNode100_2977 big),True.intro⟩⟩
theorem cornerNode100_2979 {n : ℕ} (big : 17<n) : Win n 4 (8,4) (6,2) (8,1) := by
  exact checkMove (k:=3) big (8,4) (6,2) (8,1) (9,3) (6,2) [(7,0),(9,0),(9,1)]
    (by decide) (by decide) ⟨(cornerNode100_2969 big),⟨(cornerNode100_2972 big),⟨(cornerNode100_2978 big),True.intro⟩⟩⟩
theorem cornerNode100_2980 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (3,2) (7,0) := by
  exact checkMove (k:=4) big (8,4) (3,2) (7,0) (8,4) (6,2) [(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_2979 big),True.intro⟩
theorem cornerNode100_2981 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (3,2) (7,1) := by
  exact checkMove (k:=4) big (8,4) (3,2) (7,1) (7,3) (3,2) [(6,0),(6,1),(7,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2921 big) (by decide : 3≤4)),⟨(cornerNode100_2922 big),⟨(liftBudget (cornerNode100_2925 big) (by decide : 3≤4)),⟨(cornerNode100_2926 big),⟨(cornerNode100_2927 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_2982 {n : ℕ} (big : 17<n) : Win n 3 (8,4) (5,1) (8,0) := by
  exact checkMove (k:=2) big (8,4) (5,1) (8,0) (8,3) (5,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_1468 big),⟨(cornerNode100_1477 big),True.intro⟩⟩
theorem cornerNode100_2983 {n : ℕ} (big : 17<n) : Win n 4 (8,4) (2,1) (7,0) := by
  exact checkMove (k:=3) big (8,4) (2,1) (7,0) (8,4) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2982 big),True.intro⟩
theorem cornerNode100_2984 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (11,1) (7,0) := by
  exact checkMove (k:=1) big (7,3) (11,1) (7,0) (7,2) (11,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2613 big),⟨(cornerNode100_2614 big),True.intro⟩⟩
theorem cornerNode100_2985 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (11,1) (9,0) := by
  exact checkMove (k:=1) big (7,3) (11,1) (9,0) (7,2) (11,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2614 big),True.intro⟩
theorem cornerNode100_2986 {n : ℕ} (big : 17<n) : Win n 3 (8,4) (11,1) (8,0) := by
  exact checkMove (k:=2) big (8,4) (11,1) (8,0) (7,3) (11,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2984 big),⟨(cornerNode100_2985 big),True.intro⟩⟩
theorem cornerNode100_2987 {n : ℕ} (big : 17<n) : Win n 4 (8,4) (2,1) (9,0) := by
  exact checkMove (k:=3) big (8,4) (2,1) (9,0) (8,4) (11,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2986 big),True.intro⟩
theorem cornerNode100_2988 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (3,2) (8,0) := by
  exact checkMove (k:=4) big (8,4) (3,2) (8,0) (8,4) (2,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2983 big),⟨(cornerNode100_2987 big),True.intro⟩⟩
theorem cornerNode100_2991 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (10,2) (7,0) := by
  simpa [Prod.swap] using (p1146 big)
theorem cornerNode100_2992 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (10,2) (7,1) := by
  exact checkMove (k:=2) big (7,3) (10,2) (7,1) (7,3) (9,1) [(6,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1322 big),⟨(cornerNode100_1324 big),True.intro⟩⟩
theorem cornerNode100_2993 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (10,2) (9,0) := by
  exact checkMove (k:=2) big (7,3) (10,2) (9,0) (7,3) (11,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2963 big),True.intro⟩
theorem cornerNode100_2994 {n : ℕ} (big : 17<n) : Win n 4 (8,4) (10,2) (8,1) := by
  exact checkMove (k:=3) big (8,4) (10,2) (8,1) (7,3) (10,2) [(7,0),(7,1),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2991 big),⟨(cornerNode100_2992 big),⟨(cornerNode100_2993 big),True.intro⟩⟩⟩
theorem cornerNode100_2995 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (3,2) (9,0) := by
  exact checkMove (k:=4) big (8,4) (3,2) (9,0) (8,4) (10,2) [(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_2994 big),True.intro⟩
theorem cornerNode100_2996 {n : ℕ} (big : 17<n) : Win n 3 (9,3) (7,2) (9,1) := by
  exact checkMove (k:=2) big (9,3) (7,2) (9,1) (9,3) (7,1) [(9,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_2974 big),⟨(cornerNode100_2977 big),True.intro⟩⟩
theorem cornerNode100_2997 {n : ℕ} (big : 17<n) : Win n 4 (9,3) (3,2) (8,0) := by
  exact checkMove (k:=3) big (9,3) (3,2) (8,0) (9,3) (7,2) [(9,1)]
    (by decide) (by decide) ⟨(cornerNode100_2996 big),True.intro⟩
theorem cornerNode100_2998 {n : ℕ} (big : 17<n) : Win n 4 (9,3) (3,2) (8,1) := by
  exact checkMove (k:=3) big (9,3) (3,2) (8,1) (9,3) (6,2) [(7,0),(9,0),(9,1)]
    (by decide) (by decide) ⟨(cornerNode100_2969 big),⟨(cornerNode100_2972 big),⟨(cornerNode100_2978 big),True.intro⟩⟩⟩
theorem cornerNode100_2999 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (7,6) (9,0) := by
  exact checkMove (k:=0) big (9,2) (7,6) (9,0) (9,2) (1,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3000 {n : ℕ} (big : 17<n) : Win n 2 (9,2) (3,2) (8,0) := by
  exact checkMove (k:=1) big (9,2) (3,2) (8,0) (9,2) (7,6) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2999 big),True.intro⟩
theorem cornerNode100_3001 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (11,10) (9,0) := by
  exact checkMove (k:=0) big (9,2) (11,10) (9,0) (9,2) (1,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3002 {n : ℕ} (big : 17<n) : Win n 2 (9,2) (3,2) (10,0) := by
  exact checkMove (k:=1) big (9,2) (3,2) (10,0) (9,2) (11,10) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3001 big),True.intro⟩
theorem cornerNode100_3003 {n : ℕ} (big : 17<n) : Win n 3 (9,3) (3,2) (9,0) := by
  exact checkMove (k:=2) big (9,3) (3,2) (9,0) (9,2) (3,2) [(8,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_3000 big),⟨(cornerNode100_3002 big),True.intro⟩⟩
theorem cornerNode100_3004 {n : ℕ} (big : 17<n) : Win n 2 (9,3) (11,1) (8,0) := by
  exact checkMove (k:=1) big (9,3) (11,1) (8,0) (8,2) (11,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2961 big),⟨(cornerNode100_2962 big),True.intro⟩⟩
theorem cornerNode100_3005 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (11,1) (8,0) := by
  exact checkMove (k:=0) big (8,2) (11,1) (8,0) (8,2) (8,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3006 {n : ℕ} (big : 17<n) : Win n 2 (9,3) (11,1) (9,0) := by
  exact checkMove (k:=1) big (9,3) (11,1) (9,0) (8,2) (11,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_3005 big),True.intro⟩

#print axioms cornerNode100_3006
end OMA.S_oeis_a225551.SolUpper100
