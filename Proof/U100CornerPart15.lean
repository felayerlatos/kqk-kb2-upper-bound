import SolRing
import U100CornerPart00
import U100CornerPart01
import U100CornerPart02
import U100CornerPart04
import U100CornerPart05
import U100CornerPart06
import U100CornerPart07
import U100CornerPart08
import U100CornerPart09
import U100CornerPart10
import U100CornerPart11
import U100CornerPart13
import U100CornerPart14
import U100Track

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolHandoff.RingCert
set_option maxHeartbeats 3000000
set_option linter.unnecessarySeqFocus false

theorem cornerNode100_3759 {n : ℕ} (big : 17<n) : Win n 2 (8,2) (2,4) (7,0) := by
  exact checkMove (k:=1) big (8,2) (2,4) (7,0) (8,2) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1482 big),True.intro⟩
theorem cornerNode100_3760 {n : ℕ} (big : 17<n) : Win n 2 (8,2) (2,4) (9,0) := by
  exact checkMove (k:=1) big (8,2) (2,4) (9,0) (8,2) (10,4) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_3738 big),True.intro⟩
theorem cornerNode100_3761 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (2,4) (8,0) := by
  exact checkMove (k:=2) big (7,3) (2,4) (8,0) (8,2) (2,4) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3759 big),⟨(cornerNode100_3760 big),True.intro⟩⟩
theorem cornerNode100_3762 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (9,4) (7,0) := by
  simpa [Prod.swap] using (p206 big)
theorem cornerNode100_3763 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (9,4) (7,1) := by
  exact checkMove (k:=2) big (7,3) (9,4) (7,1) (7,3) (9,1) [(6,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1322 big),⟨(cornerNode100_1324 big),True.intro⟩⟩
theorem cornerNode100_3764 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (9,4) (8,0) := by
  simpa [Prod.swap] using (p207 big)
theorem cornerNode100_3765 {n : ℕ} (big : 17<n) : Win n 4 (7,3) (2,4) (8,1) := by
  exact checkMove (k:=3) big (7,3) (2,4) (8,1) (7,3) (9,4) [(7,0),(7,1),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_3762 big),⟨(cornerNode100_3763 big),⟨(liftBudget (cornerNode100_3764 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_3766 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (2,4) (7,1) := by
  exact checkMove (k:=4) big (7,4) (2,4) (7,1) (7,3) (2,4) [(6,1),(7,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_3757 big),⟨(liftBudget (cornerNode100_3758 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_3761 big) (by decide : 3≤4)),⟨(cornerNode100_3765 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3767 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (6,0) (8,1) := by
  exact checkMove (k:=4) big (7,4) (6,0) (8,1) (8,3) (6,0) [(9,1)]
    (by decide) (by decide) ⟨(cornerNode100_3740 big),True.intro⟩
theorem cornerNode100_3768 {n : ℕ} (big : 17<n) : Win n 6 (7,4) (2,4) (7,2) := by
  exact checkMove (k:=5) big (7,4) (2,4) (7,2) (7,4) (6,0) [(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_3767 big),True.intro⟩
theorem cornerNode100_3769 {n : ℕ} (big : 17<n) : Win n 7 (7,5) (2,4) (6,2) := by
  exact checkMove (k:=6) big (7,5) (2,4) (6,2) (7,4) (2,4) [(5,2),(5,3),(6,1),(7,1),(7,2)]
    (by decide) (by decide) ⟨(cornerNode100_3713 big),⟨(cornerNode100_3748 big),⟨(liftBudget (cornerNode100_3756 big) (by decide : 5≤6)),⟨(liftBudget (cornerNode100_3766 big) (by decide : 5≤6)),⟨(cornerNode100_3768 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3770 {n : ℕ} (big : 17<n) : Win n 8 (6,6) (2,4) (6,3) := by
  exact checkMove (k:=7) big (6,6) (2,4) (6,3) (7,5) (2,4) [(5,2),(5,3),(6,2),(7,2),(7,3)]
    (by decide) (by decide) ⟨(cornerNode100_3707 big),⟨(cornerNode100_3716 big),⟨(cornerNode100_3769 big),⟨(cornerNode100_3745 big),⟨(cornerNode100_3746 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3771 {n : ℕ} (big : 17<n) : Win n 9 (5,7) (2,4) (5,2) := by
  exact checkMove (k:=8) big (5,7) (2,4) (5,2) (6,6) (2,4) [(4,1),(4,3),(5,3),(6,1),(6,2),(6,3)]
    (by decide) (by decide) ⟨(cornerNode100_2476 big),⟨(cornerNode100_2682 big),⟨(cornerNode100_2637 big),⟨(cornerNode100_3700 big),⟨(cornerNode100_3747 big),⟨(cornerNode100_3770 big),True.intro⟩⟩⟩⟩⟩⟩
theorem cornerNode100_3772 {n : ℕ} (big : 17<n) : Win n 9 (5,7) (2,4) (5,3) := by
  exact checkMove (k:=8) big (5,7) (2,4) (5,3) (6,6) (2,4) [(4,3),(5,2),(6,2),(6,3)]
    (by decide) (by decide) ⟨(cornerNode100_2682 big),⟨(cornerNode100_2635 big),⟨(cornerNode100_3747 big),⟨(cornerNode100_3770 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3773 {n : ℕ} (big : 17<n) : Win n 10 (5,7) (2,6) (4,3) := by
  exact checkMove (k:=9) big (5,7) (2,6) (4,3) (5,7) (2,4) [(3,2),(5,2),(5,3)]
    (by decide) (by decide) ⟨(cornerNode100_3675 big),⟨(cornerNode100_3771 big),⟨(cornerNode100_3772 big),True.intro⟩⟩⟩
theorem cornerNode100_3774 {n : ℕ} (big : 17<n) : Win n 8 (5,7) (5,3) (3,4) := by
  exact checkMove (k:=7) big (5,7) (5,3) (3,4) (4,6) (5,3) [(2,4),(2,5)]
    (by decide) (by decide) ⟨(cornerNode100_2233 big),⟨(liftBudget (cornerNode100_2235 big) (by decide : 6≤7)),True.intro⟩⟩
theorem cornerNode100_3775 {n : ℕ} (big : 17<n) : Win n 1 (2,7) (5,5) (0,7) := by
  exact checkMove (k:=0) big (2,7) (5,5) (0,7) (2,7) (0,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3776 {n : ℕ} (big : 17<n) : Win n 2 (3,6) (5,5) (0,6) := by
  exact checkMove (k:=1) big (3,6) (5,5) (0,6) (2,7) (5,5) [(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_3775 big),True.intro⟩
theorem cornerNode100_3777 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (5,5) (0,7) := by
  exact checkMove (k:=2) big (3,6) (5,5) (0,7) (3,6) (1,9) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_2029 big),True.intro⟩
theorem cornerNode100_3778 {n : ℕ} (big : 17<n) : Win n 2 (3,6) (1,9) (0,7) := by
  simpa [Prod.swap] using (p1397 big)
theorem cornerNode100_3779 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (5,5) (1,7) := by
  exact checkMove (k:=2) big (3,6) (5,5) (1,7) (3,6) (1,9) [(0,6),(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_2029 big),⟨(cornerNode100_3778 big),True.intro⟩⟩
theorem cornerNode100_3780 {n : ℕ} (big : 17<n) : Win n 4 (4,7) (5,5) (1,6) := by
  exact checkMove (k:=3) big (4,7) (5,5) (1,6) (3,6) (5,5) [(0,6),(0,7),(1,7)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3776 big) (by decide : 2≤3)),⟨(cornerNode100_3777 big),⟨(cornerNode100_3779 big),True.intro⟩⟩⟩
theorem cornerNode100_3781 {n : ℕ} (big : 17<n) : Win n 2 (3,7) (1,5) (0,7) := by
  simpa [Prod.swap] using (swapWin (p1102 big))
theorem cornerNode100_3784 {n : ℕ} (big : 17<n) : Win n 2 (3,7) (1,5) (0,8) := by
  simpa [Prod.swap] using (swapWin (p1105 big))
theorem cornerNode100_3785 {n : ℕ} (big : 17<n) : Win n 3 (3,7) (2,5) (1,7) := by
  exact checkMove (k:=2) big (3,7) (2,5) (1,7) (3,7) (1,5) [(0,7),(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_3781 big),⟨(cornerNode100_3784 big),True.intro⟩⟩
theorem cornerNode100_3786 {n : ℕ} (big : 17<n) : Win n 4 (4,7) (2,5) (0,6) := by
  exact checkMove (k:=3) big (4,7) (2,5) (0,6) (3,7) (2,5) [(1,7)]
    (by decide) (by decide) ⟨(cornerNode100_3785 big),True.intro⟩
theorem cornerNode100_3787 {n : ℕ} (big : 17<n) : Win n 1 (2,7) (1,11) (0,6) := by
  exact checkMove (k:=0) big (2,7) (1,11) (0,6) (2,7) (1,6) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3788 {n : ℕ} (big : 17<n) : Win n 1 (2,7) (1,11) (0,8) := by
  simpa [Prod.swap] using (p1382 big)
theorem cornerNode100_3789 {n : ℕ} (big : 17<n) : Win n 2 (3,6) (1,11) (0,7) := by
  exact checkMove (k:=1) big (3,6) (1,11) (0,7) (2,7) (1,11) [(0,6),(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_3787 big),⟨(cornerNode100_3788 big),True.intro⟩⟩
theorem cornerNode100_3790 {n : ℕ} (big : 17<n) : Win n 2 (3,6) (1,11) (0,9) := by
  exact checkMove (k:=1) big (3,6) (1,11) (0,9) (2,7) (1,11) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_3788 big),True.intro⟩
theorem cornerNode100_3791 {n : ℕ} (big : 17<n) : Win n 3 (4,7) (1,11) (0,8) := by
  exact checkMove (k:=2) big (4,7) (1,11) (0,8) (3,6) (1,11) [(0,7),(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_3789 big),⟨(cornerNode100_3790 big),True.intro⟩⟩
theorem cornerNode100_3792 {n : ℕ} (big : 17<n) : Win n 4 (4,7) (1,6) (0,9) := by
  exact checkMove (k:=3) big (4,7) (1,6) (0,9) (4,7) (1,11) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_3791 big),True.intro⟩
theorem cornerNode100_3793 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (2,5) (0,8) := by
  exact checkMove (k:=4) big (4,7) (2,5) (0,8) (4,7) (1,6) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_3792 big),True.intro⟩
theorem cornerNode100_3794 {n : ℕ} (big : 17<n) : Win n 1 (2,8) (7,10) (0,8) := by
  exact checkMove (k:=0) big (2,8) (7,10) (0,8) (2,8) (0,3) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3795 {n : ℕ} (big : 17<n) : Win n 2 (2,8) (2,5) (0,9) := by
  exact checkMove (k:=1) big (2,8) (2,5) (0,9) (2,8) (7,10) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_3794 big),True.intro⟩
theorem cornerNode100_3796 {n : ℕ} (big : 17<n) : Win n 3 (3,8) (2,5) (0,8) := by
  exact checkMove (k:=2) big (3,8) (2,5) (0,8) (2,8) (2,5) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_3795 big),True.intro⟩
theorem cornerNode100_3797 {n : ℕ} (big : 17<n) : Win n 2 (3,8) (1,10) (0,7) := by
  simpa [Prod.swap] using (swapWin (p219 big))
theorem cornerNode100_3799 {n : ℕ} (big : 17<n) : Win n 2 (3,8) (1,10) (0,8) := by
  simpa [Prod.swap] using (swapWin (p1161 big))
theorem cornerNode100_3800 {n : ℕ} (big : 17<n) : Win n 3 (3,8) (2,10) (1,8) := by
  exact checkMove (k:=2) big (3,8) (2,10) (1,8) (3,8) (1,10) [(0,7),(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_3797 big),⟨(cornerNode100_3799 big),True.intro⟩⟩
theorem cornerNode100_3801 {n : ℕ} (big : 17<n) : Win n 4 (3,8) (2,5) (0,9) := by
  exact checkMove (k:=3) big (3,8) (2,5) (0,9) (3,8) (2,10) [(1,8)]
    (by decide) (by decide) ⟨(cornerNode100_3800 big),True.intro⟩
theorem cornerNode100_3802 {n : ℕ} (big : 17<n) : Win n 4 (3,8) (2,5) (1,7) := by
  exact checkMove (k:=3) big (3,8) (2,5) (1,7) (3,8) (1,5) [(0,7),(0,8)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1166 big) (by decide : 2≤3)),⟨(cornerNode100_1170 big),True.intro⟩⟩
theorem cornerNode100_3804 {n : ℕ} (big : 17<n) : Win n 2 (2,8) (2,11) (0,7) := by
  simpa [Prod.swap] using (p1425 big)
theorem cornerNode100_3805 {n : ℕ} (big : 17<n) : Win n 3 (3,8) (2,11) (0,8) := by
  exact checkMove (k:=2) big (3,8) (2,11) (0,8) (2,8) (2,11) [(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_3804 big),True.intro⟩
theorem cornerNode100_3806 {n : ℕ} (big : 17<n) : Win n 1 (2,9) (1,12) (0,8) := by
  simpa [Prod.swap] using (swapWin (p386 big))
theorem cornerNode100_3807 {n : ℕ} (big : 17<n) : Win n 1 (2,9) (1,12) (0,10) := by
  simpa [Prod.swap] using (swapWin (p387 big))
theorem cornerNode100_3808 {n : ℕ} (big : 17<n) : Win n 2 (3,8) (1,12) (0,9) := by
  exact checkMove (k:=1) big (3,8) (1,12) (0,9) (2,9) (1,12) [(0,8),(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_3806 big),⟨(cornerNode100_3807 big),True.intro⟩⟩
theorem cornerNode100_3809 {n : ℕ} (big : 17<n) : Win n 3 (3,8) (2,11) (0,10) := by
  exact checkMove (k:=2) big (3,8) (2,11) (0,10) (3,8) (1,12) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_3808 big),True.intro⟩
theorem cornerNode100_3810 {n : ℕ} (big : 17<n) : Win n 3 (3,8) (2,11) (1,8) := by
  exact checkMove (k:=2) big (3,8) (2,11) (1,8) (3,8) (1,10) [(0,7),(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_3797 big),⟨(cornerNode100_3799 big),True.intro⟩⟩
theorem cornerNode100_3811 {n : ℕ} (big : 17<n) : Win n 4 (3,8) (2,5) (1,9) := by
  exact checkMove (k:=3) big (3,8) (2,5) (1,9) (3,8) (2,11) [(0,8),(0,10),(1,8)]
    (by decide) (by decide) ⟨(cornerNode100_3805 big),⟨(cornerNode100_3809 big),⟨(cornerNode100_3810 big),True.intro⟩⟩⟩
theorem cornerNode100_3812 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (2,5) (1,8) := by
  exact checkMove (k:=4) big (4,7) (2,5) (1,8) (3,8) (2,5) [(0,8),(0,9),(1,7),(1,9)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3796 big) (by decide : 3≤4)),⟨(cornerNode100_3801 big),⟨(cornerNode100_3802 big),⟨(cornerNode100_3811 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3813 {n : ℕ} (big : 17<n) : Win n 6 (4,7) (5,5) (1,7) := by
  exact checkMove (k:=5) big (4,7) (5,5) (1,7) (4,7) (2,5) [(0,6),(0,8),(1,8)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3786 big) (by decide : 4≤5)),⟨(cornerNode100_3793 big),⟨(cornerNode100_3812 big),True.intro⟩⟩⟩
theorem cornerNode100_3814 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (5,5) (2,7) := by
  exact checkMove (k:=4) big (4,7) (5,5) (2,7) (4,7) (3,7) [(1,6),(1,8)]
    (by decide) (by decide) ⟨(cornerNode100_1179 big),⟨(cornerNode100_1185 big),True.intro⟩⟩
theorem cornerNode100_3815 {n : ℕ} (big : 17<n) : Win n 7 (5,7) (5,5) (2,6) := by
  exact checkMove (k:=6) big (5,7) (5,5) (2,6) (4,7) (5,5) [(1,6),(1,7),(2,7)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3780 big) (by decide : 4≤6)),⟨(cornerNode100_3813 big),⟨(liftBudget (cornerNode100_3814 big) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem cornerNode100_3816 {n : ℕ} (big : 17<n) : Win n 4 (3,8) (5,5) (0,7) := by
  exact checkMove (k:=3) big (3,8) (5,5) (0,7) (3,8) (1,5) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_1170 big),True.intro⟩
theorem cornerNode100_3817 {n : ℕ} (big : 17<n) : Win n 1 (2,8) (5,5) (0,7) := by
  exact checkMove (k:=0) big (2,8) (5,5) (0,7) (2,8) (0,5) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3818 {n : ℕ} (big : 17<n) : Win n 1 (2,8) (5,10) (0,8) := by
  simpa [Prod.swap] using (swapWin (p1164 big))
theorem cornerNode100_3819 {n : ℕ} (big : 17<n) : Win n 2 (2,8) (5,5) (0,9) := by
  exact checkMove (k:=1) big (2,8) (5,5) (0,9) (2,8) (5,10) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_3818 big),True.intro⟩
theorem cornerNode100_3820 {n : ℕ} (big : 17<n) : Win n 3 (3,8) (5,5) (0,8) := by
  exact checkMove (k:=2) big (3,8) (5,5) (0,8) (2,8) (5,5) [(0,7),(0,9)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3817 big) (by decide : 1≤2)),⟨(cornerNode100_3819 big),True.intro⟩⟩
theorem cornerNode100_3821 {n : ℕ} (big : 17<n) : Win n 2 (2,9) (5,5) (0,8) := by
  exact checkMove (k:=1) big (2,9) (5,5) (0,8) (2,9) (3,7) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_1180 big),True.intro⟩
theorem cornerNode100_3822 {n : ℕ} (big : 17<n) : Win n 3 (3,8) (5,5) (0,9) := by
  exact checkMove (k:=2) big (3,8) (5,5) (0,9) (2,9) (5,5) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_3821 big),True.intro⟩
theorem cornerNode100_3823 {n : ℕ} (big : 17<n) : Win n 4 (3,8) (5,5) (1,7) := by
  exact checkMove (k:=3) big (3,8) (5,5) (1,7) (3,8) (1,5) [(0,7),(0,8)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1166 big) (by decide : 2≤3)),⟨(cornerNode100_1170 big),True.intro⟩⟩
theorem cornerNode100_3824 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (5,5) (1,8) := by
  exact checkMove (k:=4) big (4,7) (5,5) (1,8) (3,8) (5,5) [(0,7),(0,8),(0,9),(1,7)]
    (by decide) (by decide) ⟨(cornerNode100_3816 big),⟨(liftBudget (cornerNode100_3820 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_3822 big) (by decide : 3≤4)),⟨(cornerNode100_3823 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3825 {n : ℕ} (big : 17<n) : Win n 3 (3,7) (4,9) (0,7) := by
  simpa [Prod.swap] using (swapWin (p206 big))
theorem cornerNode100_3827 {n : ℕ} (big : 17<n) : Win n 2 (3,7) (4,9) (0,8) := by
  simpa [Prod.swap] using (p1214 big)
theorem cornerNode100_3828 {n : ℕ} (big : 17<n) : Win n 3 (3,7) (4,9) (1,7) := by
  exact checkMove (k:=2) big (3,7) (4,9) (1,7) (3,7) (1,9) [(0,6),(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_1151 big),⟨(cornerNode100_1156 big),True.intro⟩⟩
theorem cornerNode100_3829 {n : ℕ} (big : 17<n) : Win n 4 (3,7) (0,5) (1,8) := by
  exact checkMove (k:=3) big (3,7) (0,5) (1,8) (3,7) (4,9) [(0,7),(0,8),(1,7)]
    (by decide) (by decide) ⟨(cornerNode100_3825 big),⟨(liftBudget (cornerNode100_3827 big) (by decide : 2≤3)),⟨(cornerNode100_3828 big),True.intro⟩⟩⟩
theorem cornerNode100_3830 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (0,5) (1,7) := by
  exact checkMove (k:=4) big (4,7) (0,5) (1,7) (3,7) (0,5) [(1,8)]
    (by decide) (by decide) ⟨(cornerNode100_3829 big),True.intro⟩
theorem cornerNode100_3831 {n : ℕ} (big : 17<n) : Win n 6 (4,7) (5,5) (2,6) := by
  exact checkMove (k:=5) big (4,7) (5,5) (2,6) (4,7) (0,5) [(1,7)]
    (by decide) (by decide) ⟨(cornerNode100_3830 big),True.intro⟩
theorem cornerNode100_3832 {n : ℕ} (big : 17<n) : Win n 7 (5,7) (5,5) (2,7) := by
  exact checkMove (k:=6) big (5,7) (5,5) (2,7) (4,7) (5,5) [(1,6),(1,7),(1,8),(2,6)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3780 big) (by decide : 4≤6)),⟨(cornerNode100_3813 big),⟨(liftBudget (cornerNode100_3824 big) (by decide : 5≤6)),⟨(cornerNode100_3831 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3833 {n : ℕ} (big : 17<n) : Win n 8 (5,7) (5,3) (3,6) := by
  exact checkMove (k:=7) big (5,7) (5,3) (3,6) (5,7) (5,5) [(2,6),(2,7)]
    (by decide) (by decide) ⟨(cornerNode100_3815 big),⟨(cornerNode100_3832 big),True.intro⟩⟩
theorem cornerNode100_3834 {n : ℕ} (big : 17<n) : Win n 9 (5,7) (2,6) (4,5) := by
  exact checkMove (k:=8) big (5,7) (2,6) (4,5) (5,7) (5,3) [(3,4),(3,6)]
    (by decide) (by decide) ⟨(cornerNode100_3774 big),⟨(cornerNode100_3833 big),True.intro⟩⟩
theorem cornerNode100_3835 {n : ℕ} (big : 17<n) : Win n 7 (6,7) (2,6) (4,0) := by
  exact checkMove (k:=6) big (6,7) (2,6) (4,0) (6,7) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2287 big),True.intro⟩
theorem cornerNode100_3836 {n : ℕ} (big : 17<n) : Win n 6 (6,7) (5,1) (2,0) := by
  exact checkMove (k:=5) big (6,7) (5,1) (2,0) (5,6) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_323 big),⟨(cornerNode100_324 big),True.intro⟩⟩
theorem cornerNode100_3837 {n : ℕ} (big : 17<n) : Win n 7 (6,7) (6,2) (3,0) := by
  exact checkMove (k:=6) big (6,7) (6,2) (3,0) (6,7) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_3836 big),True.intro⟩
theorem cornerNode100_3838 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (6,2) (2,0) := by
  exact checkMove (k:=5) big (5,6) (6,2) (2,0) (5,6) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_323 big),⟨(cornerNode100_324 big),True.intro⟩⟩
theorem cornerNode100_3839 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (6,2) (1,0) := by
  exact checkMove (k:=4) big (4,5) (6,2) (1,0) (4,5) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_320 big),⟨(cornerNode100_322 big),True.intro⟩⟩
theorem cornerNode100_3840 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (1,7) (0,1) := by
  exact checkMove (k:=2) big (3,4) (1,7) (0,1) (2,3) (1,7) [(0,0),(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_3573 big),⟨(liftBudget (cornerNode100_3574 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_3841 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (6,2) (0,0) := by
  exact checkMove (k:=3) big (3,4) (6,2) (0,0) (3,4) (1,7) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_3840 big),True.intro⟩
theorem cornerNode100_3842 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (1,7) (0,0) := by
  exact checkMove (k:=2) big (3,4) (1,7) (0,0) (2,3) (1,7) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_3579 big),True.intro⟩
theorem cornerNode100_3843 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (1,7) (0,2) := by
  exact checkMove (k:=2) big (3,4) (1,7) (0,2) (3,4) (1,0) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_1030 big),True.intro⟩
theorem cornerNode100_3844 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (6,2) (0,1) := by
  exact checkMove (k:=3) big (3,4) (6,2) (0,1) (3,4) (1,7) [(0,0),(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_3842 big),⟨(cornerNode100_3843 big),True.intro⟩⟩
theorem cornerNode100_3845 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (5,1) (0,0) := by
  exact checkMove (k:=2) big (3,4) (5,1) (0,0) (2,3) (5,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_208 big),True.intro⟩
theorem cornerNode100_3846 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (6,2) (1,0) := by
  exact checkMove (k:=3) big (3,4) (6,2) (1,0) (3,4) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_3845 big),⟨(cornerNode100_1866 big),True.intro⟩⟩
theorem cornerNode100_3847 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (6,2) (1,1) := by
  exact checkMove (k:=4) big (4,5) (6,2) (1,1) (3,4) (6,2) [(0,0),(0,1),(1,0),(2,0),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_3841 big),⟨(cornerNode100_3844 big),⟨(cornerNode100_3846 big),⟨(cornerNode100_1903 big),⟨(cornerNode100_1915 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3848 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (5,1) (1,0) := by
  exact checkMove (k:=3) big (4,5) (5,1) (1,0) (3,4) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_3845 big),⟨(cornerNode100_1866 big),True.intro⟩⟩
theorem cornerNode100_3849 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (5,1) (3,0) := by
  exact checkMove (k:=3) big (4,5) (5,1) (3,0) (3,4) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1866 big),True.intro⟩
theorem cornerNode100_3850 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (6,2) (2,0) := by
  exact checkMove (k:=4) big (4,5) (6,2) (2,0) (4,5) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_3848 big),⟨(cornerNode100_3849 big),True.intro⟩⟩
theorem cornerNode100_3851 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (6,2) (2,1) := by
  exact checkMove (k:=5) big (5,6) (6,2) (2,1) (4,5) (6,2) [(1,0),(1,1),(2,0),(3,0),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_3839 big),⟨(cornerNode100_3847 big),⟨(cornerNode100_3850 big),⟨(cornerNode100_1902 big),⟨(cornerNode100_1917 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3852 {n : ℕ} (big : 17<n) : Win n 5 (5,6) (5,1) (2,0) := by
  exact checkMove (k:=4) big (5,6) (5,1) (2,0) (4,5) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_3848 big),⟨(cornerNode100_3849 big),True.intro⟩⟩
theorem cornerNode100_3853 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (6,2) (3,0) := by
  exact checkMove (k:=5) big (5,6) (6,2) (3,0) (5,6) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_3852 big),True.intro⟩
theorem cornerNode100_3854 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (6,2) (4,1) := by
  exact checkMove (k:=5) big (5,6) (6,2) (4,1) (4,5) (6,2) [(3,0),(3,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1902 big),⟨(cornerNode100_1917 big),⟨(cornerNode100_1918 big),True.intro⟩⟩⟩
theorem cornerNode100_3855 {n : ℕ} (big : 17<n) : Win n 7 (6,7) (6,2) (3,1) := by
  exact checkMove (k:=6) big (6,7) (6,2) (3,1) (5,6) (6,2) [(2,0),(2,1),(3,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_3838 big),⟨(cornerNode100_3851 big),⟨(cornerNode100_3853 big),⟨(cornerNode100_3854 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3856 {n : ℕ} (big : 17<n) : Win n 7 (6,7) (6,2) (5,0) := by
  exact checkMove (k:=6) big (6,7) (6,2) (5,0) (5,6) (6,2) [(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_3854 big),True.intro⟩
theorem cornerNode100_3857 {n : ℕ} (big : 17<n) : Win n 8 (6,7) (2,6) (4,1) := by
  exact checkMove (k:=7) big (6,7) (2,6) (4,1) (6,7) (6,2) [(3,0),(3,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3837 big),⟨(cornerNode100_3855 big),⟨(cornerNode100_3856 big),True.intro⟩⟩⟩
theorem cornerNode100_3858 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (0,1) (3,0) := by
  exact checkMove (k:=4) big (4,5) (0,1) (3,0) (4,5) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2306 big),True.intro⟩
theorem cornerNode100_3859 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (0,1) (2,0) := by
  exact checkMove (k:=5) big (5,6) (0,1) (2,0) (4,5) (0,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_3858 big),True.intro⟩
theorem cornerNode100_3860 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (0,1) (4,0) := by
  exact checkMove (k:=5) big (5,6) (0,1) (4,0) (5,6) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1024 big),True.intro⟩
theorem cornerNode100_3861 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (2,3) (3,0) := by
  exact checkMove (k:=6) big (5,6) (2,3) (3,0) (5,6) (0,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_3859 big),⟨(cornerNode100_3860 big),True.intro⟩⟩
theorem cornerNode100_3862 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (2,3) (4,0) := by
  exact checkMove (k:=6) big (5,6) (2,3) (4,0) (5,6) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1024 big) (by decide : 5≤6)),True.intro⟩
theorem cornerNode100_3863 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (2,3) (4,2) := by
  exact checkMove (k:=6) big (5,6) (2,3) (4,2) (5,5) (2,3) [(3,1),(5,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_2644 big),⟨(cornerNode100_2645 big),⟨(cornerNode100_2472 big),True.intro⟩⟩⟩
theorem cornerNode100_3864 {n : ℕ} (big : 17<n) : Win n 9 (6,7) (2,3) (3,1) := by
  exact checkMove (k:=8) big (6,7) (2,3) (3,1) (5,6) (2,3) [(3,0),(4,0),(4,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3861 big) (by decide : 7≤8)),⟨(liftBudget (cornerNode100_3862 big) (by decide : 7≤8)),⟨(liftBudget (cornerNode100_3863 big) (by decide : 7≤8)),True.intro⟩⟩⟩
theorem cornerNode100_3865 {n : ℕ} (big : 17<n) : Win n 7 (6,7) (3,2) (4,0) := by
  exact checkMove (k:=6) big (6,7) (3,2) (4,0) (6,7) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2287 big),True.intro⟩
theorem cornerNode100_3866 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (9,1) (4,0) := by
  exact checkMove (k:=3) big (4,5) (9,1) (4,0) (4,4) (9,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3605 big),⟨(cornerNode100_1282 big),True.intro⟩⟩
theorem cornerNode100_3867 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (9,1) (6,0) := by
  exact checkMove (k:=3) big (4,5) (9,1) (6,0) (4,4) (9,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1282 big),⟨(cornerNode100_1283 big),True.intro⟩⟩
theorem cornerNode100_3868 {n : ℕ} (big : 17<n) : Win n 5 (5,6) (9,1) (5,0) := by
  exact checkMove (k:=4) big (5,6) (9,1) (5,0) (4,5) (9,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_3866 big),⟨(cornerNode100_3867 big),True.intro⟩⟩
theorem cornerNode100_3869 {n : ℕ} (big : 17<n) : Win n 5 (5,6) (9,1) (7,0) := by
  exact checkMove (k:=4) big (5,6) (9,1) (7,0) (4,5) (9,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_3867 big),True.intro⟩
theorem cornerNode100_3870 {n : ℕ} (big : 17<n) : Win n 6 (6,7) (9,1) (6,0) := by
  exact checkMove (k:=5) big (6,7) (9,1) (6,0) (5,6) (9,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_3868 big),⟨(cornerNode100_3869 big),True.intro⟩⟩
theorem cornerNode100_3871 {n : ℕ} (big : 17<n) : Win n 7 (6,7) (4,1) (7,0) := by
  exact checkMove (k:=6) big (6,7) (4,1) (7,0) (6,7) (9,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_3870 big),True.intro⟩
theorem cornerNode100_3872 {n : ℕ} (big : 17<n) : Win n 8 (6,7) (3,2) (6,0) := by
  exact checkMove (k:=7) big (6,7) (3,2) (6,0) (6,7) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_3871 big),True.intro⟩
theorem cornerNode100_3873 {n : ℕ} (big : 17<n) : Win n 8 (6,7) (3,2) (6,1) := by
  exact checkMove (k:=7) big (6,7) (3,2) (6,1) (6,6) (3,2) [(5,1),(6,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_3616 big),⟨(liftBudget (cornerNode100_2734 big) (by decide : 6≤7)),⟨(cornerNode100_3623 big),⟨(cornerNode100_3624 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3874 {n : ℕ} (big : 17<n) : Win n 9 (6,7) (2,3) (5,1) := by
  exact checkMove (k:=8) big (6,7) (2,3) (5,1) (6,7) (3,2) [(4,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3865 big) (by decide : 7≤8)),⟨(cornerNode100_3872 big),⟨(cornerNode100_3873 big),True.intro⟩⟩⟩
theorem cornerNode100_3875 {n : ℕ} (big : 17<n) : Win n 8 (6,7) (7,3) (4,1) := by
  exact checkMove (k:=7) big (6,7) (7,3) (4,1) (6,7) (6,2) [(3,0),(3,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3837 big),⟨(cornerNode100_3855 big),⟨(cornerNode100_3856 big),True.intro⟩⟩⟩
theorem cornerNode100_3876 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (7,3) (3,1) := by
  exact checkMove (k:=6) big (5,6) (7,3) (3,1) (5,6) (6,2) [(2,0),(2,1),(3,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_3838 big),⟨(cornerNode100_3851 big),⟨(cornerNode100_3853 big),⟨(cornerNode100_3854 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3877 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (7,3) (2,1) := by
  exact checkMove (k:=5) big (4,5) (7,3) (2,1) (4,5) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_347 big),⟨(cornerNode100_356 big),⟨(cornerNode100_357 big),True.intro⟩⟩⟩
theorem cornerNode100_3878 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (2,3) (0,0) := by
  exact checkMove (k:=3) big (3,4) (2,3) (0,0) (3,4) (1,3) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_332 big),True.intro⟩
theorem cornerNode100_3879 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (2,3) (0,2) := by
  exact checkMove (k:=3) big (3,4) (2,3) (0,2) (2,4) (2,3) [(1,1)]
    (by decide) (by decide) ⟨(cornerNode100_3397 big),True.intro⟩
theorem cornerNode100_3880 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (2,3) (1,0) := by
  exact checkMove (k:=3) big (3,4) (2,3) (1,0) (3,4) (4,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_2301 big),⟨(cornerNode100_2302 big),True.intro⟩⟩
theorem cornerNode100_3881 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (7,3) (1,1) := by
  exact checkMove (k:=4) big (3,4) (7,3) (1,1) (3,4) (2,3) [(0,0),(0,2),(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_3878 big),⟨(cornerNode100_3879 big),⟨(cornerNode100_3880 big),True.intro⟩⟩⟩
theorem cornerNode100_3882 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (2,3) (0,0) := by
  exact checkMove (k:=0) big (1,2) (2,3) (0,0) (1,2) (2,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3883 {n : ℕ} (big : 17<n) : Win n 2 (2,2) (2,3) (1,0) := by
  exact checkMove (k:=1) big (2,2) (2,3) (1,0) (1,2) (2,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_3882 big),True.intro⟩
theorem cornerNode100_3884 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (2,3) (0,0) := by
  exact checkMove (k:=2) big (3,3) (2,3) (0,0) (2,2) (2,3) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_3883 big),True.intro⟩
theorem cornerNode100_3885 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (2,3) (0,2) := by
  exact checkMove (k:=2) big (3,3) (2,3) (0,2) (3,3) (1,4) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_2378 big),True.intro⟩
theorem cornerNode100_3886 {n : ℕ} (big : 17<n) : Win n 2 (2,2) (2,3) (0,0) := by
  exact checkMove (k:=1) big (2,2) (2,3) (0,0) (1,2) (2,3) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1616 big),True.intro⟩
theorem cornerNode100_3887 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (2,3) (2,0) := by
  exact checkMove (k:=0) big (2,2) (2,3) (2,0) (2,2) (5,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3888 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (2,3) (1,0) := by
  exact checkMove (k:=2) big (3,3) (2,3) (1,0) (2,2) (2,3) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_3886 big),⟨(liftBudget (cornerNode100_3887 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_3889 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (2,3) (1,1) := by
  exact checkMove (k:=3) big (3,4) (2,3) (1,1) (3,3) (2,3) [(0,0),(0,2),(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_3884 big),⟨(cornerNode100_3885 big),⟨(cornerNode100_3888 big),True.intro⟩⟩⟩
theorem cornerNode100_3890 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (7,3) (1,2) := by
  exact checkMove (k:=4) big (3,4) (7,3) (1,2) (3,4) (2,3) [(0,2),(1,1)]
    (by decide) (by decide) ⟨(cornerNode100_3879 big),⟨(cornerNode100_3889 big),True.intro⟩⟩
theorem cornerNode100_3891 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (7,3) (2,1) := by
  exact checkMove (k:=4) big (3,4) (7,3) (2,1) (3,4) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_340 big),⟨(cornerNode100_168 big),⟨(cornerNode100_210 big),True.intro⟩⟩⟩
theorem cornerNode100_3892 {n : ℕ} (big : 17<n) : Win n 2 (2,2) (7,3) (1,0) := by
  exact checkMove (k:=1) big (2,2) (7,3) (1,0) (2,2) (0,3) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1502 big),True.intro⟩
theorem cornerNode100_3893 {n : ℕ} (big : 17<n) : Win n 2 (2,2) (7,3) (3,0) := by
  exact checkMove (k:=1) big (2,2) (7,3) (3,0) (2,2) (4,3) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_498 big),True.intro⟩
theorem cornerNode100_3894 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (7,3) (2,0) := by
  exact checkMove (k:=2) big (3,3) (7,3) (2,0) (2,2) (7,3) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_3892 big),⟨(cornerNode100_3893 big),True.intro⟩⟩
theorem cornerNode100_3895 {n : ℕ} (big : 17<n) : Win n 1 (3,2) (1,9) (3,0) := by
  exact checkMove (k:=0) big (3,2) (1,9) (3,0) (3,2) (1,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3896 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (1,9) (2,0) := by
  exact checkMove (k:=1) big (3,3) (1,9) (2,0) (3,2) (1,9) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_3895 big),True.intro⟩
theorem cornerNode100_3897 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (1,9) (3,0) := by
  exact checkMove (k:=2) big (3,3) (1,9) (3,0) (3,3) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_191 big),True.intro⟩
theorem cornerNode100_3898 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (1,9) (3,1) := by
  exact checkMove (k:=2) big (3,3) (1,9) (3,1) (3,3) (1,1) [(3,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_513 big),⟨(cornerNode100_191 big),True.intro⟩⟩
theorem cornerNode100_3899 {n : ℕ} (big : 17<n) : Win n 4 (3,3) (7,3) (2,1) := by
  exact checkMove (k:=3) big (3,3) (7,3) (2,1) (3,3) (1,9) [(2,0),(3,0),(3,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3896 big) (by decide : 2≤3)),⟨(cornerNode100_3897 big),⟨(cornerNode100_3898 big),True.intro⟩⟩⟩
theorem cornerNode100_3900 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (7,3) (3,1) := by
  exact checkMove (k:=4) big (3,4) (7,3) (3,1) (3,3) (7,3) [(2,0),(2,1),(3,0),(4,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3894 big) (by decide : 3≤4)),⟨(cornerNode100_3899 big),⟨(liftBudget (cornerNode100_3402 big) (by decide : 3≤4)),⟨(cornerNode100_3422 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3901 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (7,3) (3,2) := by
  exact checkMove (k:=4) big (3,4) (7,3) (3,2) (3,4) (4,0) [(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_1954 big),True.intro⟩
theorem cornerNode100_3902 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (7,3) (2,2) := by
  exact checkMove (k:=5) big (4,5) (7,3) (2,2) (3,4) (7,3) [(1,1),(1,2),(2,1),(3,1),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_3881 big),⟨(cornerNode100_3890 big),⟨(cornerNode100_3891 big),⟨(cornerNode100_3900 big),⟨(cornerNode100_3901 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3903 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (7,3) (2,0) := by
  exact checkMove (k:=3) big (3,4) (7,3) (2,0) (3,4) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_319 big),⟨(cornerNode100_321 big),True.intro⟩⟩
theorem cornerNode100_3904 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (2,3) (3,1) := by
  exact checkMove (k:=3) big (3,4) (2,3) (3,1) (3,3) (2,3) [(3,0),(4,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1846 big) (by decide : 2≤3)),⟨(cornerNode100_1847 big),True.intro⟩⟩
theorem cornerNode100_3905 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (7,3) (2,2) := by
  exact checkMove (k:=4) big (3,4) (7,3) (2,2) (3,4) (2,3) [(1,1),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_3889 big),⟨(cornerNode100_3904 big),True.intro⟩⟩
theorem cornerNode100_3906 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (7,3) (3,0) := by
  exact checkMove (k:=3) big (3,4) (7,3) (3,0) (3,4) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1866 big),True.intro⟩
theorem cornerNode100_3907 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (7,3) (4,1) := by
  exact checkMove (k:=4) big (3,4) (7,3) (4,1) (4,3) (7,3) [(3,0),(3,1),(5,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2760 big) (by decide : 3≤4)),⟨(cornerNode100_2765 big),⟨(liftBudget (cornerNode100_2766 big) (by decide : 3≤4)),True.intro⟩⟩⟩
theorem cornerNode100_3908 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (7,3) (4,2) := by
  exact checkMove (k:=4) big (3,4) (7,3) (4,2) (2,3) (7,3) [(3,1),(4,1),(5,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3409 big) (by decide : 3≤4)),⟨(cornerNode100_3412 big),⟨(cornerNode100_3413 big),True.intro⟩⟩⟩
theorem cornerNode100_3909 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (7,3) (3,1) := by
  exact checkMove (k:=5) big (4,5) (7,3) (3,1) (3,4) (7,3) [(2,0),(2,1),(2,2),(3,0),(3,2),(4,1),(4,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3903 big) (by decide : 4≤5)),⟨(cornerNode100_3891 big),⟨(cornerNode100_3905 big),⟨(liftBudget (cornerNode100_3906 big) (by decide : 4≤5)),⟨(cornerNode100_3901 big),⟨(cornerNode100_3907 big),⟨(cornerNode100_3908 big),True.intro⟩⟩⟩⟩⟩⟩⟩
theorem cornerNode100_3910 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (7,3) (4,1) := by
  exact checkMove (k:=5) big (4,5) (7,3) (4,1) (4,5) (6,2) [(3,0),(3,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1902 big),⟨(cornerNode100_1917 big),⟨(cornerNode100_1918 big),True.intro⟩⟩⟩
theorem cornerNode100_3911 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (7,3) (5,2) := by
  exact checkMove (k:=4) big (3,4) (7,3) (5,2) (3,3) (7,3) [(4,1),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_3422 big),⟨(liftBudget (cornerNode100_3425 big) (by decide : 3≤4)),True.intro⟩⟩
theorem cornerNode100_3912 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (7,3) (4,2) := by
  exact checkMove (k:=5) big (4,5) (7,3) (4,2) (3,4) (7,3) [(3,1),(3,2),(4,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_3900 big),⟨(cornerNode100_3901 big),⟨(cornerNode100_3907 big),⟨(cornerNode100_3911 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3913 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (7,3) (3,2) := by
  exact checkMove (k:=6) big (5,6) (7,3) (3,2) (4,5) (7,3) [(2,1),(2,2),(3,1),(4,1),(4,2)]
    (by decide) (by decide) ⟨(cornerNode100_3877 big),⟨(cornerNode100_3902 big),⟨(cornerNode100_3909 big),⟨(cornerNode100_3910 big),⟨(cornerNode100_3912 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3914 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (7,3) (3,0) := by
  exact checkMove (k:=4) big (4,5) (7,3) (3,0) (4,5) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_322 big),True.intro⟩
theorem cornerNode100_3915 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (7,3) (3,2) := by
  exact checkMove (k:=5) big (4,5) (7,3) (3,2) (3,4) (7,3) [(2,1),(2,2),(3,1),(4,1),(4,2)]
    (by decide) (by decide) ⟨(cornerNode100_3891 big),⟨(cornerNode100_3905 big),⟨(cornerNode100_3900 big),⟨(cornerNode100_3907 big),⟨(cornerNode100_3908 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3916 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (7,3) (5,0) := by
  exact checkMove (k:=4) big (4,5) (7,3) (5,0) (4,5) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2268 big),True.intro⟩
theorem cornerNode100_3917 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (7,3) (6,1) := by
  exact checkMove (k:=3) big (3,4) (7,3) (6,1) (4,3) (7,3) [(5,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_2766 big),⟨(liftBudget (cornerNode100_2769 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_3918 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (7,3) (5,2) := by
  exact checkMove (k:=5) big (4,5) (7,3) (5,2) (3,4) (7,3) [(4,1),(4,2),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_3907 big),⟨(cornerNode100_3908 big),⟨(liftBudget (cornerNode100_3917 big) (by decide : 4≤5)),True.intro⟩⟩⟩
theorem cornerNode100_3919 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (7,3) (4,1) := by
  exact checkMove (k:=6) big (5,6) (7,3) (4,1) (4,5) (7,3) [(3,0),(3,1),(3,2),(4,2),(5,0),(5,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3914 big) (by decide : 5≤6)),⟨(cornerNode100_3909 big),⟨(cornerNode100_3915 big),⟨(cornerNode100_3912 big),⟨(liftBudget (cornerNode100_3916 big) (by decide : 5≤6)),⟨(cornerNode100_3918 big),True.intro⟩⟩⟩⟩⟩⟩
theorem cornerNode100_3920 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (7,3) (5,0) := by
  exact checkMove (k:=3) big (3,4) (7,3) (5,0) (3,4) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_193 big),True.intro⟩
theorem cornerNode100_3921 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (7,2) (5,1) := by
  exact checkMove (k:=3) big (3,4) (7,2) (5,1) (4,3) (7,2) [(4,0),(4,1),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_663 big),⟨(cornerNode100_664 big),⟨(cornerNode100_668 big),True.intro⟩⟩⟩
theorem cornerNode100_3922 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (7,3) (6,0) := by
  exact checkMove (k:=4) big (3,4) (7,3) (6,0) (3,4) (7,2) [(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_3921 big),True.intro⟩
theorem cornerNode100_3923 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (7,3) (6,1) := by
  exact checkMove (k:=5) big (4,5) (7,3) (6,1) (3,4) (7,3) [(5,0),(5,2),(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3920 big) (by decide : 4≤5)),⟨(cornerNode100_3911 big),⟨(cornerNode100_3922 big),True.intro⟩⟩⟩
theorem cornerNode100_3924 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (7,3) (5,2) := by
  exact checkMove (k:=6) big (5,6) (7,3) (5,2) (4,5) (7,3) [(4,1),(4,2),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_3910 big),⟨(cornerNode100_3912 big),⟨(cornerNode100_3923 big),True.intro⟩⟩⟩
theorem cornerNode100_3925 {n : ℕ} (big : 17<n) : Win n 8 (6,7) (7,3) (4,2) := by
  exact checkMove (k:=7) big (6,7) (7,3) (4,2) (5,6) (7,3) [(3,1),(3,2),(4,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_3876 big),⟨(cornerNode100_3913 big),⟨(cornerNode100_3919 big),⟨(cornerNode100_3924 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3926 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (7,1) (4,0) := by
  exact checkMove (k:=5) big (5,6) (7,1) (4,0) (5,6) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1024 big),True.intro⟩
theorem cornerNode100_3927 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (7,3) (5,0) := by
  exact checkMove (k:=6) big (5,6) (7,3) (5,0) (5,6) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_3926 big),True.intro⟩
theorem cornerNode100_3928 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (7,3) (6,0) := by
  exact checkMove (k:=5) big (5,6) (7,3) (6,0) (5,6) (9,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_3868 big),⟨(cornerNode100_3869 big),True.intro⟩⟩
theorem cornerNode100_3929 {n : ℕ} (big : 17<n) : Win n 8 (6,7) (7,3) (6,1) := by
  exact checkMove (k:=7) big (6,7) (7,3) (6,1) (5,6) (7,3) [(5,0),(5,2),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_3927 big),⟨(cornerNode100_3924 big),⟨(liftBudget (cornerNode100_3928 big) (by decide : 6≤7)),True.intro⟩⟩⟩
theorem cornerNode100_3930 {n : ℕ} (big : 17<n) : Win n 9 (6,7) (2,3) (5,2) := by
  exact checkMove (k:=8) big (6,7) (2,3) (5,2) (6,7) (7,3) [(4,1),(4,2),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_3875 big),⟨(cornerNode100_3925 big),⟨(cornerNode100_3929 big),True.intro⟩⟩⟩
theorem cornerNode100_3931 {n : ℕ} (big : 17<n) : Win n 10 (6,7) (2,6) (4,2) := by
  exact checkMove (k:=9) big (6,7) (2,6) (4,2) (6,7) (2,3) [(3,1),(5,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_3864 big),⟨(cornerNode100_3874 big),⟨(cornerNode100_3930 big),True.intro⟩⟩⟩
theorem cornerNode100_3932 {n : ℕ} (big : 17<n) : Win n 8 (5,6) (2,4) (3,1) := by
  exact checkMove (k:=7) big (5,6) (2,4) (3,1) (5,6) (2,3) [(3,0),(4,0),(4,2)]
    (by decide) (by decide) ⟨(cornerNode100_3861 big),⟨(cornerNode100_3862 big),⟨(cornerNode100_3863 big),True.intro⟩⟩⟩
theorem cornerNode100_3933 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (2,2) (3,0) := by
  exact checkMove (k:=5) big (5,6) (2,2) (3,0) (5,6) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1020 big),True.intro⟩
theorem cornerNode100_3934 {n : ℕ} (big : 17<n) : Win n 5 (5,6) (3,1) (6,0) := by
  exact checkMove (k:=4) big (5,6) (3,1) (6,0) (6,5) (3,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1247 big),⟨(cornerNode100_1254 big),True.intro⟩⟩
theorem cornerNode100_3935 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (2,2) (5,0) := by
  exact checkMove (k:=5) big (5,6) (2,2) (5,0) (5,6) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_3934 big),True.intro⟩
theorem cornerNode100_3936 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (2,2) (5,1) := by
  exact checkMove (k:=6) big (5,6) (2,2) (5,1) (5,5) (2,2) [(4,1),(5,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_1273 big),⟨(cornerNode100_1275 big),⟨(cornerNode100_1286 big),⟨(cornerNode100_1332 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3937 {n : ℕ} (big : 17<n) : Win n 8 (5,6) (2,4) (4,1) := by
  exact checkMove (k:=7) big (5,6) (2,4) (4,1) (5,6) (2,2) [(3,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3933 big) (by decide : 6≤7)),⟨(liftBudget (cornerNode100_3935 big) (by decide : 6≤7)),⟨(cornerNode100_3936 big),True.intro⟩⟩⟩
theorem cornerNode100_3938 {n : ℕ} (big : 17<n) : Win n 8 (5,6) (2,4) (4,3) := by
  exact checkMove (k:=7) big (5,6) (2,4) (4,3) (5,5) (2,4) [(3,2),(5,2),(5,3)]
    (by decide) (by decide) ⟨(cornerNode100_2650 big),⟨(cornerNode100_2680 big),⟨(cornerNode100_2681 big),True.intro⟩⟩⟩
theorem cornerNode100_3939 {n : ℕ} (big : 17<n) : Win n 9 (6,7) (2,4) (3,2) := by
  exact checkMove (k:=8) big (6,7) (2,4) (3,2) (5,6) (2,4) [(3,1),(4,1),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_3932 big),⟨(cornerNode100_3937 big),⟨(cornerNode100_3938 big),True.intro⟩⟩⟩
theorem cornerNode100_3940 {n : ℕ} (big : 17<n) : Win n 9 (6,7) (2,4) (5,2) := by
  exact checkMove (k:=8) big (6,7) (2,4) (5,2) (6,6) (2,4) [(4,1),(4,3),(5,3),(6,1),(6,2),(6,3)]
    (by decide) (by decide) ⟨(cornerNode100_2476 big),⟨(cornerNode100_2682 big),⟨(cornerNode100_2637 big),⟨(cornerNode100_3700 big),⟨(cornerNode100_3747 big),⟨(cornerNode100_3770 big),True.intro⟩⟩⟩⟩⟩⟩
theorem cornerNode100_3941 {n : ℕ} (big : 17<n) : Win n 9 (6,7) (2,4) (5,3) := by
  exact checkMove (k:=8) big (6,7) (2,4) (5,3) (6,6) (2,4) [(4,3),(5,2),(6,2),(6,3)]
    (by decide) (by decide) ⟨(cornerNode100_2682 big),⟨(cornerNode100_2635 big),⟨(cornerNode100_3747 big),⟨(cornerNode100_3770 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3942 {n : ℕ} (big : 17<n) : Win n 10 (6,7) (2,6) (4,3) := by
  exact checkMove (k:=9) big (6,7) (2,6) (4,3) (6,7) (2,4) [(3,2),(5,2),(5,3)]
    (by decide) (by decide) ⟨(cornerNode100_3939 big),⟨(cornerNode100_3940 big),⟨(cornerNode100_3941 big),True.intro⟩⟩⟩
theorem cornerNode100_3943 {n : ℕ} (big : 17<n) : Win n 8 (6,7) (5,3) (3,4) := by
  exact checkMove (k:=7) big (6,7) (5,3) (3,4) (5,6) (5,3) [(2,4),(2,5)]
    (by decide) (by decide) ⟨(cornerNode100_2349 big),⟨(cornerNode100_2350 big),True.intro⟩⟩
theorem cornerNode100_3944 {n : ℕ} (big : 17<n) : Win n 4 (4,6) (3,4) (0,6) := by
  exact checkMove (k:=3) big (4,6) (3,4) (0,6) (4,6) (1,4) [(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_2217 big),True.intro⟩
theorem cornerNode100_3945 {n : ℕ} (big : 17<n) : Win n 2 (3,5) (3,4) (0,5) := by
  exact checkMove (k:=1) big (3,5) (3,4) (0,5) (2,6) (3,4) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1011 big),True.intro⟩
theorem cornerNode100_3946 {n : ℕ} (big : 17<n) : Win n 3 (3,5) (3,4) (0,6) := by
  simpa [Prod.swap] using (p1277 big)
theorem cornerNode100_3947 {n : ℕ} (big : 17<n) : Win n 4 (4,6) (3,4) (1,5) := by
  exact checkMove (k:=3) big (4,6) (3,4) (1,5) (3,5) (3,4) [(0,5),(0,6)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3945 big) (by decide : 2≤3)),⟨(cornerNode100_3946 big),True.intro⟩⟩
theorem cornerNode100_3948 {n : ℕ} (big : 17<n) : Win n 5 (5,6) (3,4) (0,5) := by
  exact checkMove (k:=4) big (5,6) (3,4) (0,5) (4,6) (3,4) [(0,6),(1,5)]
    (by decide) (by decide) ⟨(cornerNode100_3944 big),⟨(cornerNode100_3947 big),True.intro⟩⟩
theorem cornerNode100_3949 {n : ℕ} (big : 17<n) : Win n 1 (2,4) (1,9) (0,3) := by
  exact checkMove (k:=0) big (2,4) (1,9) (0,3) (2,4) (1,3) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3950 {n : ℕ} (big : 17<n) : Win n 1 (2,4) (1,9) (0,5) := by
  simpa [Prod.swap] using (p1929 big)
theorem cornerNode100_3951 {n : ℕ} (big : 17<n) : Win n 2 (3,5) (1,9) (0,4) := by
  exact checkMove (k:=1) big (3,5) (1,9) (0,4) (2,4) (1,9) [(0,3),(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_3949 big),⟨(cornerNode100_3950 big),True.intro⟩⟩
theorem cornerNode100_3952 {n : ℕ} (big : 17<n) : Win n 2 (3,5) (1,9) (0,6) := by
  simpa [Prod.swap] using (p1534 big)
theorem cornerNode100_3953 {n : ℕ} (big : 17<n) : Win n 3 (4,5) (1,9) (0,5) := by
  exact checkMove (k:=2) big (4,5) (1,9) (0,5) (3,5) (1,9) [(0,4),(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_3951 big),⟨(cornerNode100_3952 big),True.intro⟩⟩
theorem cornerNode100_3954 {n : ℕ} (big : 17<n) : Win n 3 (4,5) (1,9) (0,7) := by
  exact checkMove (k:=2) big (4,5) (1,9) (0,7) (3,5) (1,9) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_3952 big),True.intro⟩
theorem cornerNode100_3955 {n : ℕ} (big : 17<n) : Win n 4 (5,6) (1,9) (0,6) := by
  exact checkMove (k:=3) big (5,6) (1,9) (0,6) (4,5) (1,9) [(0,5),(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_3953 big),⟨(cornerNode100_3954 big),True.intro⟩⟩
theorem cornerNode100_3956 {n : ℕ} (big : 17<n) : Win n 5 (5,6) (1,4) (0,7) := by
  exact checkMove (k:=4) big (5,6) (1,4) (0,7) (5,6) (1,9) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_3955 big),True.intro⟩
theorem cornerNode100_3957 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (3,4) (0,6) := by
  exact checkMove (k:=5) big (5,6) (3,4) (0,6) (5,6) (1,4) [(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_3956 big),True.intro⟩
theorem cornerNode100_3958 {n : ℕ} (big : 17<n) : Win n 4 (4,7) (3,4) (1,5) := by
  exact checkMove (k:=3) big (4,7) (3,4) (1,5) (3,6) (3,4) [(0,5),(0,6)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1012 big) (by decide : 2≤3)),⟨(cornerNode100_1015 big),True.intro⟩⟩
theorem cornerNode100_3959 {n : ℕ} (big : 17<n) : Win n 2 (2,8) (3,4) (0,9) := by
  exact checkMove (k:=1) big (2,8) (3,4) (0,9) (2,8) (3,10) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_1143 big),True.intro⟩
theorem cornerNode100_3960 {n : ℕ} (big : 17<n) : Win n 3 (3,7) (3,4) (0,8) := by
  exact checkMove (k:=2) big (3,7) (3,4) (0,8) (2,8) (3,4) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_3959 big),True.intro⟩
theorem cornerNode100_3961 {n : ℕ} (big : 17<n) : Win n 3 (3,7) (8,9) (0,7) := by
  exact checkMove (k:=2) big (3,7) (8,9) (0,7) (3,7) (1,9) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1151 big),True.intro⟩
theorem cornerNode100_3962 {n : ℕ} (big : 17<n) : Win n 1 (2,7) (8,9) (0,7) := by
  exact checkMove (k:=0) big (2,7) (8,9) (0,7) (2,7) (0,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3963 {n : ℕ} (big : 17<n) : Win n 2 (3,7) (8,9) (0,8) := by
  exact checkMove (k:=1) big (3,7) (8,9) (0,8) (2,7) (8,9) [(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_3962 big),True.intro⟩
theorem cornerNode100_3964 {n : ℕ} (big : 17<n) : Win n 3 (3,7) (8,9) (1,7) := by
  exact checkMove (k:=2) big (3,7) (8,9) (1,7) (3,7) (1,9) [(0,6),(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_1151 big),⟨(cornerNode100_1156 big),True.intro⟩⟩
theorem cornerNode100_3965 {n : ℕ} (big : 17<n) : Win n 4 (3,7) (3,4) (1,8) := by
  exact checkMove (k:=3) big (3,7) (3,4) (1,8) (3,7) (8,9) [(0,7),(0,8),(1,7)]
    (by decide) (by decide) ⟨(cornerNode100_3961 big),⟨(liftBudget (cornerNode100_3963 big) (by decide : 2≤3)),⟨(cornerNode100_3964 big),True.intro⟩⟩⟩
theorem cornerNode100_3966 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (3,4) (1,7) := by
  exact checkMove (k:=4) big (4,7) (3,4) (1,7) (3,7) (3,4) [(0,6),(0,8),(1,8)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1966 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_3960 big) (by decide : 3≤4)),⟨(cornerNode100_3965 big),True.intro⟩⟩⟩
theorem cornerNode100_3967 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (3,4) (2,7) := by
  exact checkMove (k:=4) big (4,7) (3,4) (2,7) (4,7) (3,7) [(1,6),(1,8)]
    (by decide) (by decide) ⟨(cornerNode100_1179 big),⟨(cornerNode100_1185 big),True.intro⟩⟩
theorem cornerNode100_3968 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (3,4) (2,6) := by
  exact checkMove (k:=5) big (5,6) (3,4) (2,6) (4,7) (3,4) [(1,5),(1,7),(2,7)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3958 big) (by decide : 4≤5)),⟨(cornerNode100_3966 big),⟨(cornerNode100_3967 big),True.intro⟩⟩⟩
theorem cornerNode100_3969 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (4,4) (1,5) := by
  exact checkMove (k:=6) big (5,6) (4,4) (1,5) (5,6) (3,4) [(0,5),(0,6),(2,6)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3948 big) (by decide : 5≤6)),⟨(cornerNode100_3957 big),⟨(cornerNode100_3968 big),True.intro⟩⟩⟩
theorem cornerNode100_3970 {n : ℕ} (big : 17<n) : Win n 4 (3,7) (2,4) (0,5) := by
  simpa [Prod.swap] using (liftBudget (swapWin (p1139 big)) (by decide : 3≤4))
theorem cornerNode100_3971 {n : ℕ} (big : 17<n) : Win n 3 (3,7) (2,4) (1,7) := by
  simpa [Prod.swap] using (swapWin (p1137 big))
theorem cornerNode100_3972 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (2,4) (1,6) := by
  exact checkMove (k:=4) big (4,6) (2,4) (1,6) (3,7) (2,4) [(0,5),(0,7),(1,7)]
    (by decide) (by decide) ⟨(cornerNode100_3970 big),⟨(liftBudget (cornerNode100_2058 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_3971 big) (by decide : 3≤4)),True.intro⟩⟩⟩
theorem cornerNode100_3973 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (2,4) (0,5) := by
  exact checkMove (k:=5) big (5,6) (2,4) (0,5) (4,6) (2,4) [(1,6)]
    (by decide) (by decide) ⟨(cornerNode100_3972 big),True.intro⟩
theorem cornerNode100_3974 {n : ℕ} (big : 17<n) : Win n 1 (2,5) (1,10) (0,4) := by
  exact checkMove (k:=0) big (2,5) (1,10) (0,4) (2,5) (1,4) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3975 {n : ℕ} (big : 17<n) : Win n 1 (2,5) (1,10) (0,6) := by
  simpa [Prod.swap] using (p1334 big)
theorem cornerNode100_3976 {n : ℕ} (big : 17<n) : Win n 2 (3,6) (1,10) (0,5) := by
  exact checkMove (k:=1) big (3,6) (1,10) (0,5) (2,5) (1,10) [(0,4),(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_3974 big),⟨(cornerNode100_3975 big),True.intro⟩⟩
theorem cornerNode100_3977 {n : ℕ} (big : 17<n) : Win n 3 (4,5) (1,10) (0,6) := by
  exact checkMove (k:=2) big (4,5) (1,10) (0,6) (3,6) (1,10) [(0,5),(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_3976 big),⟨(cornerNode100_2227 big),True.intro⟩⟩
theorem cornerNode100_3978 {n : ℕ} (big : 17<n) : Win n 3 (4,5) (1,10) (0,8) := by
  exact checkMove (k:=2) big (4,5) (1,10) (0,8) (3,6) (1,10) [(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_2227 big),True.intro⟩
theorem cornerNode100_3979 {n : ℕ} (big : 17<n) : Win n 4 (5,6) (1,10) (0,7) := by
  exact checkMove (k:=3) big (5,6) (1,10) (0,7) (4,5) (1,10) [(0,6),(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_3977 big),⟨(cornerNode100_3978 big),True.intro⟩⟩
theorem cornerNode100_3980 {n : ℕ} (big : 17<n) : Win n 5 (5,6) (1,5) (0,8) := by
  exact checkMove (k:=4) big (5,6) (1,5) (0,8) (5,6) (1,10) [(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_3979 big),True.intro⟩
theorem cornerNode100_3981 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (2,4) (0,7) := by
  exact checkMove (k:=5) big (5,6) (2,4) (0,7) (5,6) (1,5) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_3980 big),True.intro⟩
theorem cornerNode100_3982 {n : ℕ} (big : 17<n) : Win n 4 (4,7) (2,9) (1,7) := by
  exact checkMove (k:=3) big (4,7) (2,9) (1,7) (3,6) (2,9) [(0,6),(0,8),(1,6)]
    (by decide) (by decide) ⟨(cornerNode100_2224 big),⟨(cornerNode100_2228 big),⟨(cornerNode100_2229 big),True.intro⟩⟩⟩
theorem cornerNode100_3983 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (2,4) (0,8) := by
  exact checkMove (k:=4) big (4,7) (2,4) (0,8) (4,7) (2,9) [(1,7)]
    (by decide) (by decide) ⟨(cornerNode100_3982 big),True.intro⟩
theorem cornerNode100_3984 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (2,4) (1,6) := by
  exact checkMove (k:=4) big (4,7) (2,4) (1,6) (3,7) (2,4) [(0,5),(0,7),(1,7)]
    (by decide) (by decide) ⟨(cornerNode100_3970 big),⟨(liftBudget (cornerNode100_2058 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_3971 big) (by decide : 3≤4)),True.intro⟩⟩⟩
theorem cornerNode100_3985 {n : ℕ} (big : 17<n) : Win n 3 (3,8) (2,4) (0,7) := by
  exact checkMove (k:=2) big (3,8) (2,4) (0,7) (2,7) (2,4) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_2057 big),True.intro⟩
theorem cornerNode100_3986 {n : ℕ} (big : 17<n) : Win n 2 (2,8) (2,4) (0,7) := by
  exact checkMove (k:=1) big (2,8) (2,4) (0,7) (2,8) (1,5) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_1141 big),True.intro⟩
theorem cornerNode100_3987 {n : ℕ} (big : 17<n) : Win n 1 (2,8) (8,10) (0,8) := by
  exact checkMove (k:=0) big (2,8) (8,10) (0,8) (2,8) (0,2) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3988 {n : ℕ} (big : 17<n) : Win n 2 (2,8) (2,4) (0,9) := by
  exact checkMove (k:=1) big (2,8) (2,4) (0,9) (2,8) (8,10) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_3987 big),True.intro⟩
theorem cornerNode100_3989 {n : ℕ} (big : 17<n) : Win n 3 (3,8) (2,4) (0,8) := by
  exact checkMove (k:=2) big (3,8) (2,4) (0,8) (2,8) (2,4) [(0,7),(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_3986 big),⟨(cornerNode100_3988 big),True.intro⟩⟩
theorem cornerNode100_3990 {n : ℕ} (big : 17<n) : Win n 4 (3,8) (2,4) (0,9) := by
  exact checkMove (k:=3) big (3,8) (2,4) (0,9) (3,8) (2,10) [(1,8)]
    (by decide) (by decide) ⟨(cornerNode100_3800 big),True.intro⟩
theorem cornerNode100_3991 {n : ℕ} (big : 17<n) : Win n 4 (3,8) (2,4) (1,7) := by
  exact checkMove (k:=3) big (3,8) (2,4) (1,7) (3,8) (1,5) [(0,7),(0,8)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1166 big) (by decide : 2≤3)),⟨(cornerNode100_1170 big),True.intro⟩⟩
theorem cornerNode100_3992 {n : ℕ} (big : 17<n) : Win n 4 (3,8) (2,4) (1,9) := by
  exact checkMove (k:=3) big (3,8) (2,4) (1,9) (3,8) (2,11) [(0,8),(0,10),(1,8)]
    (by decide) (by decide) ⟨(cornerNode100_3805 big),⟨(cornerNode100_3809 big),⟨(cornerNode100_3810 big),True.intro⟩⟩⟩
theorem cornerNode100_3993 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (2,4) (1,8) := by
  exact checkMove (k:=4) big (4,7) (2,4) (1,8) (3,8) (2,4) [(0,7),(0,8),(0,9),(1,7),(1,9)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3985 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_3989 big) (by decide : 3≤4)),⟨(cornerNode100_3990 big),⟨(cornerNode100_3991 big),⟨(cornerNode100_3992 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3994 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (2,4) (1,7) := by
  exact checkMove (k:=5) big (5,6) (2,4) (1,7) (4,7) (2,4) [(0,7),(0,8),(1,6),(1,8)]
    (by decide) (by decide) ⟨(cornerNode100_2055 big),⟨(cornerNode100_3983 big),⟨(cornerNode100_3984 big),⟨(cornerNode100_3993 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3995 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (4,4) (1,6) := by
  exact checkMove (k:=6) big (5,6) (4,4) (1,6) (5,6) (2,4) [(0,5),(0,7),(1,7)]
    (by decide) (by decide) ⟨(cornerNode100_3973 big),⟨(cornerNode100_3981 big),⟨(cornerNode100_3994 big),True.intro⟩⟩⟩
theorem cornerNode100_3997 {n : ℕ} (big : 17<n) : Win n 2 (3,4) (4,6) (0,3) := by
  simpa [Prod.swap] using (p1006 big)
theorem cornerNode100_3998 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (4,6) (0,4) := by
  simpa [Prod.swap] using (swapWin (p125 big))
theorem cornerNode100_3999 {n : ℕ} (big : 17<n) : Win n 2 (3,4) (4,6) (0,5) := by
  simpa [Prod.swap] using (p1012 big)
theorem cornerNode100_4002 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (4,6) (1,5) := by
  simpa [Prod.swap] using (p1004 big)
theorem cornerNode100_4003 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (4,6) (1,4) := by
  exact checkMove (k:=4) big (4,5) (4,6) (1,4) (3,4) (4,6) [(0,3),(0,4),(0,5),(1,5)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3997 big) (by decide : 2≤4)),⟨(liftBudget (cornerNode100_3998 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_3999 big) (by decide : 2≤4)),⟨(cornerNode100_4002 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4004 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (4,6) (1,4) := by
  exact checkMove (k:=2) big (3,4) (4,6) (1,4) (3,4) (1,6) [(0,3),(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_1049 big),⟨(cornerNode100_1051 big),True.intro⟩⟩
theorem cornerNode100_4005 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (4,6) (1,5) := by
  exact checkMove (k:=3) big (4,5) (4,6) (1,5) (3,4) (4,6) [(0,4),(0,5),(1,4)]
    (by decide) (by decide) ⟨(cornerNode100_3998 big),⟨(liftBudget (cornerNode100_3999 big) (by decide : 2≤3)),⟨(cornerNode100_4004 big),True.intro⟩⟩⟩
theorem cornerNode100_4006 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (4,6) (2,5) := by
  exact checkMove (k:=5) big (5,6) (4,6) (2,5) (4,5) (4,6) [(1,4),(1,5)]
    (by decide) (by decide) ⟨(cornerNode100_4003 big),⟨(liftBudget (cornerNode100_4005 big) (by decide : 4≤5)),True.intro⟩⟩

#print axioms cornerNode100_4006
end OMA.S_oeis_a225551.SolUpper100
