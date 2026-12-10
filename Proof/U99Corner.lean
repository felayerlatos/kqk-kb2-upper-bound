import SolRing
import U96Top
import U91Graph02
import U91Graph03
import U91Graph04
import U91Graph06
import U91Graph07
import U91Graph08
import U91Graph09
import U91Graph13
import U91Graph14
import U91Graph22
import U91HighGraph03
import U91HighGraph07
import U93Rows0600
import U93Rows0700
import U93Rows0900
import U93Rows1101
import U93Rows1200
import U93Rows1300
import U93Rows1301
import U93Rows1400
import U93Rows1500
import U93Rows1501

namespace OMA.S_oeis_a225551.SolUpper99
open KnightRun SolHandoff.RingCert SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper96
open EdgeBridge (After tr)
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1800000

private theorem node99_571 {n : ℕ} (big : 31≤n) : Win n 13 (5,5) (14,6) (11,4) := by
  have fit : Room91 n 11 ⟨-9,3,9⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((liftBudget (seat93_2409 fit) (by decide : 11≤13)) : Win n 13 _ _ _)
private theorem node99_972 {n : ℕ} (big : 31≤n) : Win n 13 (5,5) (14,6) (11,5) := by
  have fit : Room91 n 11 ⟨-9,5,9⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((seat93_2410 fit) : Win n 13 _ _ _)
private theorem node99_1179 {n : ℕ} (big : 31≤n) : Win n 13 (5,5) (14,6) (13,4) := by
  have fit : Room91 n 13 ⟨-11,4,9⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((seat93_2473 fit) : Win n 13 _ _ _)
private theorem node99_1180 {n : ℕ} (big : 31≤n) : Win n 12 (5,5) (15,6) (12,4) := by
  have fit : Room91 n 12 ⟨-10,4,9⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((seat93_2476 fit) : Win n 12 _ _ _)
private theorem node99_1181 {n : ℕ} (big : 31≤n) : Win n 14 (5,5) (15,6) (12,5) := by
  have fit : Room91 n 12 ⟨-10,5,9⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((seat93_2477 fit) : Win n 14 _ _ _)
private theorem node99_1564 {n : ℕ} (big : 31≤n) : Win n 14 (5,5) (15,6) (14,4) := by
  have fit : Room91 n 14 ⟨-12,4,9⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((seat93_2591 fit) : Win n 14 _ _ _)
private theorem node99_1565 {n : ℕ} (big : 31≤n) : Win n 13 (5,5) (16,6) (13,4) := by
  have fit : Room91 n 13 ⟨-11,4,9⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((seat93_3805 fit) : Win n 13 _ _ _)
private theorem node99_1566 {n : ℕ} (big : 31≤n) : Win n 15 (5,5) (16,6) (13,5) := by
  have fit : Room91 n 13 ⟨-11,5,9⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((seat93_3806 fit) : Win n 15 _ _ _)
private theorem node99_1905 {n : ℕ} (big : 31≤n) : Win n 15 (5,5) (16,6) (15,4) := by
  have fit : Room91 n 15 ⟨-11,4,8⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((seat93_3889 fit) : Win n 15 _ _ _)
private theorem node99_1906 {n : ℕ} (big : 31≤n) : Win n 11 (5,5) (12,7) (9,5) := by
  have fit : Room91 n 9 ⟨-6,3,7⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((seat93_2316 fit) : Win n 11 _ _ _)
private theorem node99_2048 {n : ℕ} (big : 31≤n) : Win n 13 (5,5) (12,7) (9,6) := by
  have fit : Room91 n 9 ⟨-7,3,7⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((seat93_2317 fit) : Win n 13 _ _ _)
private theorem node99_2049 {n : ℕ} (big : 31≤n) : Win n 13 (5,5) (12,7) (11,5) := by
  have fit : Room91 n 11 ⟨-9,5,9⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((seat93_2403 fit) : Win n 13 _ _ _)
private theorem node99_2050 {n : ℕ} (big : 31≤n) : Win n 12 (5,5) (13,7) (10,5) := by
  have fit : Room91 n 10 ⟨-8,3,9⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((seat93_2407 fit) : Win n 12 _ _ _)
private theorem node99_2051 {n : ℕ} (big : 31≤n) : Win n 14 (5,5) (13,7) (10,6) := by
  have fit : Room91 n 10 ⟨-8,6,9⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((seat93_2408 fit) : Win n 14 _ _ _)
private theorem node99_2052 {n : ℕ} (big : 31≤n) : Win n 14 (5,5) (13,7) (12,5) := by
  have fit : Room91 n 12 ⟨-10,5,9⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((seat93_2474 fit) : Win n 14 _ _ _)
private theorem node99_2053 {n : ℕ} (big : 31≤n) : Win n 13 (5,5) (14,7) (11,5) := by
  have fit : Room91 n 11 ⟨-9,5,9⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((seat93_2406 fit) : Win n 13 _ _ _)
private theorem node99_2054 {n : ℕ} (big : 31≤n) : Win n 15 (5,5) (14,7) (11,6) := by
  have fit : Room91 n 11 ⟨-9,6,9⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((seat93_2475 fit) : Win n 15 _ _ _)
private theorem node99_2055 {n : ℕ} (big : 31≤n) : Win n 15 (5,5) (14,7) (13,5) := by
  have fit : Room91 n 13 ⟨-11,5,9⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((seat93_2592 fit) : Win n 15 _ _ _)
private theorem node99_2117 {n : ℕ} (big : 31≤n) : Win n 13 (5,5) (10,8) (7,6) := by
  have fit : Room91 n 7 ⟨-6,6,8⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((liftBudget (seat91_441 fit) (by decide : 11≤13)) : Win n 13 _ _ _)
private theorem node99_2175 {n : ℕ} (big : 31≤n) : Win n 10 (5,5) (7,10) (5,7) := by
  simpa [tr,Prod.swap] using ((swapWin (p1172 (by omega : 17<n))) : Win n 10 _ _ _)
private theorem node99_2320 {n : ℕ} (big : 31≤n) : Win n 11 (5,5) (7,10) (6,8) := by
  simpa [tr,Prod.swap] using ((swapWin (p1171 (by omega : 17<n))) : Win n 11 _ _ _)
private theorem node99_2321 {n : ℕ} (big : 31≤n) : Win n 12 (5,5) (9,8) (6,7) := by
  exact checkMove (k:=11) (by omega) (5,5) (9,8) (6,7) (5,5) (7,10) [(5,7),(6,8)]
    (by decide) (by decide) ⟨(liftBudget (node99_2175 big) (by decide : 10≤11)),⟨(node99_2320 big),True.intro⟩⟩
private theorem node99_2567 {n : ℕ} (big : 31≤n) : Win n 12 (5,5) (9,8) (8,6) := by
  have fit : Room91 n 8 ⟨-8,4,8⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((seat91_272 fit) : Win n 12 _ _ _)
private theorem node99_2568 {n : ℕ} (big : 31≤n) : Win n 13 (5,5) (10,8) (7,7) := by
  exact checkMove (k:=12) (by omega) (5,5) (10,8) (7,7) (5,5) (9,8) [(6,7),(8,6)]
    (by decide) (by decide) ⟨(node99_2321 big),⟨(node99_2567 big),True.intro⟩⟩
private theorem node99_2569 {n : ℕ} (big : 31≤n) : Win n 13 (5,5) (10,8) (9,6) := by
  have fit : Room91 n 9 ⟨-8,6,8⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((seat91_446 fit) : Win n 13 _ _ _)
private theorem node99_2573 {n : ℕ} (big : 31≤n) : Win n 14 (5,5) (11,8) (8,6) := by
  have fit : Room91 n 8 ⟨-7,6,8⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((liftBudget (seat91_300 fit) (by decide : 12≤14)) : Win n 14 _ _ _)
private theorem node99_2868 {n : ℕ} (big : 31≤n) : Win n 14 (5,5) (11,8) (8,7) := by
  have fit : Room91 n 8 ⟨-8,6,8⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((seat91_923 fit) : Win n 14 _ _ _)
private theorem node99_2869 {n : ℕ} (big : 31≤n) : Win n 14 (5,5) (11,8) (10,6) := by
  have fit : Room91 n 10 ⟨-10,6,9⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((seat91_924 fit) : Win n 14 _ _ _)
private theorem node99_2870 {n : ℕ} (big : 31≤n) : Win n 13 (5,5) (12,8) (9,6) := by
  have fit : Room91 n 9 ⟨-8,6,8⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((seat91_695 fit) : Win n 13 _ _ _)
private theorem node99_2871 {n : ℕ} (big : 31≤n) : Win n 15 (5,5) (12,8) (9,7) := by
  have fit : Room91 n 9 ⟨-8,4,8⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((seat93_160 fit) : Win n 15 _ _ _)
private theorem node99_2872 {n : ℕ} (big : 31≤n) : Win n 15 (5,5) (12,8) (11,6) := by
  have fit : Room91 n 11 ⟨-10,6,8⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((seat91_705 fit) : Win n 15 _ _ _)
private theorem node99_2873 {n : ℕ} (big : 31≤n) : Win n 10 (5,5) (8,9) (5,7) := by
  have fit : Room91 n 7 ⟨-4,5,8⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((liftBudget (swapWin (seat91_867 fit)) (by decide : 9≤10)) : Win n 10 _ _ _)
private theorem node99_2988 {n : ℕ} (big : 31≤n) : Win n 12 (5,5) (8,9) (5,8) := by
  have fit : Room91 n 8 ⟨-8,6,8⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((liftBudget (swapWin (seat91_871 fit)) (by decide : 11≤12)) : Win n 12 _ _ _)
private theorem node99_3386 {n : ℕ} (big : 31≤n) : Win n 13 (5,5) (8,9) (7,7) := by
  have fit : Room91 n 7 ⟨-7,5,8⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((swapWin (seat91_868 fit)) : Win n 13 _ _ _)
private theorem node99_3389 {n : ℕ} (big : 31≤n) : Win n 11 (5,5) (9,9) (6,7) := by
  have fit : Room91 n 7 ⟨-6,5,9⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((swapWin (seat91_2295 fit)) : Win n 11 _ _ _)
private theorem node99_3390 {n : ℕ} (big : 31≤n) : Win n 11 (6,6) (9,9) (5,8) := by
  have fit : Room91 n 8 ⟨-8,5,9⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((swapWin (highSeat91_708 fit)) : Win n 11 _ _ _)
private theorem node99_3684 {n : ℕ} (big : 31≤n) : Win n 13 (6,6) (9,9) (7,8) := by
  have fit : Room91 n 8 ⟨-7,6,9⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((swapWin (highSeat91_709 fit)) : Win n 13 _ _ _)
private theorem node99_3685 {n : ℕ} (big : 31≤n) : Win n 14 (5,5) (9,9) (6,8) := by
  exact checkMove (k:=13) (by omega) (5,5) (9,9) (6,8) (6,6) (9,9) [(5,8),(7,8)]
    (by decide) (by decide) ⟨(liftBudget (node99_3390 big) (by decide : 11≤13)),⟨(node99_3684 big),True.intro⟩⟩
private theorem node99_3686 {n : ℕ} (big : 31≤n) : Win n 12 (6,6) (9,9) (8,6) := by
  have fit : Room91 n 8 ⟨-8,4,9⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((seat91_913 fit) : Win n 12 _ _ _)
private theorem node99_3687 {n : ℕ} (big : 31≤n) : Win n 14 (5,5) (9,9) (8,7) := by
  exact checkMove (k:=13) (by omega) (5,5) (9,9) (8,7) (6,6) (9,9) [(7,8),(8,6)]
    (by decide) (by decide) ⟨(node99_3684 big),⟨(liftBudget (node99_3686 big) (by decide : 12≤13)),True.intro⟩⟩
private theorem node99_3688 {n : ℕ} (big : 31≤n) : Win n 12 (5,5) (8,9) (6,8) := by
  have fit : Room91 n 8 ⟨-8,4,8⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((swapWin (seat91_272 fit)) : Win n 12 _ _ _)
private theorem node99_3689 {n : ℕ} (big : 31≤n) : Win n 11 (5,5) (8,8) (6,7) := by
  simpa [tr,Prod.swap] using ((p1660 (by omega : 17<n)) : Win n 11 _ _ _)
private theorem node99_3691 {n : ℕ} (big : 31≤n) : Win n 11 (5,5) (8,8) (7,5) := by
  simpa [tr,Prod.swap] using ((liftBudget (p1661 (by omega : 17<n)) (by decide : 10≤11)) : Win n 11 _ _ _)
private theorem node99_3692 {n : ℕ} (big : 31≤n) : Win n 12 (5,5) (8,9) (7,6) := by
  exact checkMove (k:=11) (by omega) (5,5) (8,9) (7,6) (5,5) (8,8) [(6,7),(7,5)]
    (by decide) (by decide) ⟨(node99_3689 big),⟨(node99_3691 big),True.intro⟩⟩
private theorem node99_3693 {n : ℕ} (big : 31≤n) : Win n 13 (5,5) (10,9) (7,7) := by
  exact checkMove (k:=12) (by omega) (5,5) (10,9) (7,7) (5,5) (8,9) [(6,8),(7,6)]
    (by decide) (by decide) ⟨(node99_3688 big),⟨(node99_3692 big),True.intro⟩⟩
private theorem node99_3694 {n : ℕ} (big : 31≤n) : Win n 15 (5,5) (10,9) (7,8) := by
  exact checkMove (k:=14) (by omega) (5,5) (10,9) (7,8) (5,5) (9,9) [(6,7),(6,8),(8,7)]
    (by decide) (by decide) ⟨(liftBudget (node99_3389 big) (by decide : 11≤14)),⟨(node99_3685 big),⟨(node99_3687 big),True.intro⟩⟩⟩
private theorem node99_3695 {n : ℕ} (big : 31≤n) : Win n 15 (5,5) (10,9) (9,7) := by
  have fit : Room91 n 9 ⟨-8,4,9⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((seat93_1345 fit) : Win n 15 _ _ _)
private theorem node99_3844 {n : ℕ} (big : 31≤n) : Win n 13 (5,5) (6,10) (3,8) := by
  have fit : Room91 n 8 ⟨-6,5,6⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((liftBudget (swapWin (seat91_700 fit)) (by decide : 8≤13)) : Win n 13 _ _ _)
private theorem node99_3864 {n : ℕ} (big : 31≤n) : Win n 12 (5,5) (6,10) (3,9) := by
  have fit : Room91 n 9 ⟨-5,1,6⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((liftBudget (swapWin (seat91_1391 fit)) (by decide : 8≤12)) : Win n 12 _ _ _)
private theorem node99_3869 {n : ℕ} (big : 31≤n) : Win n 10 (5,5) (6,10) (5,8) := by
  have fit : Room91 n 8 ⟨-4,5,6⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((liftBudget (swapWin (seat91_701 fit)) (by decide : 9≤10)) : Win n 10 _ _ _)
private theorem node99_3891 {n : ℕ} (big : 31≤n) : Win n 12 (5,5) (7,10) (4,8) := by
  have fit : Room91 n 8 ⟨-5,2,7⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((liftBudget (swapWin (seat93_44 fit)) (by decide : 9≤12)) : Win n 12 _ _ _)
private theorem node99_3892 {n : ℕ} (big : 31≤n) : Win n 14 (5,5) (7,10) (4,9) := by
  have fit : Room91 n 9 ⟨-6,4,8⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((liftBudget (swapWin (seat91_1404 fit)) (by decide : 10≤14)) : Win n 14 _ _ _)
private theorem node99_4044 {n : ℕ} (big : 31≤n) : Win n 15 (5,5) (8,10) (5,8) := by
  have fit : Room91 n 8 ⟨-7,5,8⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((liftBudget (swapWin (seat91_699 fit)) (by decide : 10≤15)) : Win n 15 _ _ _)
private theorem node99_4045 {n : ℕ} (big : 31≤n) : Win n 15 (5,5) (8,10) (5,9) := by
  have fit : Room91 n 9 ⟨-8,5,8⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((liftBudget (swapWin (seat91_918 fit)) (by decide : 12≤15)) : Win n 15 _ _ _)
private theorem node99_4046 {n : ℕ} (big : 31≤n) : Win n 13 (5,5) (8,10) (7,8) := by
  have fit : Room91 n 8 ⟨-7,5,8⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((swapWin (seat91_917 fit)) : Win n 13 _ _ _)
private theorem node99_4050 {n : ℕ} (big : 31≤n) : Win n 9 (5,5) (4,11) (1,9) := by
  have fit : Room91 n 9 ⟨-6,3,9⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((liftBudget (swapWin (seat93_795 fit)) (by decide : 7≤9)) : Win n 9 _ _ _)
private theorem node99_4063 {n : ℕ} (big : 31≤n) : Win n 12 (5,5) (4,11) (1,10) := by
  have fit : Room91 n 10 ⟨-5,3,5⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((liftBudget (swapWin (seat93_801 fit)) (by decide : 7≤12)) : Win n 12 _ _ _)
private theorem node99_4064 {n : ℕ} (big : 31≤n) : Win n 8 (5,5) (4,11) (3,9) := by
  have fit : Room91 n 9 ⟨-6,2,5⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((liftBudget (swapWin (highSeat91_353 fit)) (by decide : 7≤8)) : Win n 8 _ _ _)
private theorem node99_4068 {n : ℕ} (big : 31≤n) : Win n 10 (5,5) (5,11) (2,9) := by
  have fit : Room91 n 9 ⟨-6,5,8⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((liftBudget (swapWin (seat91_1455 fit)) (by decide : 8≤10)) : Win n 10 _ _ _)
private theorem node99_4069 {n : ℕ} (big : 31≤n) : Win n 13 (5,5) (5,11) (2,10) := by
  have fit : Room91 n 10 ⟨-6,3,8⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((liftBudget (swapWin (seat91_1457 fit)) (by decide : 8≤13)) : Win n 13 _ _ _)
private theorem node99_4095 {n : ℕ} (big : 31≤n) : Win n 9 (5,5) (5,11) (4,9) := by
  have fit : Room91 n 9 ⟨-6,3,8⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((liftBudget (swapWin (seat91_1456 fit)) (by decide : 8≤9)) : Win n 9 _ _ _)
private theorem node99_4101 {n : ℕ} (big : 31≤n) : Win n 11 (5,5) (6,11) (3,9) := by
  have fit : Room91 n 9 ⟨-5,2,6⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((liftBudget (swapWin (seat91_1446 fit)) (by decide : 8≤11)) : Win n 11 _ _ _)
private theorem node99_4102 {n : ℕ} (big : 31≤n) : Win n 14 (5,5) (6,11) (3,10) := by
  have fit : Room91 n 10 ⟨-7,4,8⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((liftBudget (swapWin (seat91_1458 fit)) (by decide : 9≤14)) : Win n 14 _ _ _)
private theorem node99_4138 {n : ℕ} (big : 31≤n) : Win n 12 (5,5) (6,11) (5,9) := by
  have fit : Room91 n 9 ⟨-7,5,6⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((liftBudget (swapWin (seat91_852 fit)) (by decide : 10≤12)) : Win n 12 _ _ _)
private theorem node99_4140 {n : ℕ} (big : 31≤n) : Win n 9 (5,5) (3,12) (0,10) := by
  have fit : Room91 n 10 ⟨-6,2,5⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((liftBudget (swapWin (seat93_869 fit)) (by decide : 6≤9)) : Win n 9 _ _ _)
private theorem node99_4145 {n : ℕ} (big : 31≤n) : Win n 10 (5,5) (3,12) (0,11) := by
  have fit : Room91 n 11 ⟨-6,1,5⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((liftBudget (swapWin (seat93_871 fit)) (by decide : 6≤10)) : Win n 10 _ _ _)
private theorem node99_4150 {n : ℕ} (big : 31≤n) : Win n 9 (5,5) (3,12) (2,10) := by
  have fit : Room91 n 10 ⟨-6,2,5⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((liftBudget (swapWin (seat91_839 fit)) (by decide : 7≤9)) : Win n 9 _ _ _)
private theorem node99_4151 {n : ℕ} (big : 31≤n) : Win n 12 (5,5) (4,12) (1,10) := by
  have fit : Room91 n 10 ⟨-6,3,5⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((liftBudget (swapWin (seat93_809 fit)) (by decide : 7≤12)) : Win n 12 _ _ _)
private theorem node99_4152 {n : ℕ} (big : 31≤n) : Win n 11 (5,5) (4,12) (1,11) := by
  have fit : Room91 n 11 ⟨-6,1,5⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((liftBudget (swapWin (seat93_813 fit)) (by decide : 7≤11)) : Win n 11 _ _ _)
private theorem node99_4153 {n : ℕ} (big : 31≤n) : Win n 8 (5,5) (4,12) (3,10) := by
  have fit : Room91 n 10 ⟨-5,2,5⟩ := by simp [Room91];omega
  simpa [tr,Prod.swap] using ((liftBudget (swapWin (seat93_810 fit)) (by decide : 7≤8)) : Win n 8 _ _ _)
private theorem leaf99_0 {n : ℕ} (big : 31≤n) : After n 13 (5,5) (14,6) (12,5) := by
  exact checkAfter (k:=13) (by omega) (5,5) (14,6) (12,5) [(11,4),(11,5),(13,4)]
    (by decide) ⟨(node99_571 big),⟨(node99_972 big),⟨(node99_1179 big),True.intro⟩⟩⟩
private theorem leaf99_1 {n : ℕ} (big : 31≤n) : After n 14 (5,5) (15,6) (13,5) := by
  exact checkAfter (k:=14) (by omega) (5,5) (15,6) (13,5) [(12,4),(12,5),(14,4)]
    (by decide) ⟨(liftBudget (node99_1180 big) (by decide : 12≤14)),⟨(node99_1181 big),⟨(node99_1564 big),True.intro⟩⟩⟩
private theorem leaf99_2 {n : ℕ} (big : 31≤n) : After n 15 (5,5) (16,6) (14,5) := by
  exact checkAfter (k:=15) (by omega) (5,5) (16,6) (14,5) [(13,4),(13,5),(15,4)]
    (by decide) ⟨(liftBudget (node99_1565 big) (by decide : 13≤15)),⟨(node99_1566 big),⟨(node99_1905 big),True.intro⟩⟩⟩
private theorem leaf99_3 {n : ℕ} (big : 31≤n) : After n 13 (5,5) (12,7) (10,6) := by
  exact checkAfter (k:=13) (by omega) (5,5) (12,7) (10,6) [(9,5),(9,6),(11,5)]
    (by decide) ⟨(liftBudget (node99_1906 big) (by decide : 11≤13)),⟨(node99_2048 big),⟨(node99_2049 big),True.intro⟩⟩⟩
private theorem leaf99_4 {n : ℕ} (big : 31≤n) : After n 14 (5,5) (13,7) (11,6) := by
  exact checkAfter (k:=14) (by omega) (5,5) (13,7) (11,6) [(10,5),(10,6),(12,5)]
    (by decide) ⟨(liftBudget (node99_2050 big) (by decide : 12≤14)),⟨(node99_2051 big),⟨(node99_2052 big),True.intro⟩⟩⟩
private theorem leaf99_5 {n : ℕ} (big : 31≤n) : After n 15 (5,5) (14,7) (12,6) := by
  exact checkAfter (k:=15) (by omega) (5,5) (14,7) (12,6) [(11,5),(11,6),(13,5)]
    (by decide) ⟨(liftBudget (node99_2053 big) (by decide : 13≤15)),⟨(node99_2054 big),⟨(node99_2055 big),True.intro⟩⟩⟩
private theorem leaf99_6 {n : ℕ} (big : 31≤n) : After n 13 (5,5) (10,8) (8,7) := by
  exact checkAfter (k:=13) (by omega) (5,5) (10,8) (8,7) [(7,6),(7,7),(9,6)]
    (by decide) ⟨(node99_2117 big),⟨(node99_2568 big),⟨(node99_2569 big),True.intro⟩⟩⟩
private theorem leaf99_7 {n : ℕ} (big : 31≤n) : After n 14 (5,5) (11,8) (9,7) := by
  exact checkAfter (k:=14) (by omega) (5,5) (11,8) (9,7) [(8,6),(8,7),(10,6)]
    (by decide) ⟨(node99_2573 big),⟨(node99_2868 big),⟨(node99_2869 big),True.intro⟩⟩⟩
private theorem leaf99_8 {n : ℕ} (big : 31≤n) : After n 15 (5,5) (12,8) (10,7) := by
  exact checkAfter (k:=15) (by omega) (5,5) (12,8) (10,7) [(9,6),(9,7),(11,6)]
    (by decide) ⟨(liftBudget (node99_2870 big) (by decide : 13≤15)),⟨(node99_2871 big),⟨(node99_2872 big),True.intro⟩⟩⟩
private theorem leaf99_9 {n : ℕ} (big : 31≤n) : After n 13 (5,5) (8,9) (6,8) := by
  exact checkAfter (k:=13) (by omega) (5,5) (8,9) (6,8) [(5,7),(5,8),(7,7)]
    (by decide) ⟨(liftBudget (node99_2873 big) (by decide : 10≤13)),⟨(liftBudget (node99_2988 big) (by decide : 12≤13)),⟨(node99_3386 big),True.intro⟩⟩⟩
private theorem leaf99_10 {n : ℕ} (big : 31≤n) : After n 14 (5,5) (9,9) (7,8) := by
  exact checkAfter (k:=14) (by omega) (5,5) (9,9) (7,8) [(6,7),(6,8),(8,7)]
    (by decide) ⟨(liftBudget (node99_3389 big) (by decide : 11≤14)),⟨(node99_3685 big),⟨(node99_3687 big),True.intro⟩⟩⟩
private theorem leaf99_11 {n : ℕ} (big : 31≤n) : After n 15 (5,5) (10,9) (8,8) := by
  exact checkAfter (k:=15) (by omega) (5,5) (10,9) (8,8) [(7,7),(7,8),(9,7)]
    (by decide) ⟨(liftBudget (node99_3693 big) (by decide : 13≤15)),⟨(node99_3694 big),⟨(node99_3695 big),True.intro⟩⟩⟩
private theorem leaf99_12 {n : ℕ} (big : 31≤n) : After n 13 (5,5) (6,10) (4,9) := by
  exact checkAfter (k:=13) (by omega) (5,5) (6,10) (4,9) [(3,8),(3,9),(5,8)]
    (by decide) ⟨(node99_3844 big),⟨(liftBudget (node99_3864 big) (by decide : 12≤13)),⟨(liftBudget (node99_3869 big) (by decide : 10≤13)),True.intro⟩⟩⟩
private theorem leaf99_13 {n : ℕ} (big : 31≤n) : After n 14 (5,5) (7,10) (5,9) := by
  exact checkAfter (k:=14) (by omega) (5,5) (7,10) (5,9) [(4,8),(4,9),(6,8)]
    (by decide) ⟨(liftBudget (node99_3891 big) (by decide : 12≤14)),⟨(node99_3892 big),⟨(liftBudget (node99_2320 big) (by decide : 11≤14)),True.intro⟩⟩⟩
private theorem leaf99_14 {n : ℕ} (big : 31≤n) : After n 15 (5,5) (8,10) (6,9) := by
  exact checkAfter (k:=15) (by omega) (5,5) (8,10) (6,9) [(5,8),(5,9),(7,8)]
    (by decide) ⟨(node99_4044 big),⟨(node99_4045 big),⟨(liftBudget (node99_4046 big) (by decide : 13≤15)),True.intro⟩⟩⟩
private theorem leaf99_15 {n : ℕ} (big : 31≤n) : After n 13 (5,5) (4,11) (2,10) := by
  exact checkAfter (k:=13) (by omega) (5,5) (4,11) (2,10) [(1,9),(1,10),(3,9)]
    (by decide) ⟨(liftBudget (node99_4050 big) (by decide : 9≤13)),⟨(liftBudget (node99_4063 big) (by decide : 12≤13)),⟨(liftBudget (node99_4064 big) (by decide : 8≤13)),True.intro⟩⟩⟩
private theorem leaf99_16 {n : ℕ} (big : 31≤n) : After n 14 (5,5) (5,11) (3,10) := by
  exact checkAfter (k:=14) (by omega) (5,5) (5,11) (3,10) [(2,9),(2,10),(4,9)]
    (by decide) ⟨(liftBudget (node99_4068 big) (by decide : 10≤14)),⟨(liftBudget (node99_4069 big) (by decide : 13≤14)),⟨(liftBudget (node99_4095 big) (by decide : 9≤14)),True.intro⟩⟩⟩
private theorem leaf99_17 {n : ℕ} (big : 31≤n) : After n 15 (5,5) (6,11) (4,10) := by
  exact checkAfter (k:=15) (by omega) (5,5) (6,11) (4,10) [(3,9),(3,10),(5,9)]
    (by decide) ⟨(liftBudget (node99_4101 big) (by decide : 11≤15)),⟨(liftBudget (node99_4102 big) (by decide : 14≤15)),⟨(liftBudget (node99_4138 big) (by decide : 12≤15)),True.intro⟩⟩⟩
private theorem leaf99_18 {n : ℕ} (big : 31≤n) : After n 14 (5,5) (3,12) (1,11) := by
  exact checkAfter (k:=14) (by omega) (5,5) (3,12) (1,11) [(0,10),(0,11),(2,10)]
    (by decide) ⟨(liftBudget (node99_4140 big) (by decide : 9≤14)),⟨(liftBudget (node99_4145 big) (by decide : 10≤14)),⟨(liftBudget (node99_4150 big) (by decide : 9≤14)),True.intro⟩⟩⟩
private theorem leaf99_19 {n : ℕ} (big : 31≤n) : After n 15 (5,5) (4,12) (2,11) := by
  exact checkAfter (k:=15) (by omega) (5,5) (4,12) (2,11) [(1,10),(1,11),(3,10)]
    (by decide) ⟨(liftBudget (node99_4151 big) (by decide : 12≤15)),⟨(liftBudget (node99_4152 big) (by decide : 11≤15)),⟨(liftBudget (node99_4153 big) (by decide : 8≤15)),True.intro⟩⟩⟩

/-- The only finite stop in the tightened southwest descent.
The checked window uses true south and west, and guards the other sides. -/
theorem cornerFive99 {n : ℕ} {u v : ℤ} (big : 31≤n)
    (region : 3≤u ∧ 6≤v ∧ 26≤u+2*v ∧ u+2*v≤28) :
    After n (u+2*v-13).toNat (5,5) (u,v) (u-2,v-1) := by
  have h : v=6 ∨ v=7 ∨ v=8 ∨ v=9 ∨ v=10 ∨ v=11 ∨ v=12 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have col : u=14 ∨ u=15 ∨ u=16 := by omega
    rcases col with rfl|rfl|rfl
    · exact leaf99_0 big
    · exact leaf99_1 big
    · exact leaf99_2 big
  · have col : u=12 ∨ u=13 ∨ u=14 := by omega
    rcases col with rfl|rfl|rfl
    · exact leaf99_3 big
    · exact leaf99_4 big
    · exact leaf99_5 big
  · have col : u=10 ∨ u=11 ∨ u=12 := by omega
    rcases col with rfl|rfl|rfl
    · exact leaf99_6 big
    · exact leaf99_7 big
    · exact leaf99_8 big
  · have col : u=8 ∨ u=9 ∨ u=10 := by omega
    rcases col with rfl|rfl|rfl
    · exact leaf99_9 big
    · exact leaf99_10 big
    · exact leaf99_11 big
  · have col : u=6 ∨ u=7 ∨ u=8 := by omega
    rcases col with rfl|rfl|rfl
    · exact leaf99_12 big
    · exact leaf99_13 big
    · exact leaf99_14 big
  · have col : u=4 ∨ u=5 ∨ u=6 := by omega
    rcases col with rfl|rfl|rfl
    · exact leaf99_15 big
    · exact leaf99_16 big
    · exact leaf99_17 big
  · have col : u=3 ∨ u=4 := by omega
    rcases col with rfl|rfl
    · exact leaf99_18 big
    · exact leaf99_19 big

#print axioms cornerFive99
end OMA.S_oeis_a225551.SolUpper99
