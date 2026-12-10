import SolRing
import U100CornerPart04
import U100CornerPart06
import U100CornerPart07
import U100CornerPart08
import U100CornerPart15
import U100Track

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolHandoff.RingCert
set_option maxHeartbeats 3000000
set_option linter.unnecessarySeqFocus false

theorem cornerNode100_4007 {n : ℕ} (big : 17<n) : Win n 1 (2,7) (4,6) (0,8) := by
  exact checkMove (k:=0) big (2,7) (4,6) (0,8) (2,7) (0,10) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4008 {n : ℕ} (big : 17<n) : Win n 2 (3,8) (4,6) (0,7) := by
  exact checkMove (k:=1) big (3,8) (4,6) (0,7) (2,7) (4,6) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_4007 big),True.intro⟩
theorem cornerNode100_4009 {n : ℕ} (big : 17<n) : Win n 3 (3,8) (4,6) (0,8) := by
  exact checkMove (k:=2) big (3,8) (4,6) (0,8) (3,8) (1,6) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_1169 big),True.intro⟩
theorem cornerNode100_4010 {n : ℕ} (big : 17<n) : Win n 1 (2,8) (1,6) (0,9) := by
  exact checkMove (k:=0) big (2,8) (1,6) (0,9) (2,8) (1,9) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4011 {n : ℕ} (big : 17<n) : Win n 2 (3,8) (1,6) (0,8) := by
  exact checkMove (k:=1) big (3,8) (1,6) (0,8) (2,8) (1,6) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4010 big),True.intro⟩
theorem cornerNode100_4012 {n : ℕ} (big : 17<n) : Win n 3 (3,8) (4,6) (1,8) := by
  exact checkMove (k:=2) big (3,8) (4,6) (1,8) (3,8) (1,6) [(0,8),(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4011 big),⟨(cornerNode100_1169 big),True.intro⟩⟩
theorem cornerNode100_4013 {n : ℕ} (big : 17<n) : Win n 4 (4,7) (4,6) (1,7) := by
  exact checkMove (k:=3) big (4,7) (4,6) (1,7) (3,8) (4,6) [(0,7),(0,8),(1,8)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4008 big) (by decide : 2≤3)),⟨(cornerNode100_4009 big),⟨(cornerNode100_4012 big),True.intro⟩⟩⟩
theorem cornerNode100_4014 {n : ℕ} (big : 17<n) : Win n 1 (2,9) (4,6) (0,8) := by
  exact checkMove (k:=0) big (2,9) (4,6) (0,8) (2,9) (0,6) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4015 {n : ℕ} (big : 17<n) : Win n 2 (3,8) (4,6) (0,9) := by
  exact checkMove (k:=1) big (3,8) (4,6) (0,9) (2,9) (4,6) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_4014 big),True.intro⟩
theorem cornerNode100_4016 {n : ℕ} (big : 17<n) : Win n 2 (3,8) (3,6) (0,7) := by
  exact checkMove (k:=1) big (3,8) (3,6) (0,7) (2,8) (3,6) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_1208 big),True.intro⟩
theorem cornerNode100_4017 {n : ℕ} (big : 17<n) : Win n 3 (3,8) (3,6) (0,8) := by
  exact checkMove (k:=2) big (3,8) (3,6) (0,8) (2,8) (3,6) [(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_1211 big),True.intro⟩
theorem cornerNode100_4018 {n : ℕ} (big : 17<n) : Win n 4 (3,8) (4,6) (1,7) := by
  exact checkMove (k:=3) big (3,8) (4,6) (1,7) (3,8) (3,6) [(0,7),(0,8)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4016 big) (by decide : 2≤3)),⟨(cornerNode100_4017 big),True.intro⟩⟩
theorem cornerNode100_4019 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (4,6) (1,8) := by
  exact checkMove (k:=4) big (4,7) (4,6) (1,8) (3,8) (4,6) [(0,7),(0,8),(0,9),(1,7)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4008 big) (by decide : 2≤4)),⟨(liftBudget (cornerNode100_4009 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_4015 big) (by decide : 2≤4)),⟨(cornerNode100_4018 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4020 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (4,6) (2,7) := by
  exact checkMove (k:=5) big (5,6) (4,6) (2,7) (4,7) (4,6) [(1,7),(1,8)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4013 big) (by decide : 4≤5)),⟨(cornerNode100_4019 big),True.intro⟩⟩
theorem cornerNode100_4021 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (4,4) (3,6) := by
  exact checkMove (k:=6) big (5,6) (4,4) (3,6) (5,6) (4,6) [(2,5),(2,7)]
    (by decide) (by decide) ⟨(cornerNode100_4006 big),⟨(cornerNode100_4020 big),True.intro⟩⟩
theorem cornerNode100_4022 {n : ℕ} (big : 17<n) : Win n 8 (6,7) (4,4) (2,5) := by
  exact checkMove (k:=7) big (6,7) (4,4) (2,5) (5,6) (4,4) [(1,5),(1,6),(3,6)]
    (by decide) (by decide) ⟨(cornerNode100_3969 big),⟨(cornerNode100_3995 big),⟨(cornerNode100_4021 big),True.intro⟩⟩⟩
theorem cornerNode100_4023 {n : ℕ} (big : 17<n) : Win n 6 (5,8) (2,4) (0,5) := by
  exact checkMove (k:=5) big (5,8) (2,4) (0,5) (4,7) (2,4) [(1,6)]
    (by decide) (by decide) ⟨(cornerNode100_3984 big),True.intro⟩
theorem cornerNode100_4024 {n : ℕ} (big : 17<n) : Win n 3 (4,9) (1,6) (0,8) := by
  exact checkMove (k:=2) big (4,9) (1,6) (0,8) (3,8) (1,6) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_1169 big),True.intro⟩
theorem cornerNode100_4025 {n : ℕ} (big : 17<n) : Win n 2 (3,10) (1,6) (0,9) := by
  exact checkMove (k:=1) big (3,10) (1,6) (0,9) (2,9) (1,6) [(0,8),(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_1167 big),⟨(cornerNode100_1168 big),True.intro⟩⟩
theorem cornerNode100_4026 {n : ℕ} (big : 17<n) : Win n 1 (2,11) (1,6) (0,10) := by
  exact checkMove (k:=0) big (2,11) (1,6) (0,10) (2,11) (1,10) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4027 {n : ℕ} (big : 17<n) : Win n 1 (2,11) (1,6) (0,12) := by
  exact checkMove (k:=0) big (2,11) (1,6) (0,12) (2,11) (1,12) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4028 {n : ℕ} (big : 17<n) : Win n 2 (3,10) (1,6) (0,11) := by
  exact checkMove (k:=1) big (3,10) (1,6) (0,11) (2,11) (1,6) [(0,10),(0,12)]
    (by decide) (by decide) ⟨(cornerNode100_4026 big),⟨(cornerNode100_4027 big),True.intro⟩⟩
theorem cornerNode100_4029 {n : ℕ} (big : 17<n) : Win n 3 (4,9) (1,6) (0,10) := by
  exact checkMove (k:=2) big (4,9) (1,6) (0,10) (3,10) (1,6) [(0,9),(0,11)]
    (by decide) (by decide) ⟨(cornerNode100_4025 big),⟨(cornerNode100_4028 big),True.intro⟩⟩
theorem cornerNode100_4030 {n : ℕ} (big : 17<n) : Win n 4 (5,8) (1,6) (0,9) := by
  exact checkMove (k:=3) big (5,8) (1,6) (0,9) (4,9) (1,6) [(0,8),(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4024 big),⟨(cornerNode100_4029 big),True.intro⟩⟩
theorem cornerNode100_4031 {n : ℕ} (big : 17<n) : Win n 5 (5,8) (1,5) (0,8) := by
  exact checkMove (k:=4) big (5,8) (1,5) (0,8) (5,8) (1,6) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4030 big),True.intro⟩
theorem cornerNode100_4032 {n : ℕ} (big : 17<n) : Win n 6 (5,8) (2,4) (0,7) := by
  exact checkMove (k:=5) big (5,8) (2,4) (0,7) (5,8) (1,5) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_4031 big),True.intro⟩
theorem cornerNode100_4033 {n : ℕ} (big : 17<n) : Win n 6 (5,8) (2,4) (1,7) := by
  exact checkMove (k:=5) big (5,8) (2,4) (1,7) (4,7) (2,4) [(0,7),(0,8),(1,6),(1,8)]
    (by decide) (by decide) ⟨(cornerNode100_2055 big),⟨(cornerNode100_3983 big),⟨(cornerNode100_3984 big),⟨(cornerNode100_3993 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4034 {n : ℕ} (big : 17<n) : Win n 7 (5,8) (4,4) (1,6) := by
  exact checkMove (k:=6) big (5,8) (4,4) (1,6) (5,8) (2,4) [(0,5),(0,7),(1,7)]
    (by decide) (by decide) ⟨(cornerNode100_4023 big),⟨(cornerNode100_4032 big),⟨(cornerNode100_4033 big),True.intro⟩⟩⟩
theorem cornerNode100_4035 {n : ℕ} (big : 17<n) : Win n 2 (3,9) (1,6) (0,9) := by
  exact checkMove (k:=1) big (3,9) (1,6) (0,9) (2,9) (1,6) [(0,8),(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_1167 big),⟨(cornerNode100_1168 big),True.intro⟩⟩
theorem cornerNode100_4036 {n : ℕ} (big : 17<n) : Win n 3 (3,9) (1,5) (0,8) := by
  exact checkMove (k:=2) big (3,9) (1,5) (0,8) (3,9) (1,6) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4035 big),True.intro⟩
theorem cornerNode100_4037 {n : ℕ} (big : 17<n) : Win n 4 (3,9) (2,6) (0,7) := by
  exact checkMove (k:=3) big (3,9) (2,6) (0,7) (3,9) (1,5) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_4036 big),True.intro⟩
theorem cornerNode100_4038 {n : ℕ} (big : 17<n) : Win n 1 (2,9) (7,11) (0,9) := by
  exact checkMove (k:=0) big (2,9) (7,11) (0,9) (2,9) (0,4) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4039 {n : ℕ} (big : 17<n) : Win n 2 (2,9) (2,6) (0,10) := by
  exact checkMove (k:=1) big (2,9) (2,6) (0,10) (2,9) (7,11) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4038 big),True.intro⟩
theorem cornerNode100_4040 {n : ℕ} (big : 17<n) : Win n 3 (3,9) (2,6) (0,9) := by
  exact checkMove (k:=2) big (3,9) (2,6) (0,9) (2,9) (2,6) [(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4039 big),True.intro⟩
theorem cornerNode100_4041 {n : ℕ} (big : 17<n) : Win n 1 (2,9) (1,7) (0,10) := by
  exact checkMove (k:=0) big (2,9) (1,7) (0,10) (2,9) (1,10) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4042 {n : ℕ} (big : 17<n) : Win n 2 (3,9) (1,7) (0,9) := by
  exact checkMove (k:=1) big (3,9) (1,7) (0,9) (2,9) (1,7) [(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4041 big),True.intro⟩
theorem cornerNode100_4043 {n : ℕ} (big : 17<n) : Win n 2 (3,9) (1,12) (0,9) := by
  simpa [Prod.swap] using (swapWin (p388 big))
theorem cornerNode100_4044 {n : ℕ} (big : 17<n) : Win n 3 (3,9) (1,7) (0,10) := by
  exact checkMove (k:=2) big (3,9) (1,7) (0,10) (3,9) (1,12) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4043 big),True.intro⟩
theorem cornerNode100_4045 {n : ℕ} (big : 17<n) : Win n 4 (3,9) (2,6) (1,9) := by
  exact checkMove (k:=3) big (3,9) (2,6) (1,9) (3,9) (1,7) [(0,9),(0,10)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4042 big) (by decide : 2≤3)),⟨(cornerNode100_4044 big),True.intro⟩⟩
theorem cornerNode100_4046 {n : ℕ} (big : 17<n) : Win n 5 (4,8) (2,6) (1,8) := by
  exact checkMove (k:=4) big (4,8) (2,6) (1,8) (3,9) (2,6) [(0,7),(0,9),(1,9)]
    (by decide) (by decide) ⟨(cornerNode100_4037 big),⟨(liftBudget (cornerNode100_4040 big) (by decide : 3≤4)),⟨(cornerNode100_4045 big),True.intro⟩⟩⟩
theorem cornerNode100_4047 {n : ℕ} (big : 17<n) : Win n 6 (5,8) (2,6) (0,7) := by
  exact checkMove (k:=5) big (5,8) (2,6) (0,7) (4,8) (2,6) [(1,8)]
    (by decide) (by decide) ⟨(cornerNode100_4046 big),True.intro⟩
theorem cornerNode100_4048 {n : ℕ} (big : 17<n) : Win n 1 (2,7) (1,12) (0,6) := by
  exact checkMove (k:=0) big (2,7) (1,12) (0,6) (2,7) (1,6) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4049 {n : ℕ} (big : 17<n) : Win n 1 (2,7) (1,12) (0,8) := by
  simpa [Prod.swap] using (p1458 big)
theorem cornerNode100_4050 {n : ℕ} (big : 17<n) : Win n 2 (3,8) (1,12) (0,7) := by
  exact checkMove (k:=1) big (3,8) (1,12) (0,7) (2,7) (1,12) [(0,6),(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_4048 big),⟨(cornerNode100_4049 big),True.intro⟩⟩
theorem cornerNode100_4051 {n : ℕ} (big : 17<n) : Win n 3 (4,7) (1,12) (0,8) := by
  exact checkMove (k:=2) big (4,7) (1,12) (0,8) (3,8) (1,12) [(0,7),(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4050 big),⟨(cornerNode100_3808 big),True.intro⟩⟩
theorem cornerNode100_4052 {n : ℕ} (big : 17<n) : Win n 3 (4,7) (1,12) (0,10) := by
  exact checkMove (k:=2) big (4,7) (1,12) (0,10) (3,8) (1,12) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_3808 big),True.intro⟩
theorem cornerNode100_4053 {n : ℕ} (big : 17<n) : Win n 4 (5,8) (1,12) (0,9) := by
  exact checkMove (k:=3) big (5,8) (1,12) (0,9) (4,7) (1,12) [(0,8),(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4051 big),⟨(cornerNode100_4052 big),True.intro⟩⟩
theorem cornerNode100_4054 {n : ℕ} (big : 17<n) : Win n 5 (5,8) (1,7) (0,10) := by
  exact checkMove (k:=4) big (5,8) (1,7) (0,10) (5,8) (1,12) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4053 big),True.intro⟩
theorem cornerNode100_4055 {n : ℕ} (big : 17<n) : Win n 6 (5,8) (2,6) (0,9) := by
  exact checkMove (k:=5) big (5,8) (2,6) (0,9) (5,8) (1,7) [(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4054 big),True.intro⟩
theorem cornerNode100_4056 {n : ℕ} (big : 17<n) : Win n 1 (2,8) (1,12) (0,7) := by
  exact checkMove (k:=0) big (2,8) (1,12) (0,7) (2,8) (1,7) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4057 {n : ℕ} (big : 17<n) : Win n 1 (2,8) (1,12) (0,9) := by
  simpa [Prod.swap] using (p1441 big)
theorem cornerNode100_4058 {n : ℕ} (big : 17<n) : Win n 2 (3,8) (1,12) (0,8) := by
  exact checkMove (k:=1) big (3,8) (1,12) (0,8) (2,8) (1,12) [(0,7),(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4056 big),⟨(cornerNode100_4057 big),True.intro⟩⟩
theorem cornerNode100_4059 {n : ℕ} (big : 17<n) : Win n 2 (3,8) (1,12) (0,10) := by
  exact checkMove (k:=1) big (3,8) (1,12) (0,10) (2,8) (1,12) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4057 big),True.intro⟩
theorem cornerNode100_4060 {n : ℕ} (big : 17<n) : Win n 3 (4,9) (1,12) (0,9) := by
  exact checkMove (k:=2) big (4,9) (1,12) (0,9) (3,8) (1,12) [(0,8),(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4058 big),⟨(cornerNode100_4059 big),True.intro⟩⟩
theorem cornerNode100_4061 {n : ℕ} (big : 17<n) : Win n 4 (4,9) (1,7) (0,10) := by
  exact checkMove (k:=3) big (4,9) (1,7) (0,10) (4,9) (1,12) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4060 big),True.intro⟩
theorem cornerNode100_4062 {n : ℕ} (big : 17<n) : Win n 5 (4,9) (2,6) (0,9) := by
  exact checkMove (k:=4) big (4,9) (2,6) (0,9) (4,9) (1,7) [(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4061 big),True.intro⟩
theorem cornerNode100_4063 {n : ℕ} (big : 17<n) : Win n 4 (4,9) (2,11) (1,9) := by
  exact checkMove (k:=3) big (4,9) (2,11) (1,9) (3,8) (2,11) [(0,8),(0,10),(1,8)]
    (by decide) (by decide) ⟨(cornerNode100_3805 big),⟨(cornerNode100_3809 big),⟨(cornerNode100_3810 big),True.intro⟩⟩⟩
theorem cornerNode100_4064 {n : ℕ} (big : 17<n) : Win n 5 (4,9) (2,6) (0,10) := by
  exact checkMove (k:=4) big (4,9) (2,6) (0,10) (4,9) (2,11) [(1,9)]
    (by decide) (by decide) ⟨(cornerNode100_4063 big),True.intro⟩
theorem cornerNode100_4065 {n : ℕ} (big : 17<n) : Win n 5 (4,9) (2,6) (1,8) := by
  exact checkMove (k:=4) big (4,9) (2,6) (1,8) (3,9) (2,6) [(0,7),(0,9),(1,9)]
    (by decide) (by decide) ⟨(cornerNode100_4037 big),⟨(liftBudget (cornerNode100_4040 big) (by decide : 3≤4)),⟨(cornerNode100_4045 big),True.intro⟩⟩⟩
theorem cornerNode100_4066 {n : ℕ} (big : 17<n) : Win n 3 (3,10) (2,6) (0,9) := by
  exact checkMove (k:=2) big (3,10) (2,6) (0,9) (2,9) (2,6) [(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4039 big),True.intro⟩
theorem cornerNode100_4067 {n : ℕ} (big : 17<n) : Win n 1 (2,10) (1,7) (0,10) := by
  exact checkMove (k:=0) big (2,10) (1,7) (0,10) (2,10) (0,6) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4068 {n : ℕ} (big : 17<n) : Win n 2 (2,10) (2,6) (0,9) := by
  exact checkMove (k:=1) big (2,10) (2,6) (0,9) (2,10) (1,7) [(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4067 big),True.intro⟩
theorem cornerNode100_4069 {n : ℕ} (big : 17<n) : Win n 1 (2,10) (8,12) (0,10) := by
  exact checkMove (k:=0) big (2,10) (8,12) (0,10) (2,10) (0,4) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4070 {n : ℕ} (big : 17<n) : Win n 2 (2,10) (2,6) (0,11) := by
  exact checkMove (k:=1) big (2,10) (2,6) (0,11) (2,10) (8,12) [(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4069 big),True.intro⟩
theorem cornerNode100_4071 {n : ℕ} (big : 17<n) : Win n 3 (3,10) (2,6) (0,10) := by
  exact checkMove (k:=2) big (3,10) (2,6) (0,10) (2,10) (2,6) [(0,9),(0,11)]
    (by decide) (by decide) ⟨(cornerNode100_4068 big),⟨(cornerNode100_4070 big),True.intro⟩⟩
theorem cornerNode100_4072 {n : ℕ} (big : 17<n) : Win n 2 (3,10) (1,12) (0,9) := by
  exact checkMove (k:=1) big (3,10) (1,12) (0,9) (2,9) (1,12) [(0,8),(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_3806 big),⟨(cornerNode100_3807 big),True.intro⟩⟩
theorem cornerNode100_4073 {n : ℕ} (big : 17<n) : Win n 1 (2,9) (1,12) (0,9) := by
  simpa [Prod.swap] using (p1677 big)
theorem cornerNode100_4074 {n : ℕ} (big : 17<n) : Win n 2 (3,10) (1,12) (0,10) := by
  exact checkMove (k:=1) big (3,10) (1,12) (0,10) (2,9) (1,12) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4073 big),True.intro⟩
theorem cornerNode100_4075 {n : ℕ} (big : 17<n) : Win n 3 (3,10) (2,12) (1,10) := by
  exact checkMove (k:=2) big (3,10) (2,12) (1,10) (3,10) (1,12) [(0,9),(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4072 big),⟨(cornerNode100_4074 big),True.intro⟩⟩
theorem cornerNode100_4076 {n : ℕ} (big : 17<n) : Win n 4 (3,10) (2,6) (0,11) := by
  exact checkMove (k:=3) big (3,10) (2,6) (0,11) (3,10) (2,12) [(1,10)]
    (by decide) (by decide) ⟨(cornerNode100_4075 big),True.intro⟩
theorem cornerNode100_4077 {n : ℕ} (big : 17<n) : Win n 2 (3,10) (1,7) (0,9) := by
  exact checkMove (k:=1) big (3,10) (1,7) (0,9) (2,9) (1,7) [(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4041 big),True.intro⟩
theorem cornerNode100_4078 {n : ℕ} (big : 17<n) : Win n 1 (2,11) (1,8) (0,10) := by
  exact checkMove (k:=0) big (2,11) (1,8) (0,10) (2,11) (0,8) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4079 {n : ℕ} (big : 17<n) : Win n 1 (2,11) (1,8) (0,12) := by
  exact checkMove (k:=0) big (2,11) (1,8) (0,12) (2,11) (1,12) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4080 {n : ℕ} (big : 17<n) : Win n 2 (3,10) (1,8) (0,11) := by
  exact checkMove (k:=1) big (3,10) (1,8) (0,11) (2,11) (1,8) [(0,10),(0,12)]
    (by decide) (by decide) ⟨(cornerNode100_4078 big),⟨(cornerNode100_4079 big),True.intro⟩⟩
theorem cornerNode100_4081 {n : ℕ} (big : 17<n) : Win n 3 (3,10) (1,7) (0,10) := by
  exact checkMove (k:=2) big (3,10) (1,7) (0,10) (3,10) (1,8) [(0,11)]
    (by decide) (by decide) ⟨(cornerNode100_4080 big),True.intro⟩
theorem cornerNode100_4082 {n : ℕ} (big : 17<n) : Win n 4 (3,10) (2,6) (1,9) := by
  exact checkMove (k:=3) big (3,10) (2,6) (1,9) (3,10) (1,7) [(0,9),(0,10)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4077 big) (by decide : 2≤3)),⟨(cornerNode100_4081 big),True.intro⟩⟩
theorem cornerNode100_4083 {n : ℕ} (big : 17<n) : Win n 3 (3,10) (8,12) (0,10) := by
  exact checkMove (k:=2) big (3,10) (8,12) (0,10) (3,10) (1,12) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4072 big),True.intro⟩
theorem cornerNode100_4084 {n : ℕ} (big : 17<n) : Win n 2 (3,10) (8,12) (0,11) := by
  exact checkMove (k:=1) big (3,10) (8,12) (0,11) (2,10) (8,12) [(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4069 big),True.intro⟩
theorem cornerNode100_4085 {n : ℕ} (big : 17<n) : Win n 3 (3,10) (8,12) (1,10) := by
  exact checkMove (k:=2) big (3,10) (8,12) (1,10) (3,10) (1,12) [(0,9),(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4072 big),⟨(cornerNode100_4074 big),True.intro⟩⟩
theorem cornerNode100_4086 {n : ℕ} (big : 17<n) : Win n 4 (3,10) (2,6) (1,11) := by
  exact checkMove (k:=3) big (3,10) (2,6) (1,11) (3,10) (8,12) [(0,10),(0,11),(1,10)]
    (by decide) (by decide) ⟨(cornerNode100_4083 big),⟨(liftBudget (cornerNode100_4084 big) (by decide : 2≤3)),⟨(cornerNode100_4085 big),True.intro⟩⟩⟩
theorem cornerNode100_4087 {n : ℕ} (big : 17<n) : Win n 5 (4,9) (2,6) (1,10) := by
  exact checkMove (k:=4) big (4,9) (2,6) (1,10) (3,10) (2,6) [(0,9),(0,10),(0,11),(1,9),(1,11)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4066 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_4071 big) (by decide : 3≤4)),⟨(cornerNode100_4076 big),⟨(cornerNode100_4082 big),⟨(cornerNode100_4086 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_4088 {n : ℕ} (big : 17<n) : Win n 6 (5,8) (2,6) (1,9) := by
  exact checkMove (k:=5) big (5,8) (2,6) (1,9) (4,9) (2,6) [(0,9),(0,10),(1,8),(1,10)]
    (by decide) (by decide) ⟨(cornerNode100_4062 big),⟨(cornerNode100_4064 big),⟨(cornerNode100_4065 big),⟨(cornerNode100_4087 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4089 {n : ℕ} (big : 17<n) : Win n 7 (5,8) (4,4) (1,8) := by
  exact checkMove (k:=6) big (5,8) (4,4) (1,8) (5,8) (2,6) [(0,7),(0,9),(1,9)]
    (by decide) (by decide) ⟨(cornerNode100_4047 big),⟨(cornerNode100_4055 big),⟨(cornerNode100_4088 big),True.intro⟩⟩⟩
theorem cornerNode100_4090 {n : ℕ} (big : 17<n) : Win n 4 (4,7) (1,8) (0,5) := by
  simpa [Prod.swap] using (p1643 big)
theorem cornerNode100_4091 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (4,8) (0,6) := by
  exact checkMove (k:=4) big (4,7) (4,8) (0,6) (4,7) (1,8) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_4090 big),True.intro⟩
theorem cornerNode100_4092 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (4,8) (0,7) := by
  exact checkMove (k:=4) big (4,7) (4,8) (0,7) (4,7) (1,5) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_1136 big),True.intro⟩
theorem cornerNode100_4095 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (4,8) (0,6) := by
  exact checkMove (k:=2) big (3,6) (4,8) (0,6) (3,6) (1,8) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_1189 big),True.intro⟩
theorem cornerNode100_4097 {n : ℕ} (big : 17<n) : Win n 2 (3,6) (4,8) (0,7) := by
  simpa [Prod.swap] using (p1192 big)
theorem cornerNode100_4102 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (4,8) (1,6) := by
  simpa [Prod.swap] using (p1617 big)
theorem cornerNode100_4103 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (4,8) (2,7) := by
  exact checkMove (k:=4) big (4,7) (4,8) (2,7) (4,7) (3,7) [(1,6),(1,8)]
    (by decide) (by decide) ⟨(cornerNode100_1179 big),⟨(cornerNode100_1185 big),True.intro⟩⟩
theorem cornerNode100_4104 {n : ℕ} (big : 17<n) : Win n 6 (5,8) (4,8) (1,7) := by
  exact checkMove (k:=5) big (5,8) (4,8) (1,7) (4,7) (4,8) [(0,6),(0,7),(1,6),(2,7)]
    (by decide) (by decide) ⟨(cornerNode100_4091 big),⟨(cornerNode100_4092 big),⟨(cornerNode100_4102 big),⟨(cornerNode100_4103 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4105 {n : ℕ} (big : 17<n) : Win n 2 (3,9) (1,6) (0,8) := by
  exact checkMove (k:=1) big (3,9) (1,6) (0,8) (2,8) (1,6) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4010 big),True.intro⟩
theorem cornerNode100_4106 {n : ℕ} (big : 17<n) : Win n 1 (2,10) (1,6) (0,9) := by
  exact checkMove (k:=0) big (2,10) (1,6) (0,9) (2,10) (0,7) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4107 {n : ℕ} (big : 17<n) : Win n 1 (2,10) (1,6) (0,11) := by
  exact checkMove (k:=0) big (2,10) (1,6) (0,11) (2,10) (1,11) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4108 {n : ℕ} (big : 17<n) : Win n 2 (3,9) (1,6) (0,10) := by
  exact checkMove (k:=1) big (3,9) (1,6) (0,10) (2,10) (1,6) [(0,9),(0,11)]
    (by decide) (by decide) ⟨(cornerNode100_4106 big),⟨(cornerNode100_4107 big),True.intro⟩⟩
theorem cornerNode100_4109 {n : ℕ} (big : 17<n) : Win n 3 (4,9) (1,6) (0,9) := by
  exact checkMove (k:=2) big (4,9) (1,6) (0,9) (3,9) (1,6) [(0,8),(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4105 big),⟨(cornerNode100_4108 big),True.intro⟩⟩
theorem cornerNode100_4110 {n : ℕ} (big : 17<n) : Win n 4 (4,9) (1,11) (0,8) := by
  exact checkMove (k:=3) big (4,9) (1,11) (0,8) (4,9) (1,6) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4109 big),True.intro⟩
theorem cornerNode100_4111 {n : ℕ} (big : 17<n) : Win n 5 (4,9) (4,8) (0,9) := by
  exact checkMove (k:=4) big (4,9) (4,8) (0,9) (4,9) (1,11) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_4110 big),True.intro⟩
theorem cornerNode100_4112 {n : ℕ} (big : 17<n) : Win n 1 (2,9) (1,13) (0,8) := by
  exact checkMove (k:=0) big (2,9) (1,13) (0,8) (2,9) (1,8) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4113 {n : ℕ} (big : 17<n) : Win n 1 (2,9) (1,13) (0,10) := by
  simpa [Prod.swap] using (p1413 big)
theorem cornerNode100_4114 {n : ℕ} (big : 17<n) : Win n 2 (3,8) (1,13) (0,9) := by
  exact checkMove (k:=1) big (3,8) (1,13) (0,9) (2,9) (1,13) [(0,8),(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4112 big),⟨(cornerNode100_4113 big),True.intro⟩⟩
theorem cornerNode100_4115 {n : ℕ} (big : 17<n) : Win n 2 (3,8) (1,13) (0,11) := by
  exact checkMove (k:=1) big (3,8) (1,13) (0,11) (2,9) (1,13) [(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4113 big),True.intro⟩
theorem cornerNode100_4116 {n : ℕ} (big : 17<n) : Win n 3 (4,9) (1,13) (0,10) := by
  exact checkMove (k:=2) big (4,9) (1,13) (0,10) (3,8) (1,13) [(0,9),(0,11)]
    (by decide) (by decide) ⟨(cornerNode100_4114 big),⟨(cornerNode100_4115 big),True.intro⟩⟩
theorem cornerNode100_4117 {n : ℕ} (big : 17<n) : Win n 4 (4,9) (1,8) (0,11) := by
  exact checkMove (k:=3) big (4,9) (1,8) (0,11) (4,9) (1,13) [(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4116 big),True.intro⟩
theorem cornerNode100_4118 {n : ℕ} (big : 17<n) : Win n 5 (4,9) (4,8) (0,10) := by
  exact checkMove (k:=4) big (4,9) (4,8) (0,10) (4,9) (1,8) [(0,11)]
    (by decide) (by decide) ⟨(cornerNode100_4117 big),True.intro⟩
theorem cornerNode100_4119 {n : ℕ} (big : 17<n) : Win n 1 (2,9) (4,8) (0,10) := by
  exact checkMove (k:=0) big (2,9) (4,8) (0,10) (2,9) (0,12) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4120 {n : ℕ} (big : 17<n) : Win n 2 (3,10) (4,8) (0,9) := by
  exact checkMove (k:=1) big (3,10) (4,8) (0,9) (2,9) (4,8) [(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4119 big),True.intro⟩
theorem cornerNode100_4121 {n : ℕ} (big : 17<n) : Win n 3 (3,10) (4,8) (0,10) := by
  exact checkMove (k:=2) big (3,10) (4,8) (0,10) (3,10) (1,8) [(0,11)]
    (by decide) (by decide) ⟨(cornerNode100_4080 big),True.intro⟩
theorem cornerNode100_4122 {n : ℕ} (big : 17<n) : Win n 1 (2,11) (4,8) (0,10) := by
  exact checkMove (k:=0) big (2,11) (4,8) (0,10) (2,11) (0,8) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4123 {n : ℕ} (big : 17<n) : Win n 2 (3,10) (4,8) (0,11) := by
  exact checkMove (k:=1) big (3,10) (4,8) (0,11) (2,11) (4,8) [(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4122 big),True.intro⟩
theorem cornerNode100_4124 {n : ℕ} (big : 17<n) : Win n 1 (2,10) (3,8) (0,10) := by
  exact checkMove (k:=0) big (2,10) (3,8) (0,10) (2,10) (0,5) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4125 {n : ℕ} (big : 17<n) : Win n 2 (3,10) (3,8) (0,9) := by
  exact checkMove (k:=1) big (3,10) (3,8) (0,9) (2,10) (3,8) [(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4124 big),True.intro⟩
theorem cornerNode100_4126 {n : ℕ} (big : 17<n) : Win n 1 (2,10) (4,8) (0,10) := by
  exact checkMove (k:=0) big (2,10) (4,8) (0,10) (2,10) (0,4) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4127 {n : ℕ} (big : 17<n) : Win n 2 (2,10) (3,8) (0,9) := by
  exact checkMove (k:=1) big (2,10) (3,8) (0,9) (2,10) (4,8) [(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4126 big),True.intro⟩
theorem cornerNode100_4128 {n : ℕ} (big : 17<n) : Win n 3 (3,10) (3,8) (0,10) := by
  exact checkMove (k:=2) big (3,10) (3,8) (0,10) (2,10) (3,8) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4127 big),True.intro⟩
theorem cornerNode100_4129 {n : ℕ} (big : 17<n) : Win n 4 (3,10) (4,8) (1,9) := by
  exact checkMove (k:=3) big (3,10) (4,8) (1,9) (3,10) (3,8) [(0,9),(0,10)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4125 big) (by decide : 2≤3)),⟨(cornerNode100_4128 big),True.intro⟩⟩
theorem cornerNode100_4130 {n : ℕ} (big : 17<n) : Win n 5 (4,9) (4,8) (1,10) := by
  exact checkMove (k:=4) big (4,9) (4,8) (1,10) (3,10) (4,8) [(0,9),(0,10),(0,11),(1,9)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4120 big) (by decide : 2≤4)),⟨(liftBudget (cornerNode100_4121 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_4123 big) (by decide : 2≤4)),⟨(cornerNode100_4129 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4132 {n : ℕ} (big : 17<n) : Win n 3 (3,8) (3,9) (0,7) := by
  simpa [Prod.swap] using (swapWin (p223 big))
theorem cornerNode100_4133 {n : ℕ} (big : 17<n) : Win n 2 (3,8) (3,9) (0,8) := by
  simpa [Prod.swap] using (swapWin (p224 big))
theorem cornerNode100_4134 {n : ℕ} (big : 17<n) : Win n 4 (4,9) (3,9) (1,8) := by
  exact checkMove (k:=3) big (4,9) (3,9) (1,8) (3,8) (3,9) [(0,7),(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_4132 big),⟨(liftBudget (cornerNode100_4133 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_4135 {n : ℕ} (big : 17<n) : Win n 1 (2,11) (3,9) (0,11) := by
  exact checkMove (k:=0) big (2,11) (3,9) (0,11) (2,11) (0,6) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4136 {n : ℕ} (big : 17<n) : Win n 2 (3,10) (3,9) (0,10) := by
  exact checkMove (k:=1) big (3,10) (3,9) (0,10) (2,11) (3,9) [(0,11)]
    (by decide) (by decide) ⟨(cornerNode100_4135 big),True.intro⟩
theorem cornerNode100_4137 {n : ℕ} (big : 17<n) : Win n 1 (2,11) (4,9) (0,11) := by
  exact checkMove (k:=0) big (2,11) (4,9) (0,11) (2,11) (0,5) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4138 {n : ℕ} (big : 17<n) : Win n 2 (2,11) (3,9) (0,10) := by
  exact checkMove (k:=1) big (2,11) (3,9) (0,10) (2,11) (4,9) [(0,11)]
    (by decide) (by decide) ⟨(cornerNode100_4137 big),True.intro⟩
theorem cornerNode100_4139 {n : ℕ} (big : 17<n) : Win n 3 (3,10) (3,9) (0,11) := by
  exact checkMove (k:=2) big (3,10) (3,9) (0,11) (2,11) (3,9) [(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4138 big),True.intro⟩
theorem cornerNode100_4140 {n : ℕ} (big : 17<n) : Win n 4 (4,9) (3,9) (1,10) := by
  exact checkMove (k:=3) big (4,9) (3,9) (1,10) (3,10) (3,9) [(0,10),(0,11)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4136 big) (by decide : 2≤3)),⟨(cornerNode100_4139 big),True.intro⟩⟩
theorem cornerNode100_4141 {n : ℕ} (big : 17<n) : Win n 5 (4,9) (4,8) (2,9) := by
  exact checkMove (k:=4) big (4,9) (4,8) (2,9) (4,9) (3,9) [(1,8),(1,10)]
    (by decide) (by decide) ⟨(cornerNode100_4134 big),⟨(cornerNode100_4140 big),True.intro⟩⟩
theorem cornerNode100_4142 {n : ℕ} (big : 17<n) : Win n 6 (5,8) (4,8) (1,9) := by
  exact checkMove (k:=5) big (5,8) (4,8) (1,9) (4,9) (4,8) [(0,9),(0,10),(1,10),(2,9)]
    (by decide) (by decide) ⟨(cornerNode100_4111 big),⟨(cornerNode100_4118 big),⟨(cornerNode100_4130 big),⟨(cornerNode100_4141 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4143 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (4,8) (1,6) := by
  exact checkMove (k:=2) big (3,6) (4,8) (1,6) (3,6) (1,8) [(0,5),(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1189 big),⟨(cornerNode100_1194 big),True.intro⟩⟩
theorem cornerNode100_4144 {n : ℕ} (big : 17<n) : Win n 4 (4,7) (4,8) (1,7) := by
  exact checkMove (k:=3) big (4,7) (4,8) (1,7) (3,6) (4,8) [(0,6),(0,7),(1,6)]
    (by decide) (by decide) ⟨(cornerNode100_4095 big),⟨(liftBudget (cornerNode100_4097 big) (by decide : 2≤3)),⟨(cornerNode100_4143 big),True.intro⟩⟩⟩
theorem cornerNode100_4145 {n : ℕ} (big : 17<n) : Win n 6 (5,8) (4,8) (2,7) := by
  exact checkMove (k:=5) big (5,8) (4,8) (2,7) (4,7) (4,8) [(1,6),(1,7)]
    (by decide) (by decide) ⟨(cornerNode100_4102 big),⟨(liftBudget (cornerNode100_4144 big) (by decide : 4≤5)),True.intro⟩⟩
theorem cornerNode100_4146 {n : ℕ} (big : 17<n) : Win n 1 (2,10) (1,8) (0,11) := by
  exact checkMove (k:=0) big (2,10) (1,8) (0,11) (2,10) (1,11) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4147 {n : ℕ} (big : 17<n) : Win n 2 (3,10) (1,8) (0,10) := by
  exact checkMove (k:=1) big (3,10) (1,8) (0,10) (2,10) (1,8) [(0,11)]
    (by decide) (by decide) ⟨(cornerNode100_4146 big),True.intro⟩
theorem cornerNode100_4148 {n : ℕ} (big : 17<n) : Win n 3 (3,10) (4,8) (1,10) := by
  exact checkMove (k:=2) big (3,10) (4,8) (1,10) (3,10) (1,8) [(0,10),(0,11)]
    (by decide) (by decide) ⟨(cornerNode100_4147 big),⟨(cornerNode100_4080 big),True.intro⟩⟩
theorem cornerNode100_4149 {n : ℕ} (big : 17<n) : Win n 4 (4,9) (4,8) (1,9) := by
  exact checkMove (k:=3) big (4,9) (4,8) (1,9) (3,10) (4,8) [(0,9),(0,10),(1,10)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4120 big) (by decide : 2≤3)),⟨(cornerNode100_4121 big),⟨(cornerNode100_4148 big),True.intro⟩⟩⟩
theorem cornerNode100_4150 {n : ℕ} (big : 17<n) : Win n 6 (5,8) (4,8) (2,9) := by
  exact checkMove (k:=5) big (5,8) (4,8) (2,9) (4,9) (4,8) [(1,9),(1,10)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4149 big) (by decide : 4≤5)),⟨(cornerNode100_4130 big),True.intro⟩⟩
theorem cornerNode100_4151 {n : ℕ} (big : 17<n) : Win n 7 (5,8) (4,4) (2,8) := by
  exact checkMove (k:=6) big (5,8) (4,4) (2,8) (5,8) (4,8) [(1,7),(1,9),(2,7),(2,9)]
    (by decide) (by decide) ⟨(cornerNode100_4104 big),⟨(cornerNode100_4142 big),⟨(cornerNode100_4145 big),⟨(cornerNode100_4150 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4152 {n : ℕ} (big : 17<n) : Win n 5 (4,8) (4,4) (2,5) := by
  exact checkMove (k:=4) big (4,8) (4,4) (2,5) (3,7) (4,4) [(1,5),(1,6)]
    (by decide) (by decide) ⟨(cornerNode100_1967 big),⟨(liftBudget (cornerNode100_1969 big) (by decide : 3≤4)),True.intro⟩⟩
theorem cornerNode100_4153 {n : ℕ} (big : 17<n) : Win n 4 (4,8) (4,6) (1,7) := by
  exact checkMove (k:=3) big (4,8) (4,6) (1,7) (3,8) (4,6) [(0,7),(0,8),(1,8)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4008 big) (by decide : 2≤3)),⟨(cornerNode100_4009 big),⟨(cornerNode100_4012 big),True.intro⟩⟩⟩
theorem cornerNode100_4154 {n : ℕ} (big : 17<n) : Win n 5 (4,8) (4,6) (1,8) := by
  exact checkMove (k:=4) big (4,8) (4,6) (1,8) (3,8) (4,6) [(0,7),(0,8),(0,9),(1,7)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4008 big) (by decide : 2≤4)),⟨(liftBudget (cornerNode100_4009 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_4015 big) (by decide : 2≤4)),⟨(cornerNode100_4018 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4155 {n : ℕ} (big : 17<n) : Win n 6 (4,8) (4,4) (2,7) := by
  exact checkMove (k:=5) big (4,8) (4,4) (2,7) (4,8) (4,6) [(1,7),(1,8)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4153 big) (by decide : 4≤5)),⟨(cornerNode100_4154 big),True.intro⟩⟩
theorem cornerNode100_4156 {n : ℕ} (big : 17<n) : Win n 7 (5,8) (4,4) (3,6) := by
  exact checkMove (k:=6) big (5,8) (4,4) (3,6) (4,8) (4,4) [(2,5),(2,7)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4152 big) (by decide : 5≤6)),⟨(cornerNode100_4155 big),True.intro⟩⟩
theorem cornerNode100_4157 {n : ℕ} (big : 17<n) : Win n 4 (4,8) (3,5) (1,6) := by
  exact checkMove (k:=3) big (4,8) (3,5) (1,6) (3,7) (3,5) [(0,6),(0,7)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1146 big) (by decide : 2≤3)),⟨(cornerNode100_1147 big),True.intro⟩⟩
theorem cornerNode100_4158 {n : ℕ} (big : 17<n) : Win n 1 (2,9) (3,11) (0,9) := by
  simpa [Prod.swap] using (p1388 big)
theorem cornerNode100_4159 {n : ℕ} (big : 17<n) : Win n 2 (2,9) (3,5) (0,10) := by
  exact checkMove (k:=1) big (2,9) (3,5) (0,10) (2,9) (3,11) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4158 big),True.intro⟩
theorem cornerNode100_4160 {n : ℕ} (big : 17<n) : Win n 3 (3,8) (3,5) (0,9) := by
  exact checkMove (k:=2) big (3,8) (3,5) (0,9) (2,9) (3,5) [(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4159 big),True.intro⟩
theorem cornerNode100_4161 {n : ℕ} (big : 17<n) : Win n 3 (3,8) (8,10) (0,8) := by
  exact checkMove (k:=2) big (3,8) (8,10) (0,8) (3,8) (1,10) [(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_3797 big),True.intro⟩
theorem cornerNode100_4162 {n : ℕ} (big : 17<n) : Win n 2 (3,8) (8,10) (0,9) := by
  exact checkMove (k:=1) big (3,8) (8,10) (0,9) (2,8) (8,10) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_3987 big),True.intro⟩
theorem cornerNode100_4163 {n : ℕ} (big : 17<n) : Win n 3 (3,8) (8,10) (1,8) := by
  exact checkMove (k:=2) big (3,8) (8,10) (1,8) (3,8) (1,10) [(0,7),(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_3797 big),⟨(cornerNode100_3799 big),True.intro⟩⟩
theorem cornerNode100_4164 {n : ℕ} (big : 17<n) : Win n 4 (3,8) (3,5) (1,9) := by
  exact checkMove (k:=3) big (3,8) (3,5) (1,9) (3,8) (8,10) [(0,8),(0,9),(1,8)]
    (by decide) (by decide) ⟨(cornerNode100_4161 big),⟨(liftBudget (cornerNode100_4162 big) (by decide : 2≤3)),⟨(cornerNode100_4163 big),True.intro⟩⟩⟩
theorem cornerNode100_4165 {n : ℕ} (big : 17<n) : Win n 5 (4,8) (3,5) (1,8) := by
  exact checkMove (k:=4) big (4,8) (3,5) (1,8) (3,8) (3,5) [(0,7),(0,9),(1,9)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1163 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_4160 big) (by decide : 3≤4)),⟨(cornerNode100_4164 big),True.intro⟩⟩⟩
theorem cornerNode100_4166 {n : ℕ} (big : 17<n) : Win n 3 (3,7) (3,8) (0,6) := by
  simpa [Prod.swap] using (p1216 big)
theorem cornerNode100_4167 {n : ℕ} (big : 17<n) : Win n 2 (3,7) (3,8) (0,7) := by
  simpa [Prod.swap] using (p1217 big)
theorem cornerNode100_4168 {n : ℕ} (big : 17<n) : Win n 4 (4,8) (3,8) (1,7) := by
  exact checkMove (k:=3) big (4,8) (3,8) (1,7) (3,7) (3,8) [(0,6),(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_4166 big),⟨(liftBudget (cornerNode100_4167 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_4169 {n : ℕ} (big : 17<n) : Win n 2 (3,9) (3,8) (0,9) := by
  exact checkMove (k:=1) big (3,9) (3,8) (0,9) (2,10) (3,8) [(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4124 big),True.intro⟩
theorem cornerNode100_4170 {n : ℕ} (big : 17<n) : Win n 3 (3,9) (3,8) (0,10) := by
  exact checkMove (k:=2) big (3,9) (3,8) (0,10) (2,10) (3,8) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4127 big),True.intro⟩
theorem cornerNode100_4171 {n : ℕ} (big : 17<n) : Win n 4 (4,8) (3,8) (1,9) := by
  exact checkMove (k:=3) big (4,8) (3,8) (1,9) (3,9) (3,8) [(0,9),(0,10)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4169 big) (by decide : 2≤3)),⟨(cornerNode100_4170 big),True.intro⟩⟩
theorem cornerNode100_4172 {n : ℕ} (big : 17<n) : Win n 5 (4,8) (3,5) (2,8) := by
  exact checkMove (k:=4) big (4,8) (3,5) (2,8) (4,8) (3,8) [(1,7),(1,9)]
    (by decide) (by decide) ⟨(cornerNode100_4168 big),⟨(cornerNode100_4171 big),True.intro⟩⟩
theorem cornerNode100_4173 {n : ℕ} (big : 17<n) : Win n 6 (5,8) (3,5) (2,7) := by
  exact checkMove (k:=5) big (5,8) (3,5) (2,7) (4,8) (3,5) [(1,6),(1,8),(2,8)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4157 big) (by decide : 4≤5)),⟨(cornerNode100_4165 big),⟨(cornerNode100_4172 big),True.intro⟩⟩⟩
theorem cornerNode100_4174 {n : ℕ} (big : 17<n) : Win n 5 (4,9) (3,5) (1,8) := by
  exact checkMove (k:=4) big (4,9) (3,5) (1,8) (3,8) (3,5) [(0,7),(0,9),(1,9)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1163 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_4160 big) (by decide : 3≤4)),⟨(cornerNode100_4164 big),True.intro⟩⟩⟩
theorem cornerNode100_4175 {n : ℕ} (big : 17<n) : Win n 3 (3,9) (3,5) (0,9) := by
  exact checkMove (k:=2) big (3,9) (3,5) (0,9) (2,9) (3,5) [(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4159 big),True.intro⟩
theorem cornerNode100_4176 {n : ℕ} (big : 17<n) : Win n 2 (2,10) (3,5) (0,9) := by
  exact checkMove (k:=1) big (2,10) (3,5) (0,9) (2,10) (1,7) [(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4067 big),True.intro⟩
theorem cornerNode100_4177 {n : ℕ} (big : 17<n) : Win n 1 (2,10) (3,12) (0,10) := by
  simpa [Prod.swap] using (p1667 big)
theorem cornerNode100_4178 {n : ℕ} (big : 17<n) : Win n 2 (2,10) (3,5) (0,11) := by
  exact checkMove (k:=1) big (2,10) (3,5) (0,11) (2,10) (3,12) [(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4177 big),True.intro⟩
theorem cornerNode100_4179 {n : ℕ} (big : 17<n) : Win n 3 (3,9) (3,5) (0,10) := by
  exact checkMove (k:=2) big (3,9) (3,5) (0,10) (2,10) (3,5) [(0,9),(0,11)]
    (by decide) (by decide) ⟨(cornerNode100_4176 big),⟨(cornerNode100_4178 big),True.intro⟩⟩
theorem cornerNode100_4180 {n : ℕ} (big : 17<n) : Win n 2 (3,9) (3,7) (0,8) := by
  exact checkMove (k:=1) big (3,9) (3,7) (0,8) (2,9) (3,7) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_1180 big),True.intro⟩
theorem cornerNode100_4181 {n : ℕ} (big : 17<n) : Win n 3 (3,9) (3,7) (0,9) := by
  exact checkMove (k:=2) big (3,9) (3,7) (0,9) (2,9) (3,7) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_1183 big),True.intro⟩
theorem cornerNode100_4182 {n : ℕ} (big : 17<n) : Win n 4 (3,9) (3,5) (1,8) := by
  exact checkMove (k:=3) big (3,9) (3,5) (1,8) (3,9) (3,7) [(0,8),(0,9)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4180 big) (by decide : 2≤3)),⟨(cornerNode100_4181 big),True.intro⟩⟩
theorem cornerNode100_4183 {n : ℕ} (big : 17<n) : Win n 2 (3,9) (1,11) (0,8) := by
  exact checkMove (k:=1) big (3,9) (1,11) (0,8) (2,8) (1,11) [(0,7),(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_2065 big),⟨(cornerNode100_2066 big),True.intro⟩⟩
theorem cornerNode100_4184 {n : ℕ} (big : 17<n) : Win n 3 (3,9) (9,11) (0,9) := by
  exact checkMove (k:=2) big (3,9) (9,11) (0,9) (3,9) (1,11) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_4183 big),True.intro⟩
theorem cornerNode100_4185 {n : ℕ} (big : 17<n) : Win n 1 (2,9) (9,11) (0,9) := by
  exact checkMove (k:=0) big (2,9) (9,11) (0,9) (2,9) (0,2) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4186 {n : ℕ} (big : 17<n) : Win n 2 (3,9) (9,11) (0,10) := by
  exact checkMove (k:=1) big (3,9) (9,11) (0,10) (2,9) (9,11) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4185 big),True.intro⟩
theorem cornerNode100_4187 {n : ℕ} (big : 17<n) : Win n 1 (2,8) (1,11) (0,8) := by
  exact checkMove (k:=0) big (2,8) (1,11) (0,8) (2,8) (0,10) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4188 {n : ℕ} (big : 17<n) : Win n 2 (3,9) (1,11) (0,9) := by
  exact checkMove (k:=1) big (3,9) (1,11) (0,9) (2,8) (1,11) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_4187 big),True.intro⟩
theorem cornerNode100_4189 {n : ℕ} (big : 17<n) : Win n 3 (3,9) (9,11) (1,9) := by
  exact checkMove (k:=2) big (3,9) (9,11) (1,9) (3,9) (1,11) [(0,8),(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4183 big),⟨(cornerNode100_4188 big),True.intro⟩⟩
theorem cornerNode100_4190 {n : ℕ} (big : 17<n) : Win n 4 (3,9) (3,5) (1,10) := by
  exact checkMove (k:=3) big (3,9) (3,5) (1,10) (3,9) (9,11) [(0,9),(0,10),(1,9)]
    (by decide) (by decide) ⟨(cornerNode100_4184 big),⟨(liftBudget (cornerNode100_4186 big) (by decide : 2≤3)),⟨(cornerNode100_4189 big),True.intro⟩⟩⟩
theorem cornerNode100_4191 {n : ℕ} (big : 17<n) : Win n 5 (4,9) (3,5) (1,9) := by
  exact checkMove (k:=4) big (4,9) (3,5) (1,9) (3,9) (3,5) [(0,9),(0,10),(1,8),(1,10)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4175 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_4179 big) (by decide : 3≤4)),⟨(cornerNode100_4182 big),⟨(cornerNode100_4190 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4192 {n : ℕ} (big : 17<n) : Win n 2 (2,8) (3,5) (0,6) := by
  exact checkMove (k:=1) big (2,8) (3,5) (0,6) (2,7) (3,5) [(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_1096 big),True.intro⟩
theorem cornerNode100_4193 {n : ℕ} (big : 17<n) : Win n 1 (2,8) (3,5) (0,7) := by
  exact checkMove (k:=0) big (2,8) (3,5) (0,7) (2,8) (0,5) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4194 {n : ℕ} (big : 17<n) : Win n 3 (3,9) (3,5) (1,6) := by
  exact checkMove (k:=2) big (3,9) (3,5) (1,6) (2,8) (3,5) [(0,6),(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_4192 big),⟨(liftBudget (cornerNode100_4193 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_4195 {n : ℕ} (big : 17<n) : Win n 5 (4,9) (3,5) (2,7) := by
  exact checkMove (k:=4) big (4,9) (3,5) (2,7) (3,9) (3,5) [(1,6),(1,8)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4194 big) (by decide : 3≤4)),⟨(cornerNode100_4182 big),True.intro⟩⟩
theorem cornerNode100_4196 {n : ℕ} (big : 17<n) : Win n 5 (4,9) (3,5) (2,9) := by
  exact checkMove (k:=4) big (4,9) (3,5) (2,9) (4,9) (3,9) [(1,8),(1,10)]
    (by decide) (by decide) ⟨(cornerNode100_4134 big),⟨(cornerNode100_4140 big),True.intro⟩⟩
theorem cornerNode100_4197 {n : ℕ} (big : 17<n) : Win n 6 (5,8) (3,5) (2,8) := by
  exact checkMove (k:=5) big (5,8) (3,5) (2,8) (4,9) (3,5) [(1,8),(1,9),(2,7),(2,9)]
    (by decide) (by decide) ⟨(cornerNode100_4174 big),⟨(cornerNode100_4191 big),⟨(cornerNode100_4195 big),⟨(cornerNode100_4196 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4198 {n : ℕ} (big : 17<n) : Win n 7 (5,8) (4,4) (3,7) := by
  exact checkMove (k:=6) big (5,8) (4,4) (3,7) (5,8) (3,5) [(2,7),(2,8)]
    (by decide) (by decide) ⟨(cornerNode100_4173 big),⟨(cornerNode100_4197 big),True.intro⟩⟩
theorem cornerNode100_4199 {n : ℕ} (big : 17<n) : Win n 7 (5,8) (4,4) (3,8) := by
  exact checkMove (k:=6) big (5,8) (4,4) (3,8) (5,8) (4,8) [(2,7),(2,9)]
    (by decide) (by decide) ⟨(cornerNode100_4145 big),⟨(cornerNode100_4150 big),True.intro⟩⟩
theorem cornerNode100_4200 {n : ℕ} (big : 17<n) : Win n 8 (6,7) (4,4) (2,7) := by
  exact checkMove (k:=7) big (6,7) (4,4) (2,7) (5,8) (4,4) [(1,6),(1,8),(2,8),(3,6),(3,7),(3,8)]
    (by decide) (by decide) ⟨(cornerNode100_4034 big),⟨(cornerNode100_4089 big),⟨(cornerNode100_4151 big),⟨(cornerNode100_4156 big),⟨(cornerNode100_4198 big),⟨(cornerNode100_4199 big),True.intro⟩⟩⟩⟩⟩⟩
theorem cornerNode100_4201 {n : ℕ} (big : 17<n) : Win n 2 (3,8) (1,4) (0,7) := by
  exact checkMove (k:=1) big (3,8) (1,4) (0,7) (2,7) (1,4) [(0,6),(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_1001 big),⟨(cornerNode100_1002 big),True.intro⟩⟩
theorem cornerNode100_4202 {n : ℕ} (big : 17<n) : Win n 3 (3,8) (2,5) (0,6) := by
  exact checkMove (k:=2) big (3,8) (2,5) (0,6) (3,8) (1,4) [(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_4201 big),True.intro⟩
theorem cornerNode100_4203 {n : ℕ} (big : 17<n) : Win n 3 (3,8) (2,5) (1,8) := by
  exact checkMove (k:=2) big (3,8) (2,5) (1,8) (3,8) (1,6) [(0,8),(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4011 big),⟨(cornerNode100_1169 big),True.intro⟩⟩
theorem cornerNode100_4204 {n : ℕ} (big : 17<n) : Win n 4 (4,7) (2,5) (1,7) := by
  exact checkMove (k:=3) big (4,7) (2,5) (1,7) (3,8) (2,5) [(0,6),(0,8),(1,8)]
    (by decide) (by decide) ⟨(cornerNode100_4202 big),⟨(cornerNode100_3796 big),⟨(cornerNode100_4203 big),True.intro⟩⟩⟩
theorem cornerNode100_4205 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (3,5) (0,6) := by
  exact checkMove (k:=4) big (4,7) (3,5) (0,6) (4,7) (2,5) [(1,7)]
    (by decide) (by decide) ⟨(cornerNode100_4204 big),True.intro⟩
theorem cornerNode100_4206 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (3,5) (0,7) := by
  exact checkMove (k:=4) big (4,7) (3,5) (0,7) (4,7) (1,5) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_1136 big),True.intro⟩
theorem cornerNode100_4207 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (3,5) (2,7) := by
  exact checkMove (k:=4) big (4,7) (3,5) (2,7) (4,7) (3,7) [(1,6),(1,8)]
    (by decide) (by decide) ⟨(cornerNode100_1179 big),⟨(cornerNode100_1185 big),True.intro⟩⟩
theorem cornerNode100_4208 {n : ℕ} (big : 17<n) : Win n 6 (5,8) (3,5) (1,6) := by
  exact checkMove (k:=5) big (5,8) (3,5) (1,6) (4,7) (3,5) [(0,6),(0,7),(2,7)]
    (by decide) (by decide) ⟨(cornerNode100_4205 big),⟨(cornerNode100_4206 big),⟨(cornerNode100_4207 big),True.intro⟩⟩⟩
theorem cornerNode100_4209 {n : ℕ} (big : 17<n) : Win n 4 (4,9) (1,5) (0,8) := by
  exact checkMove (k:=3) big (4,9) (1,5) (0,8) (4,9) (1,6) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4109 big),True.intro⟩
theorem cornerNode100_4210 {n : ℕ} (big : 17<n) : Win n 5 (4,9) (3,5) (0,7) := by
  exact checkMove (k:=4) big (4,9) (3,5) (0,7) (4,9) (1,5) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_4209 big),True.intro⟩
theorem cornerNode100_4211 {n : ℕ} (big : 17<n) : Win n 5 (4,9) (3,5) (0,9) := by
  exact checkMove (k:=4) big (4,9) (3,5) (0,9) (4,9) (1,7) [(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4061 big),True.intro⟩
theorem cornerNode100_4212 {n : ℕ} (big : 17<n) : Win n 2 (3,10) (3,7) (0,8) := by
  exact checkMove (k:=1) big (3,10) (3,7) (0,8) (2,9) (3,7) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_1180 big),True.intro⟩
theorem cornerNode100_4213 {n : ℕ} (big : 17<n) : Win n 3 (3,10) (3,7) (0,9) := by
  exact checkMove (k:=2) big (3,10) (3,7) (0,9) (2,9) (3,7) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_1183 big),True.intro⟩
theorem cornerNode100_4214 {n : ℕ} (big : 17<n) : Win n 4 (3,10) (3,5) (1,8) := by
  exact checkMove (k:=3) big (3,10) (3,5) (1,8) (3,10) (3,7) [(0,8),(0,9)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4212 big) (by decide : 2≤3)),⟨(cornerNode100_4213 big),True.intro⟩⟩
theorem cornerNode100_4215 {n : ℕ} (big : 17<n) : Win n 4 (3,10) (3,5) (1,9) := by
  exact checkMove (k:=3) big (3,10) (3,5) (1,9) (3,10) (1,7) [(0,9),(0,10)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4077 big) (by decide : 2≤3)),⟨(cornerNode100_4081 big),True.intro⟩⟩
theorem cornerNode100_4216 {n : ℕ} (big : 17<n) : Win n 2 (1,8) (3,5) (0,6) := by
  exact checkMove (k:=1) big (1,8) (3,5) (0,6) (2,7) (3,5) [(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_1096 big),True.intro⟩
theorem cornerNode100_4217 {n : ℕ} (big : 17<n) : Win n 3 (2,9) (3,5) (1,6) := by
  exact checkMove (k:=2) big (2,9) (3,5) (1,6) (1,8) (3,5) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_4216 big),True.intro⟩
theorem cornerNode100_4218 {n : ℕ} (big : 17<n) : Win n 4 (3,10) (3,5) (2,7) := by
  exact checkMove (k:=3) big (3,10) (3,5) (2,7) (2,9) (3,5) [(1,6)]
    (by decide) (by decide) ⟨(cornerNode100_4217 big),True.intro⟩
theorem cornerNode100_4219 {n : ℕ} (big : 17<n) : Win n 5 (4,9) (3,5) (2,8) := by
  exact checkMove (k:=4) big (4,9) (3,5) (2,8) (3,10) (3,5) [(1,8),(1,9),(2,7)]
    (by decide) (by decide) ⟨(cornerNode100_4214 big),⟨(cornerNode100_4215 big),⟨(cornerNode100_4218 big),True.intro⟩⟩⟩
theorem cornerNode100_4220 {n : ℕ} (big : 17<n) : Win n 6 (5,8) (3,5) (1,8) := by
  exact checkMove (k:=5) big (5,8) (3,5) (1,8) (4,9) (3,5) [(0,7),(0,9),(1,9),(2,7),(2,8),(2,9)]
    (by decide) (by decide) ⟨(cornerNode100_4210 big),⟨(cornerNode100_4211 big),⟨(cornerNode100_4191 big),⟨(cornerNode100_4195 big),⟨(cornerNode100_4219 big),⟨(cornerNode100_4196 big),True.intro⟩⟩⟩⟩⟩⟩
theorem cornerNode100_4221 {n : ℕ} (big : 17<n) : Win n 7 (5,8) (4,4) (2,7) := by
  exact checkMove (k:=6) big (5,8) (4,4) (2,7) (5,8) (3,5) [(1,6),(1,8),(2,8)]
    (by decide) (by decide) ⟨(cornerNode100_4208 big),⟨(cornerNode100_4220 big),⟨(cornerNode100_4197 big),True.intro⟩⟩⟩
theorem cornerNode100_4222 {n : ℕ} (big : 17<n) : Win n 8 (6,7) (4,4) (3,7) := by
  exact checkMove (k:=7) big (6,7) (4,4) (3,7) (5,8) (4,4) [(2,7),(2,8),(3,6),(3,8)]
    (by decide) (by decide) ⟨(cornerNode100_4221 big),⟨(cornerNode100_4151 big),⟨(cornerNode100_4156 big),⟨(cornerNode100_4199 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4223 {n : ℕ} (big : 17<n) : Win n 9 (6,7) (5,3) (3,6) := by
  exact checkMove (k:=8) big (6,7) (5,3) (3,6) (6,7) (4,4) [(2,5),(2,7),(3,7)]
    (by decide) (by decide) ⟨(cornerNode100_4022 big),⟨(cornerNode100_4200 big),⟨(cornerNode100_4222 big),True.intro⟩⟩⟩
theorem cornerNode100_4224 {n : ℕ} (big : 17<n) : Win n 6 (5,7) (4,4) (2,5) := by
  exact checkMove (k:=5) big (5,7) (4,4) (2,5) (4,6) (4,4) [(1,5),(1,6)]
    (by decide) (by decide) ⟨(cornerNode100_1008 big),⟨(cornerNode100_1017 big),True.intro⟩⟩
theorem cornerNode100_4225 {n : ℕ} (big : 17<n) : Win n 4 (4,8) (2,4) (0,5) := by
  exact checkMove (k:=3) big (4,8) (2,4) (0,5) (3,7) (2,4) [(1,6)]
    (by decide) (by decide) ⟨(cornerNode100_2061 big),True.intro⟩
theorem cornerNode100_4226 {n : ℕ} (big : 17<n) : Win n 3 (4,8) (1,6) (0,9) := by
  exact checkMove (k:=2) big (4,8) (1,6) (0,9) (3,9) (1,6) [(0,8),(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4105 big),⟨(cornerNode100_4108 big),True.intro⟩⟩
theorem cornerNode100_4227 {n : ℕ} (big : 17<n) : Win n 4 (4,8) (1,5) (0,8) := by
  exact checkMove (k:=3) big (4,8) (1,5) (0,8) (4,8) (1,6) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4226 big),True.intro⟩
theorem cornerNode100_4228 {n : ℕ} (big : 17<n) : Win n 5 (4,8) (2,4) (0,7) := by
  exact checkMove (k:=4) big (4,8) (2,4) (0,7) (4,8) (1,5) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_4227 big),True.intro⟩
theorem cornerNode100_4229 {n : ℕ} (big : 17<n) : Win n 5 (4,8) (2,4) (1,7) := by
  exact checkMove (k:=4) big (4,8) (2,4) (1,7) (3,7) (2,4) [(0,7),(0,8),(1,6),(1,8)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2058 big) (by decide : 3≤4)),⟨(cornerNode100_2060 big),⟨(liftBudget (cornerNode100_2061 big) (by decide : 3≤4)),⟨(cornerNode100_2070 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4230 {n : ℕ} (big : 17<n) : Win n 6 (4,8) (4,4) (1,6) := by
  exact checkMove (k:=5) big (4,8) (4,4) (1,6) (4,8) (2,4) [(0,5),(0,7),(1,7)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4225 big) (by decide : 4≤5)),⟨(cornerNode100_4228 big),⟨(cornerNode100_4229 big),True.intro⟩⟩⟩
theorem cornerNode100_4231 {n : ℕ} (big : 17<n) : Win n 2 (3,8) (4,4) (0,7) := by
  exact checkMove (k:=1) big (3,8) (4,4) (0,7) (2,7) (4,4) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1009 big),True.intro⟩
theorem cornerNode100_4232 {n : ℕ} (big : 17<n) : Win n 1 (2,9) (4,11) (0,9) := by
  simpa [Prod.swap] using (p1385 big)
theorem cornerNode100_4233 {n : ℕ} (big : 17<n) : Win n 2 (2,9) (4,4) (0,10) := by
  exact checkMove (k:=1) big (2,9) (4,4) (0,10) (2,9) (4,11) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4232 big),True.intro⟩
theorem cornerNode100_4234 {n : ℕ} (big : 17<n) : Win n 3 (3,8) (4,4) (0,9) := by
  exact checkMove (k:=2) big (3,8) (4,4) (0,9) (2,9) (4,4) [(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4233 big),True.intro⟩
theorem cornerNode100_4235 {n : ℕ} (big : 17<n) : Win n 3 (3,8) (4,10) (0,8) := by
  simpa [Prod.swap] using (swapWin (p220 big))
theorem cornerNode100_4237 {n : ℕ} (big : 17<n) : Win n 2 (3,8) (4,10) (0,9) := by
  simpa [Prod.swap] using (swapWin (p221 big))
theorem cornerNode100_4238 {n : ℕ} (big : 17<n) : Win n 3 (3,8) (4,10) (1,8) := by
  exact checkMove (k:=2) big (3,8) (4,10) (1,8) (3,8) (1,10) [(0,7),(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_3797 big),⟨(cornerNode100_3799 big),True.intro⟩⟩
theorem cornerNode100_4239 {n : ℕ} (big : 17<n) : Win n 4 (3,8) (4,4) (1,9) := by
  exact checkMove (k:=3) big (3,8) (4,4) (1,9) (3,8) (4,10) [(0,8),(0,9),(1,8)]
    (by decide) (by decide) ⟨(cornerNode100_4235 big),⟨(liftBudget (cornerNode100_4237 big) (by decide : 2≤3)),⟨(cornerNode100_4238 big),True.intro⟩⟩⟩
theorem cornerNode100_4240 {n : ℕ} (big : 17<n) : Win n 5 (4,8) (4,4) (1,8) := by
  exact checkMove (k:=4) big (4,8) (4,4) (1,8) (3,8) (4,4) [(0,7),(0,9),(1,9)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4231 big) (by decide : 2≤4)),⟨(liftBudget (cornerNode100_4234 big) (by decide : 3≤4)),⟨(cornerNode100_4239 big),True.intro⟩⟩⟩
theorem cornerNode100_4241 {n : ℕ} (big : 17<n) : Win n 3 (3,9) (2,11) (1,9) := by
  exact checkMove (k:=2) big (3,9) (2,11) (1,9) (3,9) (1,11) [(0,8),(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4183 big),⟨(cornerNode100_4188 big),True.intro⟩⟩
theorem cornerNode100_4242 {n : ℕ} (big : 17<n) : Win n 4 (3,9) (2,6) (0,10) := by
  exact checkMove (k:=3) big (3,9) (2,6) (0,10) (3,9) (2,11) [(1,9)]
    (by decide) (by decide) ⟨(cornerNode100_4241 big),True.intro⟩
theorem cornerNode100_4243 {n : ℕ} (big : 17<n) : Win n 3 (3,9) (2,6) (1,8) := by
  exact checkMove (k:=2) big (3,9) (2,6) (1,8) (3,9) (1,6) [(0,8),(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4105 big),⟨(cornerNode100_4035 big),True.intro⟩⟩
theorem cornerNode100_4245 {n : ℕ} (big : 17<n) : Win n 2 (2,9) (2,12) (0,8) := by
  simpa [Prod.swap] using (p1452 big)
theorem cornerNode100_4246 {n : ℕ} (big : 17<n) : Win n 3 (3,9) (2,12) (0,9) := by
  exact checkMove (k:=2) big (3,9) (2,12) (0,9) (2,9) (2,12) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_4245 big),True.intro⟩
theorem cornerNode100_4247 {n : ℕ} (big : 17<n) : Win n 1 (2,10) (1,13) (0,9) := by
  exact checkMove (k:=0) big (2,10) (1,13) (0,9) (2,10) (1,9) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4248 {n : ℕ} (big : 17<n) : Win n 1 (2,10) (1,13) (0,11) := by
  exact checkMove (k:=0) big (2,10) (1,13) (0,11) (2,10) (0,13) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4249 {n : ℕ} (big : 17<n) : Win n 2 (3,9) (1,13) (0,10) := by
  exact checkMove (k:=1) big (3,9) (1,13) (0,10) (2,10) (1,13) [(0,9),(0,11)]
    (by decide) (by decide) ⟨(cornerNode100_4247 big),⟨(cornerNode100_4248 big),True.intro⟩⟩
theorem cornerNode100_4250 {n : ℕ} (big : 17<n) : Win n 3 (3,9) (2,12) (0,11) := by
  exact checkMove (k:=2) big (3,9) (2,12) (0,11) (3,9) (1,13) [(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4249 big),True.intro⟩
theorem cornerNode100_4251 {n : ℕ} (big : 17<n) : Win n 3 (3,9) (2,12) (1,9) := by
  exact checkMove (k:=2) big (3,9) (2,12) (1,9) (3,9) (1,11) [(0,8),(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4183 big),⟨(cornerNode100_4188 big),True.intro⟩⟩
theorem cornerNode100_4252 {n : ℕ} (big : 17<n) : Win n 4 (3,9) (2,6) (1,10) := by
  exact checkMove (k:=3) big (3,9) (2,6) (1,10) (3,9) (2,12) [(0,9),(0,11),(1,9)]
    (by decide) (by decide) ⟨(cornerNode100_4246 big),⟨(cornerNode100_4250 big),⟨(cornerNode100_4251 big),True.intro⟩⟩⟩
theorem cornerNode100_4253 {n : ℕ} (big : 17<n) : Win n 5 (4,8) (2,6) (1,9) := by
  exact checkMove (k:=4) big (4,8) (2,6) (1,9) (3,9) (2,6) [(0,9),(0,10),(1,8),(1,10)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4040 big) (by decide : 3≤4)),⟨(cornerNode100_4242 big),⟨(liftBudget (cornerNode100_4243 big) (by decide : 3≤4)),⟨(cornerNode100_4252 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4254 {n : ℕ} (big : 17<n) : Win n 6 (4,8) (4,4) (2,8) := by
  exact checkMove (k:=5) big (4,8) (4,4) (2,8) (4,8) (2,6) [(1,8),(1,9)]
    (by decide) (by decide) ⟨(cornerNode100_4046 big),⟨(cornerNode100_4253 big),True.intro⟩⟩
theorem cornerNode100_4255 {n : ℕ} (big : 17<n) : Win n 4 (3,8) (4,4) (2,5) := by
  exact checkMove (k:=3) big (3,8) (4,4) (2,5) (2,7) (4,4) [(1,5)]
    (by decide) (by decide) ⟨(cornerNode100_1744 big),True.intro⟩
theorem cornerNode100_4256 {n : ℕ} (big : 17<n) : Win n 5 (4,8) (4,4) (3,6) := by
  exact checkMove (k:=4) big (4,8) (4,4) (3,6) (3,8) (4,4) [(2,5)]
    (by decide) (by decide) ⟨(cornerNode100_4255 big),True.intro⟩

#print axioms cornerNode100_4256
end OMA.S_oeis_a225551.SolUpper100
