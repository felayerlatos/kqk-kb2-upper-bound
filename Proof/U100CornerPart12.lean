import SolRing
import U100CornerPart00
import U100CornerPart01
import U100CornerPart02
import U100CornerPart03
import U100CornerPart05
import U100CornerPart06
import U100CornerPart10
import U100CornerPart11
import U100Track

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolHandoff.RingCert
set_option maxHeartbeats 3000000
set_option linter.unnecessarySeqFocus false

theorem cornerNode100_3007 {n : ℕ} (big : 17<n) : Win n 3 (9,3) (11,2) (9,1) := by
  exact checkMove (k:=2) big (9,3) (11,2) (9,1) (9,3) (11,1) [(8,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3004 big),⟨(cornerNode100_3006 big),True.intro⟩⟩
theorem cornerNode100_3008 {n : ℕ} (big : 17<n) : Win n 4 (9,3) (3,2) (10,0) := by
  exact checkMove (k:=3) big (9,3) (3,2) (10,0) (9,3) (11,2) [(9,1)]
    (by decide) (by decide) ⟨(cornerNode100_3007 big),True.intro⟩
theorem cornerNode100_3009 {n : ℕ} (big : 17<n) : Win n 3 (9,3) (11,10) (9,0) := by
  exact checkMove (k:=2) big (9,3) (11,10) (9,0) (9,3) (11,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_3004 big),True.intro⟩
theorem cornerNode100_3010 {n : ℕ} (big : 17<n) : Win n 3 (9,3) (11,10) (9,1) := by
  exact checkMove (k:=2) big (9,3) (11,10) (9,1) (9,3) (11,1) [(8,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3004 big),⟨(cornerNode100_3006 big),True.intro⟩⟩
theorem cornerNode100_3011 {n : ℕ} (big : 17<n) : Win n 2 (9,3) (11,10) (10,0) := by
  exact checkMove (k:=1) big (9,3) (11,10) (10,0) (9,2) (11,10) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3001 big),True.intro⟩
theorem cornerNode100_3012 {n : ℕ} (big : 17<n) : Win n 4 (9,3) (3,2) (10,1) := by
  exact checkMove (k:=3) big (9,3) (3,2) (10,1) (9,3) (11,10) [(9,0),(9,1),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_3009 big),⟨(cornerNode100_3010 big),⟨(liftBudget (cornerNode100_3011 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_3013 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (3,2) (9,1) := by
  exact checkMove (k:=4) big (8,4) (3,2) (9,1) (9,3) (3,2) [(8,0),(8,1),(9,0),(10,0),(10,1)]
    (by decide) (by decide) ⟨(cornerNode100_2997 big),⟨(cornerNode100_2998 big),⟨(liftBudget (cornerNode100_3003 big) (by decide : 3≤4)),⟨(cornerNode100_3008 big),⟨(cornerNode100_3012 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3014 {n : ℕ} (big : 17<n) : Win n 6 (7,5) (3,2) (8,1) := by
  exact checkMove (k:=5) big (7,5) (3,2) (8,1) (8,4) (3,2) [(7,0),(7,1),(8,0),(9,0),(9,1)]
    (by decide) (by decide) ⟨(cornerNode100_2980 big),⟨(cornerNode100_2981 big),⟨(cornerNode100_2988 big),⟨(cornerNode100_2995 big),⟨(cornerNode100_3013 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3015 {n : ℕ} (big : 17<n) : Win n 7 (7,6) (3,2) (7,1) := by
  exact checkMove (k:=6) big (7,6) (3,2) (7,1) (7,5) (3,2) [(6,0),(6,1),(7,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_2942 big),⟨(cornerNode100_2943 big),⟨(cornerNode100_2949 big),⟨(cornerNode100_2968 big),⟨(cornerNode100_3014 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3016 {n : ℕ} (big : 17<n) : Win n 8 (8,7) (3,2) (6,1) := by
  exact checkMove (k:=7) big (8,7) (3,2) (6,1) (7,6) (3,2) [(5,1),(6,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_2930 big),⟨(liftBudget (cornerNode100_2854 big) (by decide : 6≤7)),⟨(cornerNode100_2940 big),⟨(cornerNode100_3015 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3017 {n : ℕ} (big : 17<n) : Win n 9 (8,7) (2,3) (5,1) := by
  exact checkMove (k:=8) big (8,7) (2,3) (5,1) (8,7) (3,2) [(4,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2916 big) (by decide : 7≤8)),⟨(liftBudget (cornerNode100_2917 big) (by decide : 7≤8)),⟨(cornerNode100_3016 big),True.intro⟩⟩⟩
theorem cornerNode100_3018 {n : ℕ} (big : 17<n) : Win n 6 (7,6) (3,1) (5,0) := by
  exact checkMove (k:=5) big (7,6) (3,1) (5,0) (6,5) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1413 big) (by decide : 4≤5)),True.intro⟩
theorem cornerNode100_3019 {n : ℕ} (big : 17<n) : Win n 6 (7,6) (3,1) (7,0) := by
  exact checkMove (k:=5) big (7,6) (3,1) (7,0) (7,6) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2901 big),True.intro⟩
theorem cornerNode100_3020 {n : ℕ} (big : 17<n) : Win n 7 (7,6) (5,3) (6,0) := by
  exact checkMove (k:=6) big (7,6) (5,3) (6,0) (7,6) (3,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_3018 big),⟨(cornerNode100_3019 big),True.intro⟩⟩
theorem cornerNode100_3021 {n : ℕ} (big : 17<n) : Win n 6 (7,6) (5,3) (7,0) := by
  exact checkMove (k:=5) big (7,6) (5,3) (7,0) (7,6) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2901 big),True.intro⟩
theorem cornerNode100_3022 {n : ℕ} (big : 17<n) : Win n 6 (8,5) (5,3) (6,1) := by
  exact checkMove (k:=5) big (8,5) (5,3) (6,1) (7,4) (5,3) [(6,0),(7,0),(7,2)]
    (by decide) (by decide) ⟨(cornerNode100_2861 big),⟨(cornerNode100_2862 big),⟨(cornerNode100_2863 big),True.intro⟩⟩⟩
theorem cornerNode100_3023 {n : ℕ} (big : 17<n) : Win n 4 (9,4) (5,3) (7,0) := by
  exact checkMove (k:=3) big (9,4) (5,3) (7,0) (9,4) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2894 big),True.intro⟩
theorem cornerNode100_3024 {n : ℕ} (big : 17<n) : Win n 2 (8,2) (5,3) (6,0) := by
  exact checkMove (k:=1) big (8,2) (5,3) (6,0) (7,2) (5,3) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_464 big),True.intro⟩
theorem cornerNode100_3025 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (5,3) (7,0) := by
  exact checkMove (k:=0) big (8,2) (5,3) (7,0) (8,2) (5,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3026 {n : ℕ} (big : 17<n) : Win n 3 (9,3) (5,3) (6,1) := by
  exact checkMove (k:=2) big (9,3) (5,3) (6,1) (8,2) (5,3) [(6,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_3024 big),⟨(liftBudget (cornerNode100_3025 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_3027 {n : ℕ} (big : 17<n) : Win n 4 (9,3) (5,3) (8,1) := by
  exact checkMove (k:=3) big (9,3) (5,3) (8,1) (9,3) (7,3) [(8,0),(9,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2869 big) (by decide : 2≤3)),⟨(cornerNode100_2870 big),True.intro⟩⟩
theorem cornerNode100_3028 {n : ℕ} (big : 17<n) : Win n 5 (9,4) (5,3) (7,2) := by
  exact checkMove (k:=4) big (9,4) (5,3) (7,2) (9,3) (5,3) [(6,1),(8,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3026 big) (by decide : 3≤4)),⟨(cornerNode100_3027 big),True.intro⟩⟩
theorem cornerNode100_3029 {n : ℕ} (big : 17<n) : Win n 2 (8,1) (5,3) (6,0) := by
  exact checkMove (k:=1) big (8,1) (5,3) (6,0) (7,2) (5,3) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_464 big),True.intro⟩
theorem cornerNode100_3030 {n : ℕ} (big : 17<n) : Win n 3 (9,2) (5,3) (6,1) := by
  exact checkMove (k:=2) big (9,2) (5,3) (6,1) (8,1) (5,3) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_3029 big),True.intro⟩
theorem cornerNode100_3031 {n : ℕ} (big : 17<n) : Win n 4 (10,3) (5,3) (7,2) := by
  exact checkMove (k:=3) big (10,3) (5,3) (7,2) (9,2) (5,3) [(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_3030 big),True.intro⟩
theorem cornerNode100_3032 {n : ℕ} (big : 17<n) : Win n 2 (10,3) (7,3) (8,0) := by
  exact checkMove (k:=1) big (10,3) (7,3) (8,0) (9,2) (7,3) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_1440 big),True.intro⟩
theorem cornerNode100_3033 {n : ℕ} (big : 17<n) : Win n 3 (10,3) (7,3) (9,0) := by
  exact checkMove (k:=2) big (10,3) (7,3) (9,0) (9,2) (7,3) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1443 big),True.intro⟩
theorem cornerNode100_3034 {n : ℕ} (big : 17<n) : Win n 4 (10,3) (5,3) (8,1) := by
  exact checkMove (k:=3) big (10,3) (5,3) (8,1) (10,3) (7,3) [(8,0),(9,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3032 big) (by decide : 2≤3)),⟨(cornerNode100_3033 big),True.intro⟩⟩
theorem cornerNode100_3035 {n : ℕ} (big : 17<n) : Win n 2 (10,3) (7,1) (9,0) := by
  exact checkMove (k:=1) big (10,3) (7,1) (9,0) (9,2) (7,1) [(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_2973 big),True.intro⟩
theorem cornerNode100_3036 {n : ℕ} (big : 17<n) : Win n 1 (11,2) (8,1) (10,0) := by
  exact checkMove (k:=0) big (11,2) (8,1) (10,0) (11,2) (8,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3037 {n : ℕ} (big : 17<n) : Win n 1 (11,2) (8,1) (12,0) := by
  exact checkMove (k:=0) big (11,2) (8,1) (12,0) (11,2) (12,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3038 {n : ℕ} (big : 17<n) : Win n 2 (10,3) (8,1) (11,0) := by
  exact checkMove (k:=1) big (10,3) (8,1) (11,0) (11,2) (8,1) [(10,0),(12,0)]
    (by decide) (by decide) ⟨(cornerNode100_3036 big),⟨(cornerNode100_3037 big),True.intro⟩⟩
theorem cornerNode100_3039 {n : ℕ} (big : 17<n) : Win n 3 (10,3) (7,1) (10,0) := by
  exact checkMove (k:=2) big (10,3) (7,1) (10,0) (10,3) (8,1) [(11,0)]
    (by decide) (by decide) ⟨(cornerNode100_3038 big),True.intro⟩
theorem cornerNode100_3040 {n : ℕ} (big : 17<n) : Win n 4 (10,3) (5,3) (9,1) := by
  exact checkMove (k:=3) big (10,3) (5,3) (9,1) (10,3) (7,1) [(9,0),(10,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3035 big) (by decide : 2≤3)),⟨(cornerNode100_3039 big),True.intro⟩⟩
theorem cornerNode100_3041 {n : ℕ} (big : 17<n) : Win n 5 (9,4) (5,3) (8,2) := by
  exact checkMove (k:=4) big (9,4) (5,3) (8,2) (10,3) (5,3) [(7,2),(8,1),(9,1)]
    (by decide) (by decide) ⟨(cornerNode100_3031 big),⟨(cornerNode100_3034 big),⟨(cornerNode100_3040 big),True.intro⟩⟩⟩
theorem cornerNode100_3042 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (12,1) (7,0) := by
  exact checkMove (k:=0) big (8,2) (12,1) (7,0) (8,2) (7,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3043 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (12,1) (9,0) := by
  simpa [Prod.swap] using (p38 big)
theorem cornerNode100_3044 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (12,1) (8,0) := by
  exact checkMove (k:=1) big (8,3) (12,1) (8,0) (8,2) (12,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3042 big),⟨(cornerNode100_3043 big),True.intro⟩⟩
theorem cornerNode100_3045 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (12,1) (10,0) := by
  exact checkMove (k:=1) big (8,3) (12,1) (10,0) (8,2) (12,1) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3043 big),True.intro⟩
theorem cornerNode100_3046 {n : ℕ} (big : 17<n) : Win n 3 (9,4) (12,1) (9,0) := by
  exact checkMove (k:=2) big (9,4) (12,1) (9,0) (8,3) (12,1) [(8,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_3044 big),⟨(cornerNode100_3045 big),True.intro⟩⟩
theorem cornerNode100_3047 {n : ℕ} (big : 17<n) : Win n 4 (9,4) (7,1) (10,0) := by
  exact checkMove (k:=3) big (9,4) (7,1) (10,0) (9,4) (12,1) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3046 big),True.intro⟩
theorem cornerNode100_3048 {n : ℕ} (big : 17<n) : Win n 5 (9,4) (5,3) (9,0) := by
  exact checkMove (k:=4) big (9,4) (5,3) (9,0) (9,4) (7,1) [(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_3047 big),True.intro⟩
theorem cornerNode100_3049 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (11,3) (9,0) := by
  simpa [Prod.swap] using (p270 big)
theorem cornerNode100_3050 {n : ℕ} (big : 17<n) : Win n 2 (9,2) (5,3) (10,0) := by
  exact checkMove (k:=1) big (9,2) (5,3) (10,0) (9,2) (11,3) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3049 big),True.intro⟩
theorem cornerNode100_3051 {n : ℕ} (big : 17<n) : Win n 3 (9,3) (5,3) (9,0) := by
  exact checkMove (k:=2) big (9,3) (5,3) (9,0) (9,2) (5,3) [(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_3050 big),True.intro⟩
theorem cornerNode100_3052 {n : ℕ} (big : 17<n) : Win n 1 (10,2) (7,1) (10,0) := by
  exact checkMove (k:=0) big (10,2) (7,1) (10,0) (10,2) (6,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3053 {n : ℕ} (big : 17<n) : Win n 2 (10,2) (5,3) (9,0) := by
  exact checkMove (k:=1) big (10,2) (5,3) (9,0) (10,2) (7,1) [(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_3052 big),True.intro⟩
theorem cornerNode100_3054 {n : ℕ} (big : 17<n) : Win n 1 (10,2) (12,3) (10,0) := by
  simpa [Prod.swap] using (p30 big)
theorem cornerNode100_3055 {n : ℕ} (big : 17<n) : Win n 2 (10,2) (5,3) (11,0) := by
  exact checkMove (k:=1) big (10,2) (5,3) (11,0) (10,2) (12,3) [(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_3054 big),True.intro⟩
theorem cornerNode100_3056 {n : ℕ} (big : 17<n) : Win n 3 (9,3) (5,3) (10,0) := by
  exact checkMove (k:=2) big (9,3) (5,3) (10,0) (10,2) (5,3) [(9,0),(11,0)]
    (by decide) (by decide) ⟨(cornerNode100_3053 big),⟨(cornerNode100_3055 big),True.intro⟩⟩
theorem cornerNode100_3057 {n : ℕ} (big : 17<n) : Win n 3 (9,3) (11,9) (9,0) := by
  exact checkMove (k:=2) big (9,3) (11,9) (9,0) (9,3) (11,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_3004 big),True.intro⟩
theorem cornerNode100_3058 {n : ℕ} (big : 17<n) : Win n 3 (9,3) (11,9) (9,1) := by
  exact checkMove (k:=2) big (9,3) (11,9) (9,1) (9,3) (11,1) [(8,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3004 big),⟨(cornerNode100_3006 big),True.intro⟩⟩
theorem cornerNode100_3059 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (11,9) (9,0) := by
  exact checkMove (k:=0) big (9,2) (11,9) (9,0) (9,2) (2,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3060 {n : ℕ} (big : 17<n) : Win n 2 (9,3) (11,9) (10,0) := by
  exact checkMove (k:=1) big (9,3) (11,9) (10,0) (9,2) (11,9) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3059 big),True.intro⟩
theorem cornerNode100_3061 {n : ℕ} (big : 17<n) : Win n 4 (9,3) (5,3) (10,1) := by
  exact checkMove (k:=3) big (9,3) (5,3) (10,1) (9,3) (11,9) [(9,0),(9,1),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_3057 big),⟨(cornerNode100_3058 big),⟨(liftBudget (cornerNode100_3060 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_3062 {n : ℕ} (big : 17<n) : Win n 5 (9,4) (5,3) (9,1) := by
  exact checkMove (k:=4) big (9,4) (5,3) (9,1) (9,3) (5,3) [(8,1),(9,0),(10,0),(10,1)]
    (by decide) (by decide) ⟨(cornerNode100_3027 big),⟨(liftBudget (cornerNode100_3051 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_3056 big) (by decide : 3≤4)),⟨(cornerNode100_3061 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3063 {n : ℕ} (big : 17<n) : Win n 1 (7,2) (9,4) (7,0) := by
  simpa [Prod.swap] using (p198 big)
theorem cornerNode100_3065 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (9,3) (7,0) := by
  simpa [Prod.swap] using (p223 big)
theorem cornerNode100_3066 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (9,3) (8,0) := by
  simpa [Prod.swap] using (p224 big)
theorem cornerNode100_3067 {n : ℕ} (big : 17<n) : Win n 4 (9,4) (9,3) (8,1) := by
  exact checkMove (k:=3) big (9,4) (9,3) (8,1) (8,3) (9,3) [(7,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_3065 big),⟨(liftBudget (cornerNode100_3066 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_3068 {n : ℕ} (big : 17<n) : Win n 1 (11,2) (9,3) (11,0) := by
  exact checkMove (k:=0) big (11,2) (9,3) (11,0) (11,2) (6,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3069 {n : ℕ} (big : 17<n) : Win n 2 (10,3) (9,3) (10,0) := by
  exact checkMove (k:=1) big (10,3) (9,3) (10,0) (11,2) (9,3) [(11,0)]
    (by decide) (by decide) ⟨(cornerNode100_3068 big),True.intro⟩
theorem cornerNode100_3070 {n : ℕ} (big : 17<n) : Win n 1 (11,2) (9,4) (11,0) := by
  exact checkMove (k:=0) big (11,2) (9,4) (11,0) (11,2) (5,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3071 {n : ℕ} (big : 17<n) : Win n 2 (11,2) (9,3) (10,0) := by
  exact checkMove (k:=1) big (11,2) (9,3) (10,0) (11,2) (9,4) [(11,0)]
    (by decide) (by decide) ⟨(cornerNode100_3070 big),True.intro⟩
theorem cornerNode100_3072 {n : ℕ} (big : 17<n) : Win n 3 (10,3) (9,3) (11,0) := by
  exact checkMove (k:=2) big (10,3) (9,3) (11,0) (11,2) (9,3) [(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_3071 big),True.intro⟩
theorem cornerNode100_3073 {n : ℕ} (big : 17<n) : Win n 4 (9,4) (9,3) (10,1) := by
  exact checkMove (k:=3) big (9,4) (9,3) (10,1) (10,3) (9,3) [(10,0),(11,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3069 big) (by decide : 2≤3)),⟨(cornerNode100_3072 big),True.intro⟩⟩
theorem cornerNode100_3074 {n : ℕ} (big : 17<n) : Win n 5 (9,4) (5,3) (9,2) := by
  exact checkMove (k:=4) big (9,4) (5,3) (9,2) (9,4) (9,3) [(8,1),(10,1)]
    (by decide) (by decide) ⟨(cornerNode100_3067 big),⟨(cornerNode100_3073 big),True.intro⟩⟩
theorem cornerNode100_3075 {n : ℕ} (big : 17<n) : Win n 6 (8,5) (5,3) (8,1) := by
  exact checkMove (k:=5) big (8,5) (5,3) (8,1) (9,4) (5,3) [(7,0),(7,2),(8,2),(9,0),(9,1),(9,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3023 big) (by decide : 4≤5)),⟨(cornerNode100_3028 big),⟨(cornerNode100_3041 big),⟨(cornerNode100_3048 big),⟨(cornerNode100_3062 big),⟨(cornerNode100_3074 big),True.intro⟩⟩⟩⟩⟩⟩
theorem cornerNode100_3076 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (5,3) (9,0) := by
  exact checkMove (k:=2) big (8,3) (5,3) (9,0) (9,2) (5,3) [(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_3050 big),True.intro⟩
theorem cornerNode100_3077 {n : ℕ} (big : 17<n) : Win n 4 (8,3) (5,3) (9,1) := by
  exact checkMove (k:=3) big (8,3) (5,3) (9,1) (8,3) (10,8) [(8,0),(8,1),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2590 big),⟨(cornerNode100_2591 big),⟨(liftBudget (cornerNode100_2592 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_3078 {n : ℕ} (big : 17<n) : Win n 5 (9,4) (5,3) (8,1) := by
  exact checkMove (k:=4) big (9,4) (5,3) (8,1) (8,3) (5,3) [(7,0),(9,0),(9,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1466 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_3076 big) (by decide : 3≤4)),⟨(cornerNode100_3077 big),True.intro⟩⟩⟩
theorem cornerNode100_3079 {n : ℕ} (big : 17<n) : Win n 6 (8,5) (5,3) (8,2) := by
  exact checkMove (k:=5) big (8,5) (5,3) (8,2) (9,4) (5,3) [(7,2),(8,1),(9,1),(9,2)]
    (by decide) (by decide) ⟨(cornerNode100_3028 big),⟨(cornerNode100_3078 big),⟨(cornerNode100_3062 big),⟨(cornerNode100_3074 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3080 {n : ℕ} (big : 17<n) : Win n 7 (7,6) (5,3) (7,2) := by
  exact checkMove (k:=6) big (7,6) (5,3) (7,2) (8,5) (5,3) [(6,1),(8,1),(8,2)]
    (by decide) (by decide) ⟨(cornerNode100_3022 big),⟨(cornerNode100_3075 big),⟨(cornerNode100_3079 big),True.intro⟩⟩⟩
theorem cornerNode100_3081 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (2,3) (6,1) := by
  exact checkMove (k:=7) big (7,6) (2,3) (6,1) (7,6) (5,3) [(6,0),(7,0),(7,2)]
    (by decide) (by decide) ⟨(cornerNode100_3020 big),⟨(liftBudget (cornerNode100_3021 big) (by decide : 6≤7)),⟨(cornerNode100_3080 big),True.intro⟩⟩⟩
theorem cornerNode100_3082 {n : ℕ} (big : 17<n) : Win n 5 (6,5) (8,1) (5,0) := by
  exact checkMove (k:=4) big (6,5) (8,1) (5,0) (6,5) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1413 big),True.intro⟩
theorem cornerNode100_3083 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (8,3) (6,0) := by
  exact checkMove (k:=5) big (6,5) (8,3) (6,0) (6,5) (8,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3082 big),True.intro⟩
theorem cornerNode100_3084 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (8,3) (5,1) := by
  exact checkMove (k:=4) big (5,4) (8,3) (5,1) (5,3) (8,3) [(4,0),(4,1),(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2805 big) (by decide : 3≤4)),⟨(cornerNode100_2810 big),⟨(cornerNode100_2811 big),True.intro⟩⟩⟩
theorem cornerNode100_3085 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (8,3) (5,2) := by
  exact checkMove (k:=4) big (5,4) (8,3) (5,2) (5,4) (5,3) [(4,1),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_463 big),⟨(cornerNode100_469 big),True.intro⟩⟩
theorem cornerNode100_3086 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (8,3) (7,0) := by
  simpa [Prod.swap] using (p25 big)
theorem cornerNode100_3087 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (8,3) (7,1) := by
  exact checkMove (k:=4) big (5,4) (8,3) (7,1) (5,3) (8,3) [(6,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2811 big),⟨(liftBudget (cornerNode100_3086 big) (by decide : 2≤4)),True.intro⟩⟩
theorem cornerNode100_3088 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (8,3) (6,2) := by
  exact checkMove (k:=5) big (6,5) (8,3) (6,2) (5,4) (8,3) [(5,1),(5,2),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_3084 big),⟨(cornerNode100_3085 big),⟨(cornerNode100_3087 big),True.intro⟩⟩⟩
theorem cornerNode100_3089 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (8,1) (4,0) := by
  exact checkMove (k:=1) big (4,3) (8,1) (4,0) (4,2) (8,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1259 big),⟨(cornerNode100_1260 big),True.intro⟩⟩
theorem cornerNode100_3090 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (8,1) (6,0) := by
  exact checkMove (k:=1) big (4,3) (8,1) (6,0) (4,2) (8,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1260 big),True.intro⟩
theorem cornerNode100_3091 {n : ℕ} (big : 17<n) : Win n 3 (5,4) (8,1) (5,0) := by
  exact checkMove (k:=2) big (5,4) (8,1) (5,0) (4,3) (8,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_3089 big),⟨(cornerNode100_3090 big),True.intro⟩⟩
theorem cornerNode100_3092 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (8,3) (6,0) := by
  exact checkMove (k:=3) big (5,4) (8,3) (6,0) (5,4) (8,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3091 big),True.intro⟩
theorem cornerNode100_3093 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (8,3) (7,0) := by
  exact checkMove (k:=5) big (6,5) (8,3) (7,0) (5,4) (8,3) [(6,0),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3092 big) (by decide : 4≤5)),⟨(cornerNode100_3087 big),True.intro⟩⟩
theorem cornerNode100_3094 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (2,3) (7,1) := by
  exact checkMove (k:=6) big (6,5) (2,3) (7,1) (6,5) (8,3) [(6,0),(6,2),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_3083 big),⟨(cornerNode100_3088 big),⟨(cornerNode100_3093 big),True.intro⟩⟩⟩
theorem cornerNode100_3095 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (9,3) (5,0) := by
  simpa [Prod.swap] using (swapWin (p1606 big))
theorem cornerNode100_3106 {n : ℕ} (big : 17<n) : Win n 4 (5,3) (9,3) (6,1) := by
  simpa [Prod.swap] using (p67 big)
theorem cornerNode100_3107 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (9,3) (5,1) := by
  simpa [Prod.swap] using (swapWin (p1589 big))
theorem cornerNode100_3108 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (9,3) (5,2) := by
  simpa [Prod.swap] using (swapWin (p1574 big))
theorem cornerNode100_3114 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (9,3) (6,2) := by
  simpa [Prod.swap] using (swapWin (p1602 big))
theorem cornerNode100_3115 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (9,3) (7,0) := by
  simpa [Prod.swap] using (swapWin (p1607 big))
theorem cornerNode100_3118 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (9,3) (8,1) := by
  simpa [Prod.swap] using (p61 big)
theorem cornerNode100_3119 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (9,3) (7,2) := by
  simpa [Prod.swap] using (swapWin (p1579 big))
theorem cornerNode100_3120 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (9,3) (6,1) := by
  simpa [Prod.swap] using (swapWin (p1608 big))
theorem cornerNode100_3127 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (9,1) (6,0) := by
  simpa [Prod.swap] using (swapWin (p1396 big))
theorem cornerNode100_3129 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (9,3) (6,1) := by
  simpa [Prod.swap] using (swapWin (p1600 big))
theorem cornerNode100_3130 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (9,3) (6,2) := by
  simpa [Prod.swap] using (swapWin (p1601 big))
theorem cornerNode100_3133 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (9,3) (8,1) := by
  simpa [Prod.swap] using (swapWin (p1615 big))
theorem cornerNode100_3134 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (2,3) (7,2) := by
  exact checkMove (k:=6) big (6,5) (2,3) (7,2) (6,5) (9,3) [(6,1),(6,2),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_3120 big),⟨(cornerNode100_3130 big),⟨(cornerNode100_3133 big),True.intro⟩⟩⟩
theorem cornerNode100_3135 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (2,3) (6,2) := by
  exact checkMove (k:=7) big (7,6) (2,3) (6,2) (6,5) (2,3) [(5,1),(5,2),(6,1),(7,1),(7,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_764 big) (by decide : 6≤7)),⟨(liftBudget (cornerNode100_771 big) (by decide : 6≤7)),⟨(cornerNode100_2857 big),⟨(cornerNode100_3094 big),⟨(cornerNode100_3134 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3136 {n : ℕ} (big : 17<n) : Win n 9 (8,7) (2,3) (5,2) := by
  exact checkMove (k:=8) big (8,7) (2,3) (5,2) (7,6) (2,3) [(4,2),(5,1),(6,1),(6,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2914 big) (by decide : 7≤8)),⟨(cornerNode100_2856 big),⟨(cornerNode100_3081 big),⟨(cornerNode100_3135 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3137 {n : ℕ} (big : 17<n) : Win n 10 (8,7) (2,5) (4,2) := by
  exact checkMove (k:=9) big (8,7) (2,5) (4,2) (8,7) (2,3) [(3,1),(5,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_2915 big),⟨(cornerNode100_3017 big),⟨(cornerNode100_3136 big),True.intro⟩⟩⟩
theorem cornerNode100_3138 {n : ℕ} (big : 17<n) : Win n 8 (6,5) (2,5) (3,2) := by
  exact checkMove (k:=7) big (6,5) (2,5) (3,2) (6,5) (2,4) [(3,1),(4,1),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_2881 big),⟨(cornerNode100_2570 big),⟨(cornerNode100_2571 big),True.intro⟩⟩⟩
theorem cornerNode100_3139 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (2,5) (4,2) := by
  exact checkMove (k:=6) big (6,5) (2,5) (4,2) (6,5) (2,3) [(3,1),(5,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_724 big),⟨(cornerNode100_764 big),⟨(cornerNode100_771 big),True.intro⟩⟩⟩
theorem cornerNode100_3140 {n : ℕ} (big : 17<n) : Win n 5 (5,3) (2,5) (3,2) := by
  exact checkMove (k:=4) big (5,3) (2,5) (3,2) (5,3) (2,4) [(3,1),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_1517 big),⟨(cornerNode100_1518 big),True.intro⟩⟩
theorem cornerNode100_3141 {n : ℕ} (big : 17<n) : Win n 6 (6,4) (2,5) (3,3) := by
  exact checkMove (k:=5) big (6,4) (2,5) (3,3) (5,3) (2,5) [(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_3140 big),True.intro⟩
theorem cornerNode100_3142 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (2,5) (4,4) := by
  exact checkMove (k:=6) big (6,5) (2,5) (4,4) (6,4) (2,5) [(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_3141 big),True.intro⟩
theorem cornerNode100_3143 {n : ℕ} (big : 17<n) : Win n 9 (7,6) (2,5) (3,3) := by
  exact checkMove (k:=8) big (7,6) (2,5) (3,3) (6,5) (2,5) [(3,2),(4,2),(4,4)]
    (by decide) (by decide) ⟨(cornerNode100_3138 big),⟨(liftBudget (cornerNode100_3139 big) (by decide : 7≤8)),⟨(liftBudget (cornerNode100_3142 big) (by decide : 7≤8)),True.intro⟩⟩⟩
theorem cornerNode100_3144 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (3,3) (4,1) := by
  exact checkMove (k:=3) big (5,4) (3,3) (4,1) (4,3) (3,3) [(4,0),(5,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_183 big) (by decide : 2≤3)),⟨(cornerNode100_186 big),True.intro⟩⟩
theorem cornerNode100_3145 {n : ℕ} (big : 17<n) : Win n 5 (6,5) (3,3) (4,0) := by
  exact checkMove (k:=4) big (6,5) (3,3) (4,0) (5,4) (3,3) [(4,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3144 big),⟨(cornerNode100_1451 big),True.intro⟩⟩
theorem cornerNode100_3146 {n : ℕ} (big : 17<n) : Win n 5 (6,5) (3,3) (5,0) := by
  exact checkMove (k:=4) big (6,5) (3,3) (5,0) (6,5) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1413 big),True.intro⟩
theorem cornerNode100_3147 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (3,4) (4,1) := by
  exact checkMove (k:=6) big (6,5) (3,4) (4,1) (6,5) (3,3) [(4,0),(5,0),(5,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3145 big) (by decide : 5≤6)),⟨(liftBudget (cornerNode100_3146 big) (by decide : 5≤6)),⟨(cornerNode100_2575 big),True.intro⟩⟩⟩
theorem cornerNode100_3148 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (3,4) (5,1) := by
  exact checkMove (k:=6) big (6,5) (3,4) (5,1) (6,5) (3,2) [(4,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2918 big) (by decide : 5≤6)),⟨(liftBudget (cornerNode100_2736 big) (by decide : 5≤6)),⟨(cornerNode100_2929 big),True.intro⟩⟩⟩
theorem cornerNode100_3149 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (3,4) (5,3) := by
  exact checkMove (k:=6) big (6,5) (3,4) (5,3) (6,5) (3,3) [(5,2),(6,2)]
    (by decide) (by decide) ⟨(cornerNode100_2575 big),⟨(cornerNode100_1497 big),True.intro⟩⟩
theorem cornerNode100_3150 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (3,4) (4,2) := by
  exact checkMove (k:=7) big (7,6) (3,4) (4,2) (6,5) (3,4) [(4,1),(5,1),(5,3)]
    (by decide) (by decide) ⟨(cornerNode100_3147 big),⟨(cornerNode100_3148 big),⟨(cornerNode100_3149 big),True.intro⟩⟩⟩
theorem cornerNode100_3151 {n : ℕ} (big : 17<n) : Win n 5 (7,5) (3,2) (4,0) := by
  exact checkMove (k:=4) big (7,5) (3,2) (4,0) (6,4) (3,2) [(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_784 big),True.intro⟩
theorem cornerNode100_3152 {n : ℕ} (big : 17<n) : Win n 7 (7,5) (3,4) (5,1) := by
  exact checkMove (k:=6) big (7,5) (3,4) (5,1) (7,5) (3,2) [(4,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3151 big) (by decide : 5≤6)),⟨(cornerNode100_2942 big),⟨(cornerNode100_2943 big),True.intro⟩⟩⟩
theorem cornerNode100_3153 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (3,4) (4,1) := by
  exact checkMove (k:=3) big (6,3) (3,4) (4,1) (6,3) (3,3) [(4,0),(5,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_423 big) (by decide : 2≤3)),⟨(cornerNode100_424 big),True.intro⟩⟩
theorem cornerNode100_3154 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (3,4) (5,1) := by
  exact checkMove (k:=3) big (6,3) (3,4) (5,1) (6,3) (3,1) [(5,0),(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_427 big) (by decide : 2≤3)),⟨(cornerNode100_431 big),True.intro⟩⟩
theorem cornerNode100_3155 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (3,4) (4,2) := by
  exact checkMove (k:=4) big (7,4) (3,4) (4,2) (6,3) (3,4) [(4,1),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_3153 big),⟨(cornerNode100_3154 big),True.intro⟩⟩
theorem cornerNode100_3156 {n : ℕ} (big : 17<n) : Win n 4 (7,4) (5,4) (6,1) := by
  exact checkMove (k:=3) big (7,4) (5,4) (6,1) (7,3) (5,4) [(6,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2670 big) (by decide : 2≤3)),⟨(cornerNode100_2672 big),⟨(cornerNode100_2677 big),True.intro⟩⟩⟩
theorem cornerNode100_3157 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (5,4) (7,1) := by
  exact checkMove (k:=4) big (7,4) (5,4) (7,1) (7,3) (5,4) [(6,0),(6,1),(7,0),(8,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2670 big) (by decide : 2≤4)),⟨(cornerNode100_2671 big),⟨(liftBudget (cornerNode100_2672 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_2674 big) (by decide : 2≤4)),True.intro⟩⟩⟩⟩
theorem cornerNode100_3158 {n : ℕ} (big : 17<n) : Win n 6 (7,4) (3,4) (6,2) := by
  exact checkMove (k:=5) big (7,4) (3,4) (6,2) (7,4) (5,4) [(6,1),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3156 big) (by decide : 4≤5)),⟨(cornerNode100_3157 big),True.intro⟩⟩
theorem cornerNode100_3159 {n : ℕ} (big : 17<n) : Win n 7 (7,5) (3,4) (5,3) := by
  exact checkMove (k:=6) big (7,5) (3,4) (5,3) (7,4) (3,4) [(4,2),(6,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3155 big) (by decide : 5≤6)),⟨(cornerNode100_3158 big),True.intro⟩⟩
theorem cornerNode100_3160 {n : ℕ} (big : 17<n) : Win n 6 (7,5) (4,3) (6,2) := by
  exact checkMove (k:=5) big (7,5) (4,3) (6,2) (7,4) (4,3) [(5,1),(7,1),(7,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1426 big) (by decide : 4≤5)),⟨(cornerNode100_1435 big),⟨(cornerNode100_1446 big),True.intro⟩⟩⟩
theorem cornerNode100_3161 {n : ℕ} (big : 17<n) : Win n 2 (7,2) (4,3) (5,0) := by
  exact checkMove (k:=1) big (7,2) (4,3) (5,0) (6,2) (4,3) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_501 big),True.intro⟩
theorem cornerNode100_3162 {n : ℕ} (big : 17<n) : Win n 1 (7,2) (4,3) (6,0) := by
  exact checkMove (k:=0) big (7,2) (4,3) (6,0) (7,2) (4,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3163 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (4,3) (5,1) := by
  exact checkMove (k:=2) big (8,3) (4,3) (5,1) (7,2) (4,3) [(5,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_3161 big),⟨(liftBudget (cornerNode100_3162 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_3164 {n : ℕ} (big : 17<n) : Win n 4 (8,3) (4,3) (7,1) := by
  exact checkMove (k:=3) big (8,3) (4,3) (7,1) (8,3) (6,3) [(7,0),(8,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2622 big) (by decide : 2≤3)),⟨(cornerNode100_2623 big),True.intro⟩⟩
theorem cornerNode100_3165 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (4,3) (6,2) := by
  exact checkMove (k:=4) big (8,4) (4,3) (6,2) (8,3) (4,3) [(5,1),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3163 big) (by decide : 3≤4)),⟨(cornerNode100_3164 big),True.intro⟩⟩
theorem cornerNode100_3166 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (4,3) (7,1) := by
  exact checkMove (k:=4) big (8,4) (4,3) (7,1) (7,3) (4,3) [(6,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_731 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_1429 big) (by decide : 3≤4)),⟨(cornerNode100_1434 big),True.intro⟩⟩⟩
theorem cornerNode100_3167 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (4,3) (8,0) := by
  exact checkMove (k:=2) big (8,3) (4,3) (8,0) (8,2) (4,3) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_1428 big),True.intro⟩
theorem cornerNode100_3168 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (6,1) (9,0) := by
  exact checkMove (k:=0) big (9,2) (6,1) (9,0) (9,2) (5,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3169 {n : ℕ} (big : 17<n) : Win n 2 (9,2) (4,3) (8,0) := by
  exact checkMove (k:=1) big (9,2) (4,3) (8,0) (9,2) (6,1) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3168 big),True.intro⟩
theorem cornerNode100_3170 {n : ℕ} (big : 17<n) : Win n 2 (9,2) (4,3) (10,0) := by
  exact checkMove (k:=1) big (9,2) (4,3) (10,0) (9,2) (11,3) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3049 big),True.intro⟩
theorem cornerNode100_3171 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (4,3) (9,0) := by
  exact checkMove (k:=2) big (8,3) (4,3) (9,0) (9,2) (4,3) [(8,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_3169 big),⟨(cornerNode100_3170 big),True.intro⟩⟩
theorem cornerNode100_3172 {n : ℕ} (big : 17<n) : Win n 4 (8,3) (4,3) (9,1) := by
  exact checkMove (k:=3) big (8,3) (4,3) (9,1) (8,3) (10,9) [(8,0),(8,1),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2750 big),⟨(cornerNode100_2751 big),⟨(liftBudget (cornerNode100_2752 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_3173 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (4,3) (8,1) := by
  exact checkMove (k:=4) big (8,4) (4,3) (8,1) (8,3) (4,3) [(7,1),(8,0),(9,0),(9,1)]
    (by decide) (by decide) ⟨(cornerNode100_3164 big),⟨(liftBudget (cornerNode100_3167 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_3171 big) (by decide : 3≤4)),⟨(cornerNode100_3172 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3176 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (8,3) (6,0) := by
  simpa [Prod.swap] using (p209 big)
theorem cornerNode100_3177 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (8,3) (7,0) := by
  simpa [Prod.swap] using (p210 big)
theorem cornerNode100_3178 {n : ℕ} (big : 17<n) : Win n 4 (8,4) (8,3) (7,1) := by
  exact checkMove (k:=3) big (8,4) (8,3) (7,1) (7,3) (8,3) [(6,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_3176 big),⟨(liftBudget (cornerNode100_3177 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_3179 {n : ℕ} (big : 17<n) : Win n 1 (10,2) (8,3) (10,0) := by
  exact checkMove (k:=0) big (10,2) (8,3) (10,0) (10,2) (5,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3180 {n : ℕ} (big : 17<n) : Win n 2 (9,3) (8,3) (9,0) := by
  exact checkMove (k:=1) big (9,3) (8,3) (9,0) (10,2) (8,3) [(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_3179 big),True.intro⟩
theorem cornerNode100_3181 {n : ℕ} (big : 17<n) : Win n 1 (10,2) (8,4) (10,0) := by
  exact checkMove (k:=0) big (10,2) (8,4) (10,0) (10,2) (4,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3182 {n : ℕ} (big : 17<n) : Win n 2 (10,2) (8,3) (9,0) := by
  exact checkMove (k:=1) big (10,2) (8,3) (9,0) (10,2) (8,4) [(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_3181 big),True.intro⟩
theorem cornerNode100_3183 {n : ℕ} (big : 17<n) : Win n 3 (9,3) (8,3) (10,0) := by
  exact checkMove (k:=2) big (9,3) (8,3) (10,0) (10,2) (8,3) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3182 big),True.intro⟩
theorem cornerNode100_3184 {n : ℕ} (big : 17<n) : Win n 4 (8,4) (8,3) (9,1) := by
  exact checkMove (k:=3) big (8,4) (8,3) (9,1) (9,3) (8,3) [(9,0),(10,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3180 big) (by decide : 2≤3)),⟨(cornerNode100_3183 big),True.intro⟩⟩
theorem cornerNode100_3185 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (4,3) (8,2) := by
  exact checkMove (k:=4) big (8,4) (4,3) (8,2) (8,4) (8,3) [(7,1),(9,1)]
    (by decide) (by decide) ⟨(cornerNode100_3178 big),⟨(cornerNode100_3184 big),True.intro⟩⟩
theorem cornerNode100_3186 {n : ℕ} (big : 17<n) : Win n 6 (7,5) (4,3) (7,2) := by
  exact checkMove (k:=5) big (7,5) (4,3) (7,2) (8,4) (4,3) [(6,2),(7,1),(8,1),(8,2)]
    (by decide) (by decide) ⟨(cornerNode100_3165 big),⟨(cornerNode100_3166 big),⟨(cornerNode100_3173 big),⟨(cornerNode100_3185 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3187 {n : ℕ} (big : 17<n) : Win n 7 (7,5) (3,4) (6,3) := by
  exact checkMove (k:=6) big (7,5) (3,4) (6,3) (7,5) (4,3) [(6,2),(7,2)]
    (by decide) (by decide) ⟨(cornerNode100_3160 big),⟨(cornerNode100_3186 big),True.intro⟩⟩
theorem cornerNode100_3188 {n : ℕ} (big : 17<n) : Win n 5 (7,5) (5,2) (6,0) := by
  exact checkMove (k:=4) big (7,5) (5,2) (6,0) (7,4) (5,2) [(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_2528 big),True.intro⟩
theorem cornerNode100_3189 {n : ℕ} (big : 17<n) : Win n 5 (7,5) (6,1) (9,0) := by
  exact checkMove (k:=4) big (7,5) (6,1) (9,0) (7,5) (11,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2966 big),True.intro⟩
theorem cornerNode100_3190 {n : ℕ} (big : 17<n) : Win n 6 (7,5) (5,2) (8,0) := by
  exact checkMove (k:=5) big (7,5) (5,2) (8,0) (7,5) (6,1) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3189 big),True.intro⟩
theorem cornerNode100_3191 {n : ℕ} (big : 17<n) : Win n 4 (8,4) (5,2) (7,1) := by
  exact checkMove (k:=3) big (8,4) (5,2) (7,1) (8,3) (5,2) [(6,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_2521 big),⟨(cornerNode100_2524 big),⟨(cornerNode100_2527 big),True.intro⟩⟩⟩
theorem cornerNode100_3192 {n : ℕ} (big : 17<n) : Win n 4 (8,4) (6,1) (9,0) := by
  exact checkMove (k:=3) big (8,4) (6,1) (9,0) (8,4) (11,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2986 big),True.intro⟩
theorem cornerNode100_3193 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (5,2) (8,0) := by
  exact checkMove (k:=4) big (8,4) (5,2) (8,0) (8,4) (6,1) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3192 big),True.intro⟩
theorem cornerNode100_3194 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (5,2) (9,0) := by
  exact checkMove (k:=4) big (8,4) (5,2) (9,0) (8,4) (10,2) [(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_2994 big),True.intro⟩
theorem cornerNode100_3195 {n : ℕ} (big : 17<n) : Win n 3 (9,3) (5,2) (8,0) := by
  exact checkMove (k:=2) big (9,3) (5,2) (8,0) (8,2) (5,2) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2523 big),True.intro⟩
theorem cornerNode100_3196 {n : ℕ} (big : 17<n) : Win n 2 (9,3) (6,1) (8,0) := by
  exact checkMove (k:=1) big (9,3) (6,1) (8,0) (8,2) (6,1) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2525 big),True.intro⟩
theorem cornerNode100_3197 {n : ℕ} (big : 17<n) : Win n 3 (9,3) (6,1) (9,0) := by
  exact checkMove (k:=2) big (9,3) (6,1) (9,0) (9,3) (7,1) [(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_2977 big),True.intro⟩
theorem cornerNode100_3198 {n : ℕ} (big : 17<n) : Win n 4 (9,3) (5,2) (8,1) := by
  exact checkMove (k:=3) big (9,3) (5,2) (8,1) (9,3) (6,1) [(8,0),(9,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3196 big) (by decide : 2≤3)),⟨(cornerNode100_3197 big),True.intro⟩⟩
theorem cornerNode100_3199 {n : ℕ} (big : 17<n) : Win n 2 (9,2) (5,2) (8,0) := by
  exact checkMove (k:=1) big (9,2) (5,2) (8,0) (9,2) (6,1) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3168 big),True.intro⟩
theorem cornerNode100_3200 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (11,8) (9,0) := by
  exact checkMove (k:=0) big (9,2) (11,8) (9,0) (9,2) (3,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3201 {n : ℕ} (big : 17<n) : Win n 2 (9,2) (5,2) (10,0) := by
  exact checkMove (k:=1) big (9,2) (5,2) (10,0) (9,2) (11,8) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3200 big),True.intro⟩
theorem cornerNode100_3202 {n : ℕ} (big : 17<n) : Win n 3 (9,3) (5,2) (9,0) := by
  exact checkMove (k:=2) big (9,3) (5,2) (9,0) (9,2) (5,2) [(8,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_3199 big),⟨(cornerNode100_3201 big),True.intro⟩⟩
theorem cornerNode100_3203 {n : ℕ} (big : 17<n) : Win n 4 (9,3) (5,2) (10,0) := by
  exact checkMove (k:=3) big (9,3) (5,2) (10,0) (9,3) (11,2) [(9,1)]
    (by decide) (by decide) ⟨(cornerNode100_3007 big),True.intro⟩
theorem cornerNode100_3204 {n : ℕ} (big : 17<n) : Win n 3 (9,3) (11,8) (9,0) := by
  exact checkMove (k:=2) big (9,3) (11,8) (9,0) (9,3) (11,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_3004 big),True.intro⟩
theorem cornerNode100_3205 {n : ℕ} (big : 17<n) : Win n 3 (9,3) (11,8) (9,1) := by
  exact checkMove (k:=2) big (9,3) (11,8) (9,1) (9,3) (11,1) [(8,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3004 big),⟨(cornerNode100_3006 big),True.intro⟩⟩
theorem cornerNode100_3206 {n : ℕ} (big : 17<n) : Win n 2 (9,3) (11,8) (10,0) := by
  exact checkMove (k:=1) big (9,3) (11,8) (10,0) (9,2) (11,8) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3200 big),True.intro⟩
theorem cornerNode100_3207 {n : ℕ} (big : 17<n) : Win n 4 (9,3) (5,2) (10,1) := by
  exact checkMove (k:=3) big (9,3) (5,2) (10,1) (9,3) (11,8) [(9,0),(9,1),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_3204 big),⟨(cornerNode100_3205 big),⟨(liftBudget (cornerNode100_3206 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_3208 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (5,2) (9,1) := by
  exact checkMove (k:=4) big (8,4) (5,2) (9,1) (9,3) (5,2) [(8,0),(8,1),(9,0),(10,0),(10,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3195 big) (by decide : 3≤4)),⟨(cornerNode100_3198 big),⟨(liftBudget (cornerNode100_3202 big) (by decide : 3≤4)),⟨(cornerNode100_3203 big),⟨(cornerNode100_3207 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3209 {n : ℕ} (big : 17<n) : Win n 6 (7,5) (5,2) (8,1) := by
  exact checkMove (k:=5) big (7,5) (5,2) (8,1) (8,4) (5,2) [(7,1),(8,0),(9,0),(9,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3191 big) (by decide : 4≤5)),⟨(cornerNode100_3193 big),⟨(cornerNode100_3194 big),⟨(cornerNode100_3208 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3210 {n : ℕ} (big : 17<n) : Win n 7 (7,5) (3,4) (7,1) := by
  exact checkMove (k:=6) big (7,5) (3,4) (7,1) (7,5) (5,2) [(6,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3188 big) (by decide : 5≤6)),⟨(cornerNode100_3190 big),⟨(cornerNode100_3209 big),True.intro⟩⟩⟩
theorem cornerNode100_3211 {n : ℕ} (big : 17<n) : Win n 4 (6,4) (7,1) (4,0) := by
  simpa [Prod.swap] using (p979 big)
theorem cornerNode100_3212 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (7,4) (5,0) := by
  exact checkMove (k:=4) big (6,4) (7,4) (5,0) (6,4) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_3211 big),True.intro⟩
theorem cornerNode100_3216 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (7,4) (5,1) := by
  simpa [Prod.swap] using (p954 big)
theorem cornerNode100_3217 {n : ℕ} (big : 17<n) : Win n 4 (6,4) (7,4) (6,0) := by
  exact checkMove (k:=3) big (6,4) (7,4) (6,0) (6,4) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_740 big),True.intro⟩
theorem cornerNode100_3218 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (7,4) (6,2) := by
  exact checkMove (k:=4) big (6,4) (7,4) (6,2) (6,4) (6,3) [(5,1),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_756 big),⟨(cornerNode100_762 big),True.intro⟩⟩
theorem cornerNode100_3219 {n : ℕ} (big : 17<n) : Win n 6 (7,5) (7,4) (6,1) := by
  exact checkMove (k:=5) big (7,5) (7,4) (6,1) (6,4) (7,4) [(5,0),(5,1),(6,0),(6,2)]
    (by decide) (by decide) ⟨(cornerNode100_3212 big),⟨(cornerNode100_3216 big),⟨(liftBudget (cornerNode100_3217 big) (by decide : 4≤5)),⟨(cornerNode100_3218 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3220 {n : ℕ} (big : 17<n) : Win n 4 (6,4) (7,4) (6,1) := by
  exact checkMove (k:=3) big (6,4) (7,4) (6,1) (5,3) (7,4) [(5,0),(5,1),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1376 big),⟨(cornerNode100_1377 big),⟨(liftBudget (cornerNode100_1379 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_3221 {n : ℕ} (big : 17<n) : Win n 6 (7,5) (7,4) (6,2) := by
  exact checkMove (k:=5) big (7,5) (7,4) (6,2) (6,4) (7,4) [(5,1),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_3216 big),⟨(liftBudget (cornerNode100_3220 big) (by decide : 4≤5)),True.intro⟩⟩
theorem cornerNode100_3222 {n : ℕ} (big : 17<n) : Win n 4 (8,4) (10,1) (7,0) := by
  simpa [Prod.swap] using (liftBudget (p1156 big) (by decide : 3≤4))
theorem cornerNode100_3223 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (7,4) (8,0) := by
  exact checkMove (k:=4) big (8,4) (7,4) (8,0) (8,4) (10,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_3222 big),True.intro⟩
theorem cornerNode100_3224 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (7,4) (8,2) := by
  exact checkMove (k:=4) big (8,4) (7,4) (8,2) (8,4) (8,3) [(7,1),(9,1)]
    (by decide) (by decide) ⟨(cornerNode100_3178 big),⟨(cornerNode100_3184 big),True.intro⟩⟩
theorem cornerNode100_3225 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (12,1) (8,0) := by
  exact checkMove (k:=1) big (7,3) (12,1) (8,0) (8,2) (12,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3042 big),⟨(cornerNode100_3043 big),True.intro⟩⟩
theorem cornerNode100_3226 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (12,1) (10,0) := by
  exact checkMove (k:=1) big (7,3) (12,1) (10,0) (8,2) (12,1) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3043 big),True.intro⟩
theorem cornerNode100_3227 {n : ℕ} (big : 17<n) : Win n 3 (8,4) (12,1) (9,0) := by
  exact checkMove (k:=2) big (8,4) (12,1) (9,0) (7,3) (12,1) [(8,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_3225 big),⟨(cornerNode100_3226 big),True.intro⟩⟩
theorem cornerNode100_3228 {n : ℕ} (big : 17<n) : Win n 4 (8,4) (7,1) (10,0) := by
  exact checkMove (k:=3) big (8,4) (7,1) (10,0) (8,4) (12,1) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3227 big),True.intro⟩
theorem cornerNode100_3229 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (7,4) (9,0) := by
  exact checkMove (k:=4) big (8,4) (7,4) (9,0) (8,4) (7,1) [(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_3228 big),True.intro⟩
theorem cornerNode100_3230 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (7,4) (9,0) := by
  exact checkMove (k:=0) big (8,2) (7,4) (9,0) (8,2) (11,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3231 {n : ℕ} (big : 17<n) : Win n 2 (9,3) (7,4) (8,0) := by
  exact checkMove (k:=1) big (9,3) (7,4) (8,0) (8,2) (7,4) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3230 big),True.intro⟩
theorem cornerNode100_3232 {n : ℕ} (big : 17<n) : Win n 4 (9,3) (7,4) (8,1) := by
  exact checkMove (k:=3) big (9,3) (7,4) (8,1) (9,3) (7,3) [(8,0),(9,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2869 big) (by decide : 2≤3)),⟨(cornerNode100_2870 big),True.intro⟩⟩
theorem cornerNode100_3233 {n : ℕ} (big : 17<n) : Win n 3 (9,3) (7,4) (9,0) := by
  exact checkMove (k:=2) big (9,3) (7,4) (9,0) (9,3) (7,1) [(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_2977 big),True.intro⟩
theorem cornerNode100_3234 {n : ℕ} (big : 17<n) : Win n 1 (10,2) (7,4) (9,0) := by
  exact checkMove (k:=0) big (10,2) (7,4) (9,0) (10,2) (7,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3235 {n : ℕ} (big : 17<n) : Win n 2 (9,3) (7,4) (10,0) := by
  exact checkMove (k:=1) big (9,3) (7,4) (10,0) (10,2) (7,4) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3234 big),True.intro⟩
theorem cornerNode100_3236 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (7,4) (9,1) := by
  exact checkMove (k:=4) big (8,4) (7,4) (9,1) (9,3) (7,4) [(8,0),(8,1),(9,0),(10,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3231 big) (by decide : 2≤4)),⟨(cornerNode100_3232 big),⟨(liftBudget (cornerNode100_3233 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_3235 big) (by decide : 2≤4)),True.intro⟩⟩⟩⟩
theorem cornerNode100_3237 {n : ℕ} (big : 17<n) : Win n 6 (7,5) (7,4) (8,1) := by
  exact checkMove (k:=5) big (7,5) (7,4) (8,1) (8,4) (7,4) [(8,0),(8,2),(9,0),(9,1)]
    (by decide) (by decide) ⟨(cornerNode100_3223 big),⟨(cornerNode100_3224 big),⟨(cornerNode100_3229 big),⟨(cornerNode100_3236 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3238 {n : ℕ} (big : 17<n) : Win n 3 (9,3) (7,4) (9,1) := by
  exact checkMove (k:=2) big (9,3) (7,4) (9,1) (9,3) (7,1) [(9,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_2974 big),⟨(cornerNode100_2977 big),True.intro⟩⟩
theorem cornerNode100_3239 {n : ℕ} (big : 17<n) : Win n 4 (8,4) (7,4) (8,1) := by
  exact checkMove (k:=3) big (8,4) (7,4) (8,1) (9,3) (7,4) [(8,0),(9,0),(9,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3231 big) (by decide : 2≤3)),⟨(cornerNode100_3233 big),⟨(cornerNode100_3238 big),True.intro⟩⟩⟩
theorem cornerNode100_3240 {n : ℕ} (big : 17<n) : Win n 6 (7,5) (7,4) (8,2) := by
  exact checkMove (k:=5) big (7,5) (7,4) (8,2) (8,4) (7,4) [(8,1),(9,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3239 big) (by decide : 4≤5)),⟨(cornerNode100_3236 big),True.intro⟩⟩
theorem cornerNode100_3241 {n : ℕ} (big : 17<n) : Win n 7 (7,5) (3,4) (7,2) := by
  exact checkMove (k:=6) big (7,5) (3,4) (7,2) (7,5) (7,4) [(6,1),(6,2),(8,1),(8,2)]
    (by decide) (by decide) ⟨(cornerNode100_3219 big),⟨(cornerNode100_3221 big),⟨(cornerNode100_3237 big),⟨(cornerNode100_3240 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3242 {n : ℕ} (big : 17<n) : Win n 7 (7,5) (3,4) (7,3) := by
  exact checkMove (k:=6) big (7,5) (3,4) (7,3) (7,5) (7,4) [(6,2),(8,2)]
    (by decide) (by decide) ⟨(cornerNode100_3221 big),⟨(cornerNode100_3240 big),True.intro⟩⟩
theorem cornerNode100_3243 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (3,4) (6,2) := by
  exact checkMove (k:=7) big (7,6) (3,4) (6,2) (7,5) (3,4) [(5,1),(5,3),(6,3),(7,1),(7,2),(7,3)]
    (by decide) (by decide) ⟨(cornerNode100_3152 big),⟨(cornerNode100_3159 big),⟨(cornerNode100_3187 big),⟨(cornerNode100_3210 big),⟨(cornerNode100_3241 big),⟨(cornerNode100_3242 big),True.intro⟩⟩⟩⟩⟩⟩
theorem cornerNode100_3244 {n : ℕ} (big : 17<n) : Win n 6 (7,5) (4,3) (5,1) := by
  exact checkMove (k:=5) big (7,5) (4,3) (5,1) (6,4) (4,3) [(5,0),(6,0),(6,2)]
    (by decide) (by decide) ⟨(cornerNode100_1340 big),⟨(liftBudget (cornerNode100_1341 big) (by decide : 4≤5)),⟨(cornerNode100_1342 big),True.intro⟩⟩⟩
theorem cornerNode100_3245 {n : ℕ} (big : 17<n) : Win n 4 (8,4) (4,3) (6,0) := by
  exact checkMove (k:=3) big (8,4) (4,3) (6,0) (8,4) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2726 big),True.intro⟩
theorem cornerNode100_3246 {n : ℕ} (big : 17<n) : Win n 2 (7,1) (4,3) (5,0) := by
  exact checkMove (k:=1) big (7,1) (4,3) (5,0) (6,2) (4,3) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_501 big),True.intro⟩
theorem cornerNode100_3247 {n : ℕ} (big : 17<n) : Win n 3 (8,2) (4,3) (5,1) := by
  exact checkMove (k:=2) big (8,2) (4,3) (5,1) (7,1) (4,3) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3246 big),True.intro⟩
theorem cornerNode100_3248 {n : ℕ} (big : 17<n) : Win n 4 (9,3) (4,3) (6,2) := by
  exact checkMove (k:=3) big (9,3) (4,3) (6,2) (8,2) (4,3) [(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_3247 big),True.intro⟩
theorem cornerNode100_3249 {n : ℕ} (big : 17<n) : Win n 2 (9,3) (6,3) (7,0) := by
  exact checkMove (k:=1) big (9,3) (6,3) (7,0) (8,2) (6,3) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_757 big),True.intro⟩
theorem cornerNode100_3250 {n : ℕ} (big : 17<n) : Win n 3 (9,3) (6,3) (8,0) := by
  exact checkMove (k:=2) big (9,3) (6,3) (8,0) (8,2) (6,3) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_760 big),True.intro⟩
theorem cornerNode100_3251 {n : ℕ} (big : 17<n) : Win n 4 (9,3) (4,3) (7,1) := by
  exact checkMove (k:=3) big (9,3) (4,3) (7,1) (9,3) (6,3) [(7,0),(8,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3249 big) (by decide : 2≤3)),⟨(cornerNode100_3250 big),True.intro⟩⟩
theorem cornerNode100_3252 {n : ℕ} (big : 17<n) : Win n 4 (9,3) (4,3) (8,1) := by
  exact checkMove (k:=3) big (9,3) (4,3) (8,1) (9,3) (6,1) [(8,0),(9,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3196 big) (by decide : 2≤3)),⟨(cornerNode100_3197 big),True.intro⟩⟩
theorem cornerNode100_3253 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (4,3) (7,2) := by
  exact checkMove (k:=4) big (8,4) (4,3) (7,2) (9,3) (4,3) [(6,2),(7,1),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_3248 big),⟨(cornerNode100_3251 big),⟨(cornerNode100_3252 big),True.intro⟩⟩⟩
theorem cornerNode100_3254 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (4,3) (8,0) := by
  exact checkMove (k:=4) big (8,4) (4,3) (8,0) (8,4) (6,1) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3192 big),True.intro⟩
theorem cornerNode100_3255 {n : ℕ} (big : 17<n) : Win n 6 (7,5) (4,3) (7,1) := by
  exact checkMove (k:=5) big (7,5) (4,3) (7,1) (8,4) (4,3) [(6,0),(6,2),(7,2),(8,0),(8,1),(8,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3245 big) (by decide : 4≤5)),⟨(cornerNode100_3165 big),⟨(cornerNode100_3253 big),⟨(cornerNode100_3254 big),⟨(cornerNode100_3173 big),⟨(cornerNode100_3185 big),True.intro⟩⟩⟩⟩⟩⟩
theorem cornerNode100_3256 {n : ℕ} (big : 17<n) : Win n 7 (7,5) (3,4) (6,2) := by
  exact checkMove (k:=6) big (7,5) (3,4) (6,2) (7,5) (4,3) [(5,1),(7,1),(7,2)]
    (by decide) (by decide) ⟨(cornerNode100_3244 big),⟨(cornerNode100_3255 big),⟨(cornerNode100_3186 big),True.intro⟩⟩⟩
theorem cornerNode100_3257 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (3,4) (6,3) := by
  exact checkMove (k:=7) big (7,6) (3,4) (6,3) (7,5) (3,4) [(5,3),(6,2),(7,2),(7,3)]
    (by decide) (by decide) ⟨(cornerNode100_3159 big),⟨(cornerNode100_3256 big),⟨(cornerNode100_3241 big),⟨(cornerNode100_3242 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3258 {n : ℕ} (big : 17<n) : Win n 9 (7,6) (2,5) (5,3) := by
  exact checkMove (k:=8) big (7,6) (2,5) (5,3) (7,6) (3,4) [(4,2),(6,2),(6,3)]
    (by decide) (by decide) ⟨(cornerNode100_3150 big),⟨(cornerNode100_3243 big),⟨(cornerNode100_3257 big),True.intro⟩⟩⟩
theorem cornerNode100_3259 {n : ℕ} (big : 17<n) : Win n 7 (7,5) (2,5) (4,4) := by
  exact checkMove (k:=6) big (7,5) (2,5) (4,4) (6,4) (2,5) [(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_3141 big),True.intro⟩
theorem cornerNode100_3260 {n : ℕ} (big : 17<n) : Win n 1 (6,2) (4,5) (6,0) := by
  exact checkMove (k:=0) big (6,2) (4,5) (6,0) (6,2) (4,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3261 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (4,5) (5,0) := by
  exact checkMove (k:=1) big (5,3) (4,5) (5,0) (6,2) (4,5) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_3260 big),True.intro⟩
theorem cornerNode100_3262 {n : ℕ} (big : 17<n) : Win n 4 (5,3) (4,5) (6,0) := by
  exact checkMove (k:=3) big (5,3) (4,5) (6,0) (5,3) (8,1) [(5,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1345 big) (by decide : 2≤3)),True.intro⟩
theorem cornerNode100_3263 {n : ℕ} (big : 17<n) : Win n 4 (5,3) (4,5) (6,1) := by
  exact checkMove (k:=3) big (5,3) (4,5) (6,1) (5,3) (8,1) [(5,0),(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1345 big) (by decide : 2≤3)),⟨(liftBudget (cornerNode100_1346 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_3264 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (4,5) (5,1) := by
  exact checkMove (k:=4) big (6,4) (4,5) (5,1) (5,3) (4,5) [(5,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3261 big) (by decide : 2≤4)),⟨(cornerNode100_3262 big),⟨(cornerNode100_3263 big),True.intro⟩⟩⟩
theorem cornerNode100_3265 {n : ℕ} (big : 17<n) : Win n 4 (6,4) (4,2) (5,0) := by
  exact checkMove (k:=3) big (6,4) (4,2) (5,0) (6,3) (4,2) [(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_673 big),True.intro⟩
theorem cornerNode100_3266 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (4,2) (7,0) := by
  exact checkMove (k:=4) big (6,4) (4,2) (7,0) (6,4) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2667 big),True.intro⟩
theorem cornerNode100_3267 {n : ℕ} (big : 17<n) : Win n 4 (7,3) (4,2) (6,1) := by
  exact checkMove (k:=3) big (7,3) (4,2) (6,1) (7,3) (4,1) [(6,0),(7,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_733 big) (by decide : 2≤3)),⟨(liftBudget (cornerNode100_734 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_3268 {n : ℕ} (big : 17<n) : Win n 4 (7,3) (4,2) (8,0) := by
  exact checkMove (k:=3) big (7,3) (4,2) (8,0) (7,3) (9,2) [(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_1325 big),True.intro⟩
theorem cornerNode100_3269 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (9,7) (7,0) := by
  exact checkMove (k:=2) big (7,3) (9,7) (7,0) (7,3) (9,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1322 big),True.intro⟩
theorem cornerNode100_3270 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (9,7) (7,1) := by
  exact checkMove (k:=2) big (7,3) (9,7) (7,1) (7,3) (9,1) [(6,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1322 big),⟨(cornerNode100_1324 big),True.intro⟩⟩
theorem cornerNode100_3271 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (9,7) (8,0) := by
  exact checkMove (k:=1) big (7,3) (9,7) (8,0) (7,2) (9,7) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1313 big),True.intro⟩
theorem cornerNode100_3272 {n : ℕ} (big : 17<n) : Win n 4 (7,3) (4,2) (8,1) := by
  exact checkMove (k:=3) big (7,3) (4,2) (8,1) (7,3) (9,7) [(7,0),(7,1),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_3269 big),⟨(cornerNode100_3270 big),⟨(liftBudget (cornerNode100_3271 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_3273 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (4,2) (7,1) := by
  exact checkMove (k:=4) big (6,4) (4,2) (7,1) (7,3) (4,2) [(6,1),(7,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_3267 big),⟨(liftBudget (cornerNode100_1315 big) (by decide : 3≤4)),⟨(cornerNode100_3268 big),⟨(cornerNode100_3272 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3274 {n : ℕ} (big : 17<n) : Win n 6 (6,4) (4,5) (6,1) := by
  exact checkMove (k:=5) big (6,4) (4,5) (6,1) (6,4) (4,2) [(5,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3265 big) (by decide : 4≤5)),⟨(cornerNode100_3266 big),⟨(cornerNode100_3273 big),True.intro⟩⟩⟩
theorem cornerNode100_3275 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (4,5) (6,2) := by
  exact checkMove (k:=4) big (6,4) (4,5) (6,2) (6,4) (6,3) [(5,1),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_756 big),⟨(cornerNode100_762 big),True.intro⟩⟩
theorem cornerNode100_3276 {n : ℕ} (big : 17<n) : Win n 7 (7,5) (4,5) (5,2) := by
  exact checkMove (k:=6) big (7,5) (4,5) (5,2) (6,4) (4,5) [(5,1),(6,1),(6,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3264 big) (by decide : 5≤6)),⟨(cornerNode100_3274 big),⟨(liftBudget (cornerNode100_3275 big) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem cornerNode100_3277 {n : ℕ} (big : 17<n) : Win n 7 (7,5) (4,5) (6,2) := by
  exact checkMove (k:=6) big (7,5) (4,5) (6,2) (7,5) (4,3) [(5,1),(7,1),(7,2)]
    (by decide) (by decide) ⟨(cornerNode100_3244 big),⟨(cornerNode100_3255 big),⟨(cornerNode100_3186 big),True.intro⟩⟩⟩
theorem cornerNode100_3278 {n : ℕ} (big : 17<n) : Win n 8 (7,5) (2,5) (5,3) := by
  exact checkMove (k:=7) big (7,5) (2,5) (5,3) (7,5) (4,5) [(5,2),(6,2)]
    (by decide) (by decide) ⟨(cornerNode100_3276 big),⟨(cornerNode100_3277 big),True.intro⟩⟩

#print axioms cornerNode100_3278
end OMA.S_oeis_a225551.SolUpper100
