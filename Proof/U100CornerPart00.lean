import SolRing
import U100Track

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolHandoff.RingCert
set_option maxHeartbeats 3000000
set_option linter.unnecessarySeqFocus false

theorem cornerNode100_0 {n : ℕ} (big : 17<n) : Win n 1 (0,2) (5,1) (1,0) := by
  exact checkMove (k:=0) big (0,2) (5,1) (1,0) (0,2) (1,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1 {n : ℕ} (big : 17<n) : Win n 2 (1,3) (5,1) (0,0) := by
  exact checkMove (k:=1) big (1,3) (5,1) (0,0) (0,2) (5,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_0 big),True.intro⟩
theorem cornerNode100_2 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (5,1) (1,0) := by
  exact checkMove (k:=0) big (2,2) (5,1) (1,0) (2,2) (1,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (5,1) (3,0) := by
  exact checkMove (k:=0) big (2,2) (5,1) (3,0) (2,2) (3,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4 {n : ℕ} (big : 17<n) : Win n 2 (1,3) (5,1) (2,0) := by
  exact checkMove (k:=1) big (1,3) (5,1) (2,0) (2,2) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_2 big),⟨(cornerNode100_3 big),True.intro⟩⟩
theorem cornerNode100_5 {n : ℕ} (big : 17<n) : Win n 3 (0,4) (5,1) (1,0) := by
  exact checkMove (k:=2) big (0,4) (5,1) (1,0) (1,3) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1 big),⟨(cornerNode100_4 big),True.intro⟩⟩
theorem cornerNode100_6 {n : ℕ} (big : 17<n) : Win n 4 (0,5) (5,1) (0,0) := by
  exact checkMove (k:=3) big (0,5) (5,1) (0,0) (0,4) (5,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_5 big),True.intro⟩
theorem cornerNode100_7 {n : ℕ} (big : 17<n) : Win n 3 (0,4) (5,1) (3,0) := by
  exact checkMove (k:=2) big (0,4) (5,1) (3,0) (1,3) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_4 big),True.intro⟩
theorem cornerNode100_8 {n : ℕ} (big : 17<n) : Win n 4 (0,5) (5,1) (2,0) := by
  exact checkMove (k:=3) big (0,5) (5,1) (2,0) (0,4) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_5 big),⟨(cornerNode100_7 big),True.intro⟩⟩
theorem cornerNode100_9 {n : ℕ} (big : 17<n) : Win n 5 (1,6) (5,1) (1,0) := by
  exact checkMove (k:=4) big (1,6) (5,1) (1,0) (0,5) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_6 big),⟨(cornerNode100_8 big),True.intro⟩⟩
theorem cornerNode100_10 {n : ℕ} (big : 17<n) : Win n 5 (1,6) (5,1) (3,0) := by
  exact checkMove (k:=4) big (1,6) (5,1) (3,0) (0,5) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_8 big),True.intro⟩
theorem cornerNode100_11 {n : ℕ} (big : 17<n) : Win n 6 (1,6) (1,5) (2,0) := by
  exact checkMove (k:=5) big (1,6) (1,5) (2,0) (1,6) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_9 big),⟨(cornerNode100_10 big),True.intro⟩⟩
theorem cornerNode100_12 {n : ℕ} (big : 17<n) : Win n 1 (0,2) (3,1) (0,0) := by
  exact checkMove (k:=0) big (0,2) (3,1) (0,0) (0,2) (0,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_13 {n : ℕ} (big : 17<n) : Win n 2 (0,3) (3,1) (1,0) := by
  exact checkMove (k:=1) big (0,3) (3,1) (1,0) (0,2) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_12 big),True.intro⟩
theorem cornerNode100_14 {n : ℕ} (big : 17<n) : Win n 3 (0,4) (3,1) (0,0) := by
  exact checkMove (k:=2) big (0,4) (3,1) (0,0) (0,3) (3,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_13 big),True.intro⟩
theorem cornerNode100_15 {n : ℕ} (big : 17<n) : Win n 4 (0,5) (3,1) (1,0) := by
  exact checkMove (k:=3) big (0,5) (3,1) (1,0) (0,4) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_14 big),True.intro⟩
theorem cornerNode100_16 {n : ℕ} (big : 17<n) : Win n 5 (1,6) (3,1) (0,0) := by
  exact checkMove (k:=4) big (1,6) (3,1) (0,0) (0,5) (3,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_15 big),True.intro⟩
theorem cornerNode100_17 {n : ℕ} (big : 17<n) : Win n 6 (1,6) (3,3) (1,0) := by
  exact checkMove (k:=5) big (1,6) (3,3) (1,0) (1,6) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_16 big),True.intro⟩
theorem cornerNode100_18 {n : ℕ} (big : 17<n) : Win n 1 (2,5) (1,1) (0,4) := by
  exact checkMove (k:=0) big (2,5) (1,1) (0,4) (2,5) (0,2) []
    (by decide) (by decide) True.intro
theorem cornerNode100_19 {n : ℕ} (big : 17<n) : Win n 2 (2,5) (3,1) (0,3) := by
  exact checkMove (k:=1) big (2,5) (3,1) (0,3) (2,5) (1,1) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_18 big),True.intro⟩
theorem cornerNode100_20 {n : ℕ} (big : 17<n) : Win n 1 (2,3) (3,1) (0,3) := by
  simpa [Prod.swap] using (p1295 big)
theorem cornerNode100_21 {n : ℕ} (big : 17<n) : Win n 2 (1,4) (3,1) (0,2) := by
  exact checkMove (k:=1) big (1,4) (3,1) (0,2) (2,3) (3,1) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_20 big),True.intro⟩
theorem cornerNode100_22 {n : ℕ} (big : 17<n) : Win n 3 (2,5) (3,1) (1,2) := by
  exact checkMove (k:=2) big (2,5) (3,1) (1,2) (1,4) (3,1) [(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_21 big),True.intro⟩
theorem cornerNode100_23 {n : ℕ} (big : 17<n) : Win n 4 (1,6) (3,1) (0,2) := by
  exact checkMove (k:=3) big (1,6) (3,1) (0,2) (2,5) (3,1) [(0,3),(1,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_19 big) (by decide : 2≤3)),⟨(cornerNode100_22 big),True.intro⟩⟩
theorem cornerNode100_24 {n : ℕ} (big : 17<n) : Win n 1 (2,4) (1,1) (0,4) := by
  exact checkMove (k:=0) big (2,4) (1,1) (0,4) (2,4) (0,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_25 {n : ℕ} (big : 17<n) : Win n 2 (2,5) (1,1) (0,3) := by
  exact checkMove (k:=1) big (2,5) (1,1) (0,3) (2,4) (1,1) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_24 big),True.intro⟩
theorem cornerNode100_26 {n : ℕ} (big : 17<n) : Win n 1 (2,5) (1,1) (0,5) := by
  exact checkMove (k:=0) big (2,5) (1,1) (0,5) (2,5) (0,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_27 {n : ℕ} (big : 17<n) : Win n 3 (1,6) (1,1) (0,4) := by
  exact checkMove (k:=2) big (1,6) (1,1) (0,4) (2,5) (1,1) [(0,3),(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_25 big),⟨(liftBudget (cornerNode100_26 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_28 {n : ℕ} (big : 17<n) : Win n 4 (1,6) (3,1) (0,3) := by
  exact checkMove (k:=3) big (1,6) (3,1) (0,3) (1,6) (1,1) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_27 big),True.intro⟩
theorem cornerNode100_29 {n : ℕ} (big : 17<n) : Win n 3 (1,5) (3,1) (1,2) := by
  exact checkMove (k:=2) big (1,5) (3,1) (1,2) (1,4) (3,1) [(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_21 big),True.intro⟩
theorem cornerNode100_30 {n : ℕ} (big : 17<n) : Win n 4 (1,6) (3,1) (2,3) := by
  exact checkMove (k:=3) big (1,6) (3,1) (2,3) (1,5) (3,1) [(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_29 big),True.intro⟩
theorem cornerNode100_31 {n : ℕ} (big : 17<n) : Win n 6 (1,6) (3,3) (1,2) := by
  exact checkMove (k:=5) big (1,6) (3,3) (1,2) (1,6) (3,1) [(0,2),(0,3),(2,3)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_23 big) (by decide : 4≤5)),⟨(liftBudget (cornerNode100_28 big) (by decide : 4≤5)),⟨(liftBudget (cornerNode100_30 big) (by decide : 4≤5)),True.intro⟩⟩⟩
theorem cornerNode100_32 {n : ℕ} (big : 17<n) : Win n 1 (0,2) (3,1) (1,0) := by
  exact checkMove (k:=0) big (0,2) (3,1) (1,0) (0,2) (1,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_33 {n : ℕ} (big : 17<n) : Win n 2 (0,3) (3,1) (0,0) := by
  exact checkMove (k:=1) big (0,3) (3,1) (0,0) (0,2) (3,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_32 big),True.intro⟩
theorem cornerNode100_34 {n : ℕ} (big : 17<n) : Win n 3 (0,4) (3,1) (1,0) := by
  exact checkMove (k:=2) big (0,4) (3,1) (1,0) (0,3) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_33 big),True.intro⟩
theorem cornerNode100_35 {n : ℕ} (big : 17<n) : Win n 4 (0,5) (3,1) (0,0) := by
  exact checkMove (k:=3) big (0,5) (3,1) (0,0) (0,4) (3,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_34 big),True.intro⟩
theorem cornerNode100_36 {n : ℕ} (big : 17<n) : Win n 5 (0,5) (3,3) (1,0) := by
  exact checkMove (k:=4) big (0,5) (3,3) (1,0) (0,5) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_35 big),True.intro⟩
theorem cornerNode100_37 {n : ℕ} (big : 17<n) : Win n 3 (1,4) (3,1) (0,0) := by
  exact checkMove (k:=2) big (1,4) (3,1) (0,0) (0,3) (3,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_13 big),True.intro⟩
theorem cornerNode100_38 {n : ℕ} (big : 17<n) : Win n 4 (1,4) (3,3) (1,0) := by
  exact checkMove (k:=3) big (1,4) (3,3) (1,0) (1,4) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_37 big),True.intro⟩
theorem cornerNode100_39 {n : ℕ} (big : 17<n) : Win n 3 (1,4) (3,3) (1,2) := by
  exact checkMove (k:=2) big (1,4) (3,3) (1,2) (1,4) (3,1) [(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_21 big),True.intro⟩
theorem cornerNode100_40 {n : ℕ} (big : 17<n) : Win n 3 (0,3) (3,3) (1,0) := by
  exact checkMove (k:=2) big (0,3) (3,3) (1,0) (0,3) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_33 big),True.intro⟩
theorem cornerNode100_41 {n : ℕ} (big : 17<n) : Win n 1 (0,2) (3,3) (1,0) := by
  exact checkMove (k:=0) big (0,2) (3,3) (1,0) (0,2) (1,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_42 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (3,3) (1,0) := by
  exact checkMove (k:=0) big (1,2) (3,3) (1,0) (1,2) (1,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_43 {n : ℕ} (big : 17<n) : Win n 2 (0,2) (3,3) (2,0) := by
  exact checkMove (k:=1) big (0,2) (3,3) (2,0) (1,2) (3,3) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_42 big),True.intro⟩
theorem cornerNode100_44 {n : ℕ} (big : 17<n) : Win n 3 (0,3) (3,3) (2,1) := by
  exact checkMove (k:=2) big (0,3) (3,3) (2,1) (0,2) (3,3) [(1,0),(2,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_41 big) (by decide : 1≤2)),⟨(cornerNode100_43 big),True.intro⟩⟩
theorem cornerNode100_45 {n : ℕ} (big : 17<n) : Win n 4 (1,4) (3,3) (2,0) := by
  exact checkMove (k:=3) big (1,4) (3,3) (2,0) (0,3) (3,3) [(1,0),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_40 big),⟨(cornerNode100_44 big),True.intro⟩⟩
theorem cornerNode100_46 {n : ℕ} (big : 17<n) : Win n 5 (0,5) (3,3) (2,1) := by
  exact checkMove (k:=4) big (0,5) (3,3) (2,1) (1,4) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_38 big),⟨(liftBudget (cornerNode100_39 big) (by decide : 3≤4)),⟨(cornerNode100_45 big),True.intro⟩⟩⟩
theorem cornerNode100_47 {n : ℕ} (big : 17<n) : Win n 6 (1,6) (3,3) (2,0) := by
  exact checkMove (k:=5) big (1,6) (3,3) (2,0) (0,5) (3,3) [(1,0),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_36 big),⟨(cornerNode100_46 big),True.intro⟩⟩
theorem cornerNode100_48 {n : ℕ} (big : 17<n) : Win n 7 (1,6) (1,5) (2,1) := by
  exact checkMove (k:=6) big (1,6) (1,5) (2,1) (1,6) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_17 big),⟨(cornerNode100_31 big),⟨(cornerNode100_47 big),True.intro⟩⟩⟩
theorem cornerNode100_49 {n : ℕ} (big : 17<n) : Win n 5 (1,6) (3,1) (1,0) := by
  exact checkMove (k:=4) big (1,6) (3,1) (1,0) (0,5) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_35 big),True.intro⟩
theorem cornerNode100_50 {n : ℕ} (big : 17<n) : Win n 3 (0,4) (3,1) (1,2) := by
  exact checkMove (k:=2) big (0,4) (3,1) (1,2) (1,4) (3,1) [(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_21 big),True.intro⟩
theorem cornerNode100_51 {n : ℕ} (big : 17<n) : Win n 4 (0,5) (3,1) (0,2) := by
  exact checkMove (k:=3) big (0,5) (3,1) (0,2) (0,4) (3,1) [(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_50 big),True.intro⟩
theorem cornerNode100_52 {n : ℕ} (big : 17<n) : Win n 1 (2,4) (3,2) (0,4) := by
  simpa [Prod.swap] using (p1297 big)
theorem cornerNode100_53 {n : ℕ} (big : 17<n) : Win n 2 (1,5) (3,2) (0,3) := by
  exact checkMove (k:=1) big (1,5) (3,2) (0,3) (2,4) (3,2) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_52 big),True.intro⟩
theorem cornerNode100_54 {n : ℕ} (big : 17<n) : Win n 3 (0,5) (3,2) (1,3) := by
  exact checkMove (k:=2) big (0,5) (3,2) (1,3) (1,5) (3,2) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_53 big),True.intro⟩
theorem cornerNode100_55 {n : ℕ} (big : 17<n) : Win n 4 (0,5) (3,1) (0,3) := by
  exact checkMove (k:=3) big (0,5) (3,1) (0,3) (0,5) (3,2) [(1,3)]
    (by decide) (by decide) ⟨(cornerNode100_54 big),True.intro⟩
theorem cornerNode100_56 {n : ℕ} (big : 17<n) : Win n 4 (0,5) (3,1) (2,3) := by
  exact checkMove (k:=3) big (0,5) (3,1) (2,3) (1,5) (3,1) [(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_29 big),True.intro⟩
theorem cornerNode100_57 {n : ℕ} (big : 17<n) : Win n 5 (1,6) (3,1) (1,2) := by
  exact checkMove (k:=4) big (1,6) (3,1) (1,2) (0,5) (3,1) [(0,2),(0,3),(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_51 big),⟨(cornerNode100_55 big),⟨(cornerNode100_56 big),True.intro⟩⟩⟩
theorem cornerNode100_58 {n : ℕ} (big : 17<n) : Win n 6 (1,6) (3,5) (1,1) := by
  exact checkMove (k:=5) big (1,6) (3,5) (1,1) (1,6) (3,1) [(0,0),(0,2),(1,0),(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_16 big),⟨(liftBudget (cornerNode100_23 big) (by decide : 4≤5)),⟨(cornerNode100_49 big),⟨(cornerNode100_57 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_59 {n : ℕ} (big : 17<n) : Win n 6 (1,6) (3,5) (1,2) := by
  exact checkMove (k:=5) big (1,6) (3,5) (1,2) (1,6) (3,1) [(0,2),(0,3),(2,3)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_23 big) (by decide : 4≤5)),⟨(liftBudget (cornerNode100_28 big) (by decide : 4≤5)),⟨(liftBudget (cornerNode100_30 big) (by decide : 4≤5)),True.intro⟩⟩⟩
theorem cornerNode100_60 {n : ℕ} (big : 17<n) : Win n 5 (0,5) (3,5) (1,0) := by
  exact checkMove (k:=4) big (0,5) (3,5) (1,0) (0,5) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_35 big),True.intro⟩
theorem cornerNode100_61 {n : ℕ} (big : 17<n) : Win n 3 (0,5) (3,1) (1,2) := by
  exact checkMove (k:=2) big (0,5) (3,1) (1,2) (1,4) (3,1) [(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_21 big),True.intro⟩
theorem cornerNode100_62 {n : ℕ} (big : 17<n) : Win n 5 (0,5) (3,5) (1,1) := by
  exact checkMove (k:=4) big (0,5) (3,5) (1,1) (0,5) (3,1) [(0,0),(0,2),(1,0),(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_35 big),⟨(cornerNode100_51 big),⟨(cornerNode100_15 big),⟨(liftBudget (cornerNode100_61 big) (by decide : 3≤4)),True.intro⟩⟩⟩⟩
theorem cornerNode100_63 {n : ℕ} (big : 17<n) : Win n 5 (0,5) (3,5) (1,2) := by
  exact checkMove (k:=4) big (0,5) (3,5) (1,2) (0,5) (3,1) [(0,2),(0,3),(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_51 big),⟨(cornerNode100_55 big),⟨(cornerNode100_56 big),True.intro⟩⟩⟩
theorem cornerNode100_64 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (7,1) (0,0) := by
  exact checkMove (k:=0) big (1,2) (7,1) (0,0) (1,2) (0,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_65 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (7,1) (2,0) := by
  exact checkMove (k:=0) big (1,2) (7,1) (2,0) (1,2) (2,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_66 {n : ℕ} (big : 17<n) : Win n 2 (0,3) (7,1) (1,0) := by
  exact checkMove (k:=1) big (0,3) (7,1) (1,0) (1,2) (7,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_64 big),⟨(cornerNode100_65 big),True.intro⟩⟩
theorem cornerNode100_67 {n : ℕ} (big : 17<n) : Win n 3 (1,4) (7,1) (0,0) := by
  exact checkMove (k:=2) big (1,4) (7,1) (0,0) (0,3) (7,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_66 big),True.intro⟩
theorem cornerNode100_68 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (7,1) (1,0) := by
  exact checkMove (k:=1) big (2,3) (7,1) (1,0) (1,2) (7,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_64 big),⟨(cornerNode100_65 big),True.intro⟩⟩
theorem cornerNode100_69 {n : ℕ} (big : 17<n) : Win n 1 (3,2) (7,1) (2,0) := by
  simpa [Prod.swap] using (swapWin (p1232 big))
theorem cornerNode100_70 {n : ℕ} (big : 17<n) : Win n 1 (3,2) (7,1) (4,0) := by
  simpa [Prod.swap] using (p170 big)
theorem cornerNode100_71 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (7,1) (3,0) := by
  exact checkMove (k:=1) big (2,3) (7,1) (3,0) (3,2) (7,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_69 big),⟨(cornerNode100_70 big),True.intro⟩⟩
theorem cornerNode100_72 {n : ℕ} (big : 17<n) : Win n 3 (1,4) (7,1) (2,0) := by
  exact checkMove (k:=2) big (1,4) (7,1) (2,0) (2,3) (7,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_68 big),⟨(cornerNode100_71 big),True.intro⟩⟩
theorem cornerNode100_73 {n : ℕ} (big : 17<n) : Win n 4 (0,5) (7,1) (1,0) := by
  exact checkMove (k:=3) big (0,5) (7,1) (1,0) (1,4) (7,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_67 big),⟨(cornerNode100_72 big),True.intro⟩⟩
theorem cornerNode100_74 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (7,1) (5,0) := by
  exact checkMove (k:=1) big (2,3) (7,1) (5,0) (3,2) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_70 big),True.intro⟩
theorem cornerNode100_75 {n : ℕ} (big : 17<n) : Win n 3 (1,4) (7,1) (4,0) := by
  exact checkMove (k:=2) big (1,4) (7,1) (4,0) (2,3) (7,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_71 big),⟨(cornerNode100_74 big),True.intro⟩⟩
theorem cornerNode100_76 {n : ℕ} (big : 17<n) : Win n 4 (0,5) (7,1) (3,0) := by
  exact checkMove (k:=3) big (0,5) (7,1) (3,0) (1,4) (7,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_72 big),⟨(cornerNode100_75 big),True.intro⟩⟩
theorem cornerNode100_77 {n : ℕ} (big : 17<n) : Win n 5 (0,5) (3,5) (2,0) := by
  exact checkMove (k:=4) big (0,5) (3,5) (2,0) (0,5) (7,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_73 big),⟨(cornerNode100_76 big),True.intro⟩⟩
theorem cornerNode100_78 {n : ℕ} (big : 17<n) : Win n 3 (1,4) (3,1) (1,0) := by
  exact checkMove (k:=2) big (1,4) (3,1) (1,0) (0,3) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_33 big),True.intro⟩
theorem cornerNode100_79 {n : ℕ} (big : 17<n) : Win n 2 (2,4) (3,1) (0,2) := by
  exact checkMove (k:=1) big (2,4) (3,1) (0,2) (2,3) (3,1) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_20 big),True.intro⟩
theorem cornerNode100_80 {n : ℕ} (big : 17<n) : Win n 1 (2,4) (3,1) (0,3) := by
  exact checkMove (k:=0) big (2,4) (3,1) (0,3) (2,4) (0,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_81 {n : ℕ} (big : 17<n) : Win n 3 (1,4) (3,1) (1,2) := by
  exact checkMove (k:=2) big (1,4) (3,1) (1,2) (2,4) (3,1) [(0,2),(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_79 big),⟨(liftBudget (cornerNode100_80 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_82 {n : ℕ} (big : 17<n) : Win n 4 (1,4) (3,5) (1,1) := by
  exact checkMove (k:=3) big (1,4) (3,5) (1,1) (1,4) (3,1) [(0,0),(0,2),(1,0),(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_37 big),⟨(liftBudget (cornerNode100_21 big) (by decide : 2≤3)),⟨(cornerNode100_78 big),⟨(cornerNode100_81 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_83 {n : ℕ} (big : 17<n) : Win n 3 (1,4) (3,5) (1,2) := by
  exact checkMove (k:=2) big (1,4) (3,5) (1,2) (1,4) (3,1) [(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_21 big),True.intro⟩
theorem cornerNode100_84 {n : ℕ} (big : 17<n) : Win n 2 (1,3) (3,1) (0,0) := by
  exact checkMove (k:=1) big (1,3) (3,1) (0,0) (0,2) (3,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_32 big),True.intro⟩
theorem cornerNode100_85 {n : ℕ} (big : 17<n) : Win n 3 (1,3) (3,5) (1,0) := by
  exact checkMove (k:=2) big (1,3) (3,5) (1,0) (1,3) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_84 big),True.intro⟩
theorem cornerNode100_86 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (3,0) (0,2) := by
  exact checkMove (k:=0) big (2,2) (3,0) (0,2) (2,2) (0,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_87 {n : ℕ} (big : 17<n) : Win n 2 (1,3) (3,0) (0,1) := by
  exact checkMove (k:=1) big (1,3) (3,0) (0,1) (2,2) (3,0) [(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_86 big),True.intro⟩
theorem cornerNode100_88 {n : ℕ} (big : 17<n) : Win n 3 (1,3) (3,5) (1,1) := by
  exact checkMove (k:=2) big (1,3) (3,5) (1,1) (1,3) (3,0) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_87 big),True.intro⟩
theorem cornerNode100_89 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (3,5) (1,0) := by
  exact checkMove (k:=0) big (1,2) (3,5) (1,0) (1,2) (3,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_90 {n : ℕ} (big : 17<n) : Win n 2 (1,3) (3,5) (2,0) := by
  exact checkMove (k:=1) big (1,3) (3,5) (2,0) (1,2) (3,5) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_89 big),True.intro⟩
theorem cornerNode100_91 {n : ℕ} (big : 17<n) : Win n 4 (1,4) (3,5) (2,1) := by
  exact checkMove (k:=3) big (1,4) (3,5) (2,1) (1,3) (3,5) [(1,0),(1,1),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_85 big),⟨(cornerNode100_88 big),⟨(liftBudget (cornerNode100_90 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_92 {n : ℕ} (big : 17<n) : Win n 5 (0,5) (3,5) (2,2) := by
  exact checkMove (k:=4) big (0,5) (3,5) (2,2) (1,4) (3,5) [(1,1),(1,2),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_82 big),⟨(liftBudget (cornerNode100_83 big) (by decide : 3≤4)),⟨(cornerNode100_91 big),True.intro⟩⟩⟩
theorem cornerNode100_93 {n : ℕ} (big : 17<n) : Win n 6 (1,6) (3,5) (2,1) := by
  exact checkMove (k:=5) big (1,6) (3,5) (2,1) (0,5) (3,5) [(1,0),(1,1),(1,2),(2,0),(2,2)]
    (by decide) (by decide) ⟨(cornerNode100_60 big),⟨(cornerNode100_62 big),⟨(cornerNode100_63 big),⟨(cornerNode100_77 big),⟨(cornerNode100_92 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_94 {n : ℕ} (big : 17<n) : Win n 6 (1,6) (3,5) (2,3) := by
  exact checkMove (k:=5) big (1,6) (3,5) (2,3) (0,5) (3,5) [(1,2),(2,2)]
    (by decide) (by decide) ⟨(cornerNode100_63 big),⟨(cornerNode100_92 big),True.intro⟩⟩
theorem cornerNode100_95 {n : ℕ} (big : 17<n) : Win n 7 (1,6) (1,5) (2,2) := by
  exact checkMove (k:=6) big (1,6) (1,5) (2,2) (1,6) (3,5) [(1,1),(1,2),(2,1),(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_58 big),⟨(cornerNode100_59 big),⟨(cornerNode100_93 big),⟨(cornerNode100_94 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_96 {n : ℕ} (big : 17<n) : Win n 1 (2,4) (4,2) (0,4) := by
  exact checkMove (k:=0) big (2,4) (4,2) (0,4) (2,4) (0,2) []
    (by decide) (by decide) True.intro
theorem cornerNode100_97 {n : ℕ} (big : 17<n) : Win n 2 (1,5) (4,2) (0,3) := by
  exact checkMove (k:=1) big (1,5) (4,2) (0,3) (2,4) (4,2) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_96 big),True.intro⟩
theorem cornerNode100_98 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (4,2) (2,3) := by
  exact checkMove (k:=3) big (1,5) (4,2) (2,3) (1,5) (3,1) [(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_29 big),True.intro⟩
theorem cornerNode100_99 {n : ℕ} (big : 17<n) : Win n 5 (1,6) (4,2) (1,3) := by
  exact checkMove (k:=4) big (1,6) (4,2) (1,3) (1,5) (4,2) [(0,3),(2,3)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_97 big) (by decide : 2≤4)),⟨(cornerNode100_98 big),True.intro⟩⟩
theorem cornerNode100_100 {n : ℕ} (big : 17<n) : Win n 1 (2,5) (3,3) (0,5) := by
  simpa [Prod.swap] using (p1557 big)
theorem cornerNode100_101 {n : ℕ} (big : 17<n) : Win n 2 (1,6) (3,3) (0,4) := by
  exact checkMove (k:=1) big (1,6) (3,3) (0,4) (2,5) (3,3) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_100 big),True.intro⟩
theorem cornerNode100_102 {n : ℕ} (big : 17<n) : Win n 3 (1,6) (4,2) (1,4) := by
  exact checkMove (k:=2) big (1,6) (4,2) (1,4) (1,6) (3,3) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_101 big),True.intro⟩
theorem cornerNode100_103 {n : ℕ} (big : 17<n) : Win n 2 (2,5) (3,2) (0,3) := by
  exact checkMove (k:=1) big (2,5) (3,2) (0,3) (2,4) (3,2) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_52 big),True.intro⟩
theorem cornerNode100_104 {n : ℕ} (big : 17<n) : Win n 1 (2,5) (3,2) (0,4) := by
  exact checkMove (k:=0) big (2,5) (3,2) (0,4) (2,5) (0,2) []
    (by decide) (by decide) True.intro
theorem cornerNode100_105 {n : ℕ} (big : 17<n) : Win n 3 (2,5) (4,2) (1,3) := by
  exact checkMove (k:=2) big (2,5) (4,2) (1,3) (2,5) (3,2) [(0,3),(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_103 big),⟨(liftBudget (cornerNode100_104 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_106 {n : ℕ} (big : 17<n) : Win n 4 (2,6) (4,2) (2,3) := by
  exact checkMove (k:=3) big (2,6) (4,2) (2,3) (2,5) (4,2) [(1,3)]
    (by decide) (by decide) ⟨(cornerNode100_105 big),True.intro⟩
theorem cornerNode100_107 {n : ℕ} (big : 17<n) : Win n 5 (1,6) (4,2) (3,4) := by
  exact checkMove (k:=4) big (1,6) (4,2) (3,4) (2,6) (4,2) [(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_106 big),True.intro⟩
theorem cornerNode100_108 {n : ℕ} (big : 17<n) : Win n 6 (1,6) (1,5) (2,3) := by
  exact checkMove (k:=5) big (1,6) (1,5) (2,3) (1,6) (4,2) [(1,3),(1,4),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_99 big),⟨(liftBudget (cornerNode100_102 big) (by decide : 3≤5)),⟨(cornerNode100_107 big),True.intro⟩⟩⟩
theorem cornerNode100_109 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (5,1) (0,0) := by
  exact checkMove (k:=3) big (1,5) (5,1) (0,0) (0,4) (5,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_5 big),True.intro⟩
theorem cornerNode100_110 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (5,1) (2,0) := by
  exact checkMove (k:=3) big (1,5) (5,1) (2,0) (0,4) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_5 big),⟨(cornerNode100_7 big),True.intro⟩⟩
theorem cornerNode100_111 {n : ℕ} (big : 17<n) : Win n 5 (2,6) (5,1) (1,0) := by
  exact checkMove (k:=4) big (2,6) (5,1) (1,0) (1,5) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_109 big),⟨(cornerNode100_110 big),True.intro⟩⟩
theorem cornerNode100_112 {n : ℕ} (big : 17<n) : Win n 5 (2,6) (5,1) (3,0) := by
  exact checkMove (k:=4) big (2,6) (5,1) (3,0) (1,5) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_110 big),True.intro⟩
theorem cornerNode100_113 {n : ℕ} (big : 17<n) : Win n 6 (2,6) (1,5) (2,0) := by
  exact checkMove (k:=5) big (2,6) (1,5) (2,0) (2,6) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_111 big),⟨(cornerNode100_112 big),True.intro⟩⟩
theorem cornerNode100_114 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (3,1) (1,0) := by
  exact checkMove (k:=3) big (1,5) (3,1) (1,0) (0,4) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_14 big),True.intro⟩
theorem cornerNode100_115 {n : ℕ} (big : 17<n) : Win n 5 (2,6) (3,1) (0,0) := by
  exact checkMove (k:=4) big (2,6) (3,1) (0,0) (1,5) (3,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_114 big),True.intro⟩
theorem cornerNode100_116 {n : ℕ} (big : 17<n) : Win n 6 (2,6) (3,3) (1,0) := by
  exact checkMove (k:=5) big (2,6) (3,3) (1,0) (2,6) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_115 big),True.intro⟩
theorem cornerNode100_117 {n : ℕ} (big : 17<n) : Win n 4 (2,6) (3,1) (0,2) := by
  exact checkMove (k:=3) big (2,6) (3,1) (0,2) (2,5) (3,1) [(0,3),(1,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_19 big) (by decide : 2≤3)),⟨(cornerNode100_22 big),True.intro⟩⟩
theorem cornerNode100_118 {n : ℕ} (big : 17<n) : Win n 1 (2,6) (1,2) (0,5) := by
  simpa [Prod.swap] using (p1250 big)
theorem cornerNode100_119 {n : ℕ} (big : 17<n) : Win n 2 (2,6) (1,1) (0,4) := by
  exact checkMove (k:=1) big (2,6) (1,1) (0,4) (2,6) (1,2) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_118 big),True.intro⟩
theorem cornerNode100_120 {n : ℕ} (big : 17<n) : Win n 3 (2,6) (3,1) (0,3) := by
  exact checkMove (k:=2) big (2,6) (3,1) (0,3) (2,6) (1,1) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_119 big),True.intro⟩
theorem cornerNode100_121 {n : ℕ} (big : 17<n) : Win n 4 (2,6) (3,1) (2,3) := by
  exact checkMove (k:=3) big (2,6) (3,1) (2,3) (1,5) (3,1) [(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_29 big),True.intro⟩
theorem cornerNode100_122 {n : ℕ} (big : 17<n) : Win n 6 (2,6) (3,3) (1,2) := by
  exact checkMove (k:=5) big (2,6) (3,3) (1,2) (2,6) (3,1) [(0,2),(0,3),(2,3)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_117 big) (by decide : 4≤5)),⟨(liftBudget (cornerNode100_120 big) (by decide : 3≤5)),⟨(liftBudget (cornerNode100_121 big) (by decide : 4≤5)),True.intro⟩⟩⟩
theorem cornerNode100_123 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (3,1) (0,0) := by
  exact checkMove (k:=3) big (1,5) (3,1) (0,0) (0,4) (3,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_34 big),True.intro⟩
theorem cornerNode100_124 {n : ℕ} (big : 17<n) : Win n 5 (1,5) (3,3) (1,0) := by
  exact checkMove (k:=4) big (1,5) (3,3) (1,0) (1,5) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_123 big),True.intro⟩
theorem cornerNode100_125 {n : ℕ} (big : 17<n) : Win n 5 (1,5) (3,3) (2,1) := by
  exact checkMove (k:=4) big (1,5) (3,3) (2,1) (1,4) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_38 big),⟨(liftBudget (cornerNode100_39 big) (by decide : 3≤4)),⟨(cornerNode100_45 big),True.intro⟩⟩⟩
theorem cornerNode100_126 {n : ℕ} (big : 17<n) : Win n 6 (2,6) (3,3) (2,0) := by
  exact checkMove (k:=5) big (2,6) (3,3) (2,0) (1,5) (3,3) [(1,0),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_124 big),⟨(cornerNode100_125 big),True.intro⟩⟩
theorem cornerNode100_127 {n : ℕ} (big : 17<n) : Win n 7 (2,6) (1,5) (2,1) := by
  exact checkMove (k:=6) big (2,6) (1,5) (2,1) (2,6) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_116 big),⟨(cornerNode100_122 big),⟨(cornerNode100_126 big),True.intro⟩⟩⟩
theorem cornerNode100_128 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (3,1) (0,0) := by
  exact checkMove (k:=3) big (2,5) (3,1) (0,0) (1,4) (3,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_78 big),True.intro⟩
theorem cornerNode100_129 {n : ℕ} (big : 17<n) : Win n 5 (2,5) (3,3) (1,0) := by
  exact checkMove (k:=4) big (2,5) (3,3) (1,0) (2,5) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_128 big),True.intro⟩
theorem cornerNode100_130 {n : ℕ} (big : 17<n) : Win n 4 (1,4) (3,3) (0,1) := by
  exact checkMove (k:=3) big (1,4) (3,3) (0,1) (0,3) (3,3) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_40 big),True.intro⟩
theorem cornerNode100_131 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (1,3) (1,0) := by
  exact checkMove (k:=0) big (1,2) (1,3) (1,0) (1,2) (4,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_132 {n : ℕ} (big : 17<n) : Win n 2 (0,3) (1,3) (0,0) := by
  exact checkMove (k:=1) big (0,3) (1,3) (0,0) (1,2) (1,3) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_131 big),True.intro⟩
theorem cornerNode100_133 {n : ℕ} (big : 17<n) : Win n 3 (1,4) (1,3) (0,1) := by
  exact checkMove (k:=2) big (1,4) (1,3) (0,1) (0,3) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_132 big),True.intro⟩
theorem cornerNode100_134 {n : ℕ} (big : 17<n) : Win n 4 (1,4) (3,3) (0,2) := by
  exact checkMove (k:=3) big (1,4) (3,3) (0,2) (1,4) (1,3) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_133 big),True.intro⟩
theorem cornerNode100_135 {n : ℕ} (big : 17<n) : Win n 2 (0,3) (3,3) (2,0) := by
  exact checkMove (k:=1) big (0,3) (3,3) (2,0) (1,2) (3,3) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_42 big),True.intro⟩
theorem cornerNode100_136 {n : ℕ} (big : 17<n) : Win n 4 (1,4) (3,3) (2,1) := by
  exact checkMove (k:=3) big (1,4) (3,3) (2,1) (0,3) (3,3) [(1,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_40 big),⟨(liftBudget (cornerNode100_135 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_137 {n : ℕ} (big : 17<n) : Win n 5 (2,5) (3,3) (1,2) := by
  exact checkMove (k:=4) big (2,5) (3,3) (1,2) (1,4) (3,3) [(0,1),(0,2),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_130 big),⟨(cornerNode100_134 big),⟨(cornerNode100_136 big),True.intro⟩⟩⟩
theorem cornerNode100_138 {n : ℕ} (big : 17<n) : Win n 5 (2,5) (3,3) (2,0) := by
  exact checkMove (k:=4) big (2,5) (3,3) (2,0) (1,4) (3,3) [(1,0),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_38 big),⟨(cornerNode100_136 big),True.intro⟩⟩
theorem cornerNode100_139 {n : ℕ} (big : 17<n) : Win n 6 (2,5) (1,5) (2,1) := by
  exact checkMove (k:=5) big (2,5) (1,5) (2,1) (2,5) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_129 big),⟨(cornerNode100_137 big),⟨(cornerNode100_138 big),True.intro⟩⟩⟩
theorem cornerNode100_140 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (1,5) (2,3) := by
  exact checkMove (k:=3) big (2,5) (1,5) (2,3) (2,5) (4,2) [(1,3)]
    (by decide) (by decide) ⟨(cornerNode100_105 big),True.intro⟩
theorem cornerNode100_141 {n : ℕ} (big : 17<n) : Win n 1 (3,2) (0,1) (2,0) := by
  exact checkMove (k:=0) big (3,2) (0,1) (2,0) (3,2) (0,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_142 {n : ℕ} (big : 17<n) : Win n 1 (3,2) (0,1) (4,0) := by
  exact checkMove (k:=0) big (3,2) (0,1) (4,0) (3,2) (4,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_143 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (0,1) (3,0) := by
  exact checkMove (k:=1) big (4,3) (0,1) (3,0) (3,2) (0,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_141 big),⟨(cornerNode100_142 big),True.intro⟩⟩
theorem cornerNode100_144 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (1,2) (2,0) := by
  exact checkMove (k:=2) big (4,3) (1,2) (2,0) (4,3) (0,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_143 big),True.intro⟩
theorem cornerNode100_145 {n : ℕ} (big : 17<n) : Win n 1 (4,2) (6,7) (4,0) := by
  exact checkMove (k:=0) big (4,2) (6,7) (4,0) (4,2) (6,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_146 {n : ℕ} (big : 17<n) : Win n 2 (4,2) (1,2) (5,0) := by
  exact checkMove (k:=1) big (4,2) (1,2) (5,0) (4,2) (6,7) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_145 big),True.intro⟩
theorem cornerNode100_147 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (1,2) (4,0) := by
  exact checkMove (k:=2) big (4,3) (1,2) (4,0) (4,2) (1,2) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_146 big),True.intro⟩
theorem cornerNode100_149 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (2,1) (4,0) := by
  simpa [Prod.swap] using (p902 big)
theorem cornerNode100_150 {n : ℕ} (big : 17<n) : Win n 1 (5,2) (2,1) (4,0) := by
  simpa [Prod.swap] using (p903 big)
theorem cornerNode100_151 {n : ℕ} (big : 17<n) : Win n 1 (5,2) (2,1) (6,0) := by
  simpa [Prod.swap] using (p904 big)
theorem cornerNode100_152 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (2,1) (5,0) := by
  simpa [Prod.swap] using (p905 big)
theorem cornerNode100_153 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (1,2) (4,1) := by
  exact checkMove (k:=2) big (4,3) (1,2) (4,1) (4,3) (2,1) [(4,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_149 big),⟨(cornerNode100_152 big),True.intro⟩⟩
theorem cornerNode100_154 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (1,2) (3,1) := by
  exact checkMove (k:=3) big (3,4) (1,2) (3,1) (4,3) (1,2) [(2,0),(4,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_144 big),⟨(cornerNode100_147 big),⟨(cornerNode100_153 big),True.intro⟩⟩⟩
theorem cornerNode100_155 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (1,5) (2,0) := by
  exact checkMove (k:=4) big (3,4) (1,5) (2,0) (3,4) (1,2) [(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_154 big),True.intro⟩
theorem cornerNode100_156 {n : ℕ} (big : 17<n) : Win n 1 (3,2) (1,5) (3,0) := by
  exact checkMove (k:=0) big (3,2) (1,5) (3,0) (3,2) (1,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_157 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (1,5) (2,0) := by
  exact checkMove (k:=1) big (2,3) (1,5) (2,0) (3,2) (1,5) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_156 big),True.intro⟩
theorem cornerNode100_158 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (5,1) (2,0) := by
  exact checkMove (k:=1) big (2,3) (5,1) (2,0) (2,2) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_2 big),⟨(cornerNode100_3 big),True.intro⟩⟩
theorem cornerNode100_159 {n : ℕ} (big : 17<n) : Win n 4 (2,3) (1,5) (3,0) := by
  exact checkMove (k:=3) big (2,3) (1,5) (3,0) (2,3) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_158 big) (by decide : 2≤3)),True.intro⟩
theorem cornerNode100_160 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (5,1) (2,0) := by
  exact checkMove (k:=0) big (1,2) (5,1) (2,0) (1,2) (2,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_161 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (5,1) (3,0) := by
  exact checkMove (k:=1) big (2,3) (5,1) (3,0) (1,2) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_160 big),True.intro⟩
theorem cornerNode100_162 {n : ℕ} (big : 17<n) : Win n 4 (2,3) (1,5) (3,1) := by
  exact checkMove (k:=3) big (2,3) (1,5) (3,1) (2,3) (5,1) [(2,0),(3,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_158 big) (by decide : 2≤3)),⟨(liftBudget (cornerNode100_161 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_163 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (1,5) (2,1) := by
  exact checkMove (k:=4) big (3,4) (1,5) (2,1) (2,3) (1,5) [(2,0),(3,0),(3,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_157 big) (by decide : 2≤4)),⟨(cornerNode100_159 big),⟨(cornerNode100_162 big),True.intro⟩⟩⟩
theorem cornerNode100_164 {n : ℕ} (big : 17<n) : Win n 2 (3,4) (3,1) (0,2) := by
  exact checkMove (k:=1) big (3,4) (3,1) (0,2) (2,3) (3,1) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_20 big),True.intro⟩
theorem cornerNode100_165 {n : ℕ} (big : 17<n) : Win n 1 (2,3) (4,1) (0,3) := by
  exact checkMove (k:=0) big (2,3) (4,1) (0,3) (2,3) (0,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_166 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (3,1) (0,2) := by
  exact checkMove (k:=1) big (2,3) (3,1) (0,2) (2,3) (4,1) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_165 big),True.intro⟩
theorem cornerNode100_167 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (3,1) (0,3) := by
  exact checkMove (k:=2) big (3,4) (3,1) (0,3) (2,3) (3,1) [(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_166 big),True.intro⟩
theorem cornerNode100_168 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (3,3) (1,2) := by
  exact checkMove (k:=3) big (3,4) (3,3) (1,2) (3,4) (3,1) [(0,2),(0,3)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_164 big) (by decide : 2≤3)),⟨(cornerNode100_167 big),True.intro⟩⟩
theorem cornerNode100_169 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (3,4) (1,0) := by
  exact checkMove (k:=0) big (1,2) (3,4) (1,0) (1,2) (3,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_170 {n : ℕ} (big : 17<n) : Win n 2 (1,2) (3,3) (2,0) := by
  exact checkMove (k:=1) big (1,2) (3,3) (2,0) (1,2) (3,4) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_169 big),True.intro⟩
theorem cornerNode100_171 {n : ℕ} (big : 17<n) : Win n 3 (2,3) (3,3) (1,0) := by
  exact checkMove (k:=2) big (2,3) (3,3) (1,0) (1,2) (3,3) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_170 big),True.intro⟩
theorem cornerNode100_172 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (3,3) (2,0) := by
  exact checkMove (k:=1) big (2,3) (3,3) (2,0) (1,2) (3,3) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_42 big),True.intro⟩
theorem cornerNode100_173 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (3,3) (2,1) := by
  exact checkMove (k:=3) big (3,4) (3,3) (2,1) (2,3) (3,3) [(1,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_171 big),⟨(liftBudget (cornerNode100_172 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_174 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (1,5) (2,2) := by
  exact checkMove (k:=4) big (3,4) (1,5) (2,2) (3,4) (3,3) [(1,2),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_168 big),⟨(cornerNode100_173 big),True.intro⟩⟩
theorem cornerNode100_175 {n : ℕ} (big : 17<n) : Win n 1 (3,2) (1,1) (4,0) := by
  exact checkMove (k:=0) big (3,2) (1,1) (4,0) (3,2) (4,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_176 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (1,1) (3,0) := by
  exact checkMove (k:=1) big (4,3) (1,1) (3,0) (3,2) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_175 big),True.intro⟩
theorem cornerNode100_177 {n : ℕ} (big : 17<n) : Win n 1 (5,2) (1,1) (4,0) := by
  exact checkMove (k:=0) big (5,2) (1,1) (4,0) (5,2) (2,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_178 {n : ℕ} (big : 17<n) : Win n 1 (5,2) (1,1) (6,0) := by
  exact checkMove (k:=0) big (5,2) (1,1) (6,0) (5,2) (6,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_179 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (1,1) (5,0) := by
  exact checkMove (k:=1) big (4,3) (1,1) (5,0) (5,2) (1,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_177 big),⟨(cornerNode100_178 big),True.intro⟩⟩
theorem cornerNode100_180 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (1,1) (4,0) := by
  exact checkMove (k:=2) big (3,4) (1,1) (4,0) (4,3) (1,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_176 big),⟨(cornerNode100_179 big),True.intro⟩⟩
theorem cornerNode100_181 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (1,5) (3,0) := by
  exact checkMove (k:=4) big (3,4) (1,5) (3,0) (3,4) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_180 big) (by decide : 3≤4)),True.intro⟩
theorem cornerNode100_182 {n : ℕ} (big : 17<n) : Win n 1 (5,2) (3,3) (5,0) := by
  simpa [Prod.swap] using (p370 big)
theorem cornerNode100_183 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (3,3) (4,0) := by
  exact checkMove (k:=1) big (4,3) (3,3) (4,0) (5,2) (3,3) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_182 big),True.intro⟩
theorem cornerNode100_184 {n : ℕ} (big : 17<n) : Win n 1 (5,2) (3,4) (5,0) := by
  exact checkMove (k:=0) big (5,2) (3,4) (5,0) (5,2) (3,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_185 {n : ℕ} (big : 17<n) : Win n 2 (5,2) (3,3) (4,0) := by
  exact checkMove (k:=1) big (5,2) (3,3) (4,0) (5,2) (3,4) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_184 big),True.intro⟩
theorem cornerNode100_186 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (3,3) (5,0) := by
  exact checkMove (k:=2) big (4,3) (3,3) (5,0) (5,2) (3,3) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_185 big),True.intro⟩
theorem cornerNode100_187 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (3,3) (4,1) := by
  exact checkMove (k:=3) big (3,4) (3,3) (4,1) (4,3) (3,3) [(4,0),(5,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_183 big) (by decide : 2≤3)),⟨(cornerNode100_186 big),True.intro⟩⟩
theorem cornerNode100_188 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (1,5) (3,2) := by
  exact checkMove (k:=4) big (3,4) (1,5) (3,2) (3,4) (3,3) [(2,1),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_173 big),⟨(cornerNode100_187 big),True.intro⟩⟩
theorem cornerNode100_189 {n : ℕ} (big : 17<n) : Win n 1 (4,2) (1,1) (3,0) := by
  simpa [Prod.swap] using (p958 big)
theorem cornerNode100_190 {n : ℕ} (big : 17<n) : Win n 1 (4,2) (1,1) (5,0) := by
  simpa [Prod.swap] using (p959 big)
theorem cornerNode100_191 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (1,1) (4,0) := by
  exact checkMove (k:=1) big (3,3) (1,1) (4,0) (4,2) (1,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_189 big),⟨(cornerNode100_190 big),True.intro⟩⟩
theorem cornerNode100_192 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (1,1) (3,0) := by
  exact checkMove (k:=3) big (3,4) (1,1) (3,0) (3,3) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_191 big) (by decide : 2≤3)),True.intro⟩
theorem cornerNode100_193 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (7,1) (4,0) := by
  exact checkMove (k:=2) big (3,4) (7,1) (4,0) (2,3) (7,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_71 big),⟨(cornerNode100_74 big),True.intro⟩⟩
theorem cornerNode100_194 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (1,1) (5,0) := by
  exact checkMove (k:=3) big (3,4) (1,1) (5,0) (3,4) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_193 big),True.intro⟩
theorem cornerNode100_195 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (1,5) (4,0) := by
  exact checkMove (k:=4) big (3,4) (1,5) (4,0) (3,4) (1,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_192 big),⟨(cornerNode100_194 big),True.intro⟩⟩
theorem cornerNode100_196 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (1,1) (4,0) := by
  simpa [Prod.swap] using (swapWin (p1009 big))
theorem cornerNode100_197 {n : ℕ} (big : 17<n) : Win n 4 (4,3) (1,5) (3,0) := by
  exact checkMove (k:=3) big (4,3) (1,5) (3,0) (4,3) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_196 big) (by decide : 2≤3)),True.intro⟩
theorem cornerNode100_198 {n : ℕ} (big : 17<n) : Win n 4 (4,3) (1,5) (3,1) := by
  exact checkMove (k:=3) big (4,3) (1,5) (3,1) (4,3) (1,1) [(3,0),(4,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_176 big) (by decide : 2≤3)),⟨(liftBudget (cornerNode100_196 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_199 {n : ℕ} (big : 17<n) : Win n 1 (4,2) (1,5) (3,0) := by
  exact checkMove (k:=0) big (4,2) (1,5) (3,0) (4,2) (1,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_200 {n : ℕ} (big : 17<n) : Win n 1 (4,2) (6,5) (4,0) := by
  simpa [Prod.swap] using (p924 big)
theorem cornerNode100_201 {n : ℕ} (big : 17<n) : Win n 2 (4,2) (1,5) (5,0) := by
  exact checkMove (k:=1) big (4,2) (1,5) (5,0) (4,2) (6,5) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_200 big),True.intro⟩
theorem cornerNode100_202 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (1,5) (4,0) := by
  exact checkMove (k:=2) big (4,3) (1,5) (4,0) (4,2) (1,5) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_199 big) (by decide : 1≤2)),⟨(cornerNode100_201 big),True.intro⟩⟩
theorem cornerNode100_203 {n : ℕ} (big : 17<n) : Win n 2 (5,2) (1,5) (4,0) := by
  exact checkMove (k:=1) big (5,2) (1,5) (4,0) (5,2) (3,3) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_182 big),True.intro⟩
theorem cornerNode100_204 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (1,5) (5,0) := by
  exact checkMove (k:=2) big (4,3) (1,5) (5,0) (5,2) (1,5) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_203 big),True.intro⟩
theorem cornerNode100_205 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (1,5) (4,1) := by
  exact checkMove (k:=4) big (3,4) (1,5) (4,1) (4,3) (1,5) [(3,0),(3,1),(4,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_197 big),⟨(cornerNode100_198 big),⟨(liftBudget (cornerNode100_202 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_204 big) (by decide : 3≤4)),True.intro⟩⟩⟩⟩
theorem cornerNode100_206 {n : ℕ} (big : 17<n) : Win n 6 (2,5) (1,5) (3,1) := by
  exact checkMove (k:=5) big (2,5) (1,5) (3,1) (3,4) (1,5) [(2,0),(2,1),(2,2),(3,0),(3,2),(4,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_155 big),⟨(cornerNode100_163 big),⟨(cornerNode100_174 big),⟨(cornerNode100_181 big),⟨(cornerNode100_188 big),⟨(cornerNode100_195 big),⟨(cornerNode100_205 big),True.intro⟩⟩⟩⟩⟩⟩⟩
theorem cornerNode100_207 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (5,1) (0,0) := by
  exact checkMove (k:=0) big (1,2) (5,1) (0,0) (1,2) (0,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_208 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (5,1) (1,0) := by
  exact checkMove (k:=1) big (2,3) (5,1) (1,0) (1,2) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_207 big),⟨(cornerNode100_160 big),True.intro⟩⟩
theorem cornerNode100_209 {n : ℕ} (big : 17<n) : Win n 3 (2,3) (3,3) (2,1) := by
  exact checkMove (k:=2) big (2,3) (3,3) (2,1) (2,3) (5,1) [(1,0),(2,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_208 big),⟨(cornerNode100_158 big),⟨(cornerNode100_161 big),True.intro⟩⟩⟩
theorem cornerNode100_210 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (3,3) (2,0) := by
  exact checkMove (k:=3) big (3,4) (3,3) (2,0) (2,3) (3,3) [(1,0),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_171 big),⟨(cornerNode100_209 big),True.intro⟩⟩
theorem cornerNode100_211 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (3,3) (4,1) := by
  exact checkMove (k:=2) big (4,3) (3,3) (4,1) (4,3) (1,1) [(3,0),(4,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_176 big),⟨(cornerNode100_196 big),⟨(cornerNode100_179 big),True.intro⟩⟩⟩
theorem cornerNode100_212 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (3,3) (4,0) := by
  exact checkMove (k:=3) big (3,4) (3,3) (4,0) (4,3) (3,3) [(4,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_211 big),⟨(cornerNode100_186 big),True.intro⟩⟩
theorem cornerNode100_213 {n : ℕ} (big : 17<n) : Win n 5 (3,4) (1,5) (3,1) := by
  exact checkMove (k:=4) big (3,4) (1,5) (3,1) (3,4) (3,3) [(2,0),(2,1),(4,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_210 big),⟨(cornerNode100_173 big),⟨(cornerNode100_212 big),⟨(cornerNode100_187 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_214 {n : ℕ} (big : 17<n) : Win n 6 (2,5) (1,5) (3,2) := by
  exact checkMove (k:=5) big (2,5) (1,5) (3,2) (3,4) (1,5) [(2,1),(2,2),(3,1),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_163 big),⟨(cornerNode100_174 big),⟨(cornerNode100_213 big),⟨(cornerNode100_205 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_215 {n : ℕ} (big : 17<n) : Win n 7 (2,6) (1,5) (2,2) := by
  exact checkMove (k:=6) big (2,6) (1,5) (2,2) (2,5) (1,5) [(2,1),(2,3),(3,1),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_139 big),⟨(liftBudget (cornerNode100_140 big) (by decide : 4≤6)),⟨(cornerNode100_206 big),⟨(cornerNode100_214 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_216 {n : ℕ} (big : 17<n) : Win n 5 (2,6) (4,2) (1,3) := by
  exact checkMove (k:=4) big (2,6) (4,2) (1,3) (1,5) (4,2) [(0,3),(2,3)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_97 big) (by decide : 2≤4)),⟨(cornerNode100_98 big),True.intro⟩⟩
theorem cornerNode100_217 {n : ℕ} (big : 17<n) : Win n 2 (2,6) (3,3) (0,4) := by
  exact checkMove (k:=1) big (2,6) (3,3) (0,4) (2,5) (3,3) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_100 big),True.intro⟩
theorem cornerNode100_218 {n : ℕ} (big : 17<n) : Win n 1 (2,6) (3,3) (0,5) := by
  exact checkMove (k:=0) big (2,6) (3,3) (0,5) (2,6) (0,3) []
    (by decide) (by decide) True.intro
theorem cornerNode100_219 {n : ℕ} (big : 17<n) : Win n 3 (2,6) (4,2) (1,4) := by
  exact checkMove (k:=2) big (2,6) (4,2) (1,4) (2,6) (3,3) [(0,4),(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_217 big),⟨(liftBudget (cornerNode100_218 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_220 {n : ℕ} (big : 17<n) : Win n 4 (3,6) (4,2) (2,3) := by
  exact checkMove (k:=3) big (3,6) (4,2) (2,3) (2,5) (4,2) [(1,3)]
    (by decide) (by decide) ⟨(cornerNode100_105 big),True.intro⟩
theorem cornerNode100_221 {n : ℕ} (big : 17<n) : Win n 5 (2,6) (4,2) (3,4) := by
  exact checkMove (k:=4) big (2,6) (4,2) (3,4) (3,6) (4,2) [(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_220 big),True.intro⟩
theorem cornerNode100_222 {n : ℕ} (big : 17<n) : Win n 6 (2,6) (1,5) (2,3) := by
  exact checkMove (k:=5) big (2,6) (1,5) (2,3) (2,6) (4,2) [(1,3),(1,4),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_216 big),⟨(liftBudget (cornerNode100_219 big) (by decide : 3≤5)),⟨(cornerNode100_221 big),True.intro⟩⟩⟩
theorem cornerNode100_223 {n : ℕ} (big : 17<n) : Win n 3 (1,4) (5,1) (1,0) := by
  exact checkMove (k:=2) big (1,4) (5,1) (1,0) (1,3) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1 big),⟨(cornerNode100_4 big),True.intro⟩⟩
theorem cornerNode100_224 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (5,1) (0,0) := by
  exact checkMove (k:=3) big (2,5) (5,1) (0,0) (1,4) (5,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_223 big),True.intro⟩
theorem cornerNode100_225 {n : ℕ} (big : 17<n) : Win n 3 (1,4) (5,1) (3,0) := by
  exact checkMove (k:=2) big (1,4) (5,1) (3,0) (1,3) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_4 big),True.intro⟩
theorem cornerNode100_226 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (5,1) (2,0) := by
  exact checkMove (k:=3) big (2,5) (5,1) (2,0) (1,4) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_223 big),⟨(cornerNode100_225 big),True.intro⟩⟩
theorem cornerNode100_227 {n : ℕ} (big : 17<n) : Win n 5 (3,6) (5,1) (1,0) := by
  exact checkMove (k:=4) big (3,6) (5,1) (1,0) (2,5) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_224 big),⟨(cornerNode100_226 big),True.intro⟩⟩
theorem cornerNode100_228 {n : ℕ} (big : 17<n) : Win n 5 (3,6) (5,1) (3,0) := by
  exact checkMove (k:=4) big (3,6) (5,1) (3,0) (2,5) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_226 big),True.intro⟩
theorem cornerNode100_229 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (1,5) (2,0) := by
  exact checkMove (k:=5) big (3,6) (1,5) (2,0) (3,6) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_227 big),⟨(cornerNode100_228 big),True.intro⟩⟩
theorem cornerNode100_230 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (3,1) (1,0) := by
  exact checkMove (k:=3) big (2,5) (3,1) (1,0) (1,4) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_37 big),True.intro⟩
theorem cornerNode100_231 {n : ℕ} (big : 17<n) : Win n 5 (3,6) (3,1) (0,0) := by
  exact checkMove (k:=4) big (3,6) (3,1) (0,0) (2,5) (3,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_230 big),True.intro⟩
theorem cornerNode100_232 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (3,3) (1,0) := by
  exact checkMove (k:=5) big (3,6) (3,3) (1,0) (3,6) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_231 big),True.intro⟩
theorem cornerNode100_233 {n : ℕ} (big : 17<n) : Win n 4 (3,6) (3,1) (0,2) := by
  exact checkMove (k:=3) big (3,6) (3,1) (0,2) (2,5) (3,1) [(0,3),(1,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_19 big) (by decide : 2≤3)),⟨(cornerNode100_22 big),True.intro⟩⟩
theorem cornerNode100_234 {n : ℕ} (big : 17<n) : Win n 1 (2,5) (1,2) (0,4) := by
  simpa [Prod.swap] using (p1286 big)
theorem cornerNode100_235 {n : ℕ} (big : 17<n) : Win n 1 (2,5) (1,2) (0,6) := by
  simpa [Prod.swap] using (p1287 big)
theorem cornerNode100_236 {n : ℕ} (big : 17<n) : Win n 2 (3,6) (1,2) (0,5) := by
  simpa [Prod.swap] using (p1621 big)
theorem cornerNode100_237 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (1,1) (0,4) := by
  exact checkMove (k:=2) big (3,6) (1,1) (0,4) (3,6) (1,2) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_236 big),True.intro⟩
theorem cornerNode100_238 {n : ℕ} (big : 17<n) : Win n 4 (3,6) (3,1) (0,3) := by
  exact checkMove (k:=3) big (3,6) (3,1) (0,3) (3,6) (1,1) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_237 big),True.intro⟩
theorem cornerNode100_239 {n : ℕ} (big : 17<n) : Win n 4 (3,6) (3,1) (2,3) := by
  exact checkMove (k:=3) big (3,6) (3,1) (2,3) (2,5) (3,1) [(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_22 big),True.intro⟩
theorem cornerNode100_240 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (3,3) (1,2) := by
  exact checkMove (k:=5) big (3,6) (3,3) (1,2) (3,6) (3,1) [(0,2),(0,3),(2,3)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_233 big) (by decide : 4≤5)),⟨(liftBudget (cornerNode100_238 big) (by decide : 4≤5)),⟨(liftBudget (cornerNode100_239 big) (by decide : 4≤5)),True.intro⟩⟩⟩

#print axioms cornerNode100_240
end OMA.S_oeis_a225551.SolUpper100
