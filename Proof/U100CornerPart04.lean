import SolRing
import U100CornerPart00
import U100CornerPart01
import U100CornerPart02
import U100CornerPart03
import U100Track

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolHandoff.RingCert
set_option maxHeartbeats 3000000
set_option linter.unnecessarySeqFocus false

theorem cornerNode100_984 {n : ℕ} (big : 17<n) : Win n 1 (2,5) (3,7) (0,5) := by
  simpa [Prod.swap] using (p1196 big)
theorem cornerNode100_985 {n : ℕ} (big : 17<n) : Win n 2 (2,5) (3,1) (0,6) := by
  exact checkMove (k:=1) big (2,5) (3,1) (0,6) (2,5) (3,7) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_984 big),True.intro⟩
theorem cornerNode100_986 {n : ℕ} (big : 17<n) : Win n 3 (3,5) (3,1) (0,5) := by
  exact checkMove (k:=2) big (3,5) (3,1) (0,5) (2,5) (3,1) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_985 big),True.intro⟩
theorem cornerNode100_988 {n : ℕ} (big : 17<n) : Win n 2 (3,5) (1,3) (0,5) := by
  simpa [Prod.swap] using (p1304 big)
theorem cornerNode100_989 {n : ℕ} (big : 17<n) : Win n 3 (3,5) (3,1) (1,5) := by
  exact checkMove (k:=2) big (3,5) (3,1) (1,5) (3,5) (1,3) [(0,5),(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_988 big),⟨(cornerNode100_968 big),True.intro⟩⟩
theorem cornerNode100_990 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (3,1) (1,4) := by
  exact checkMove (k:=4) big (4,6) (3,1) (1,4) (3,5) (3,1) [(0,3),(0,5),(1,5),(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_275 big),⟨(liftBudget (cornerNode100_986 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_989 big) (by decide : 3≤4)),⟨(cornerNode100_982 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_991 {n : ℕ} (big : 17<n) : Win n 2 (3,6) (1,3) (0,5) := by
  simpa [Prod.swap] using (p1638 big)
theorem cornerNode100_992 {n : ℕ} (big : 17<n) : Win n 2 (3,6) (1,3) (0,6) := by
  simpa [Prod.swap] using (p1189 big)
theorem cornerNode100_993 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (3,1) (1,5) := by
  exact checkMove (k:=2) big (3,6) (3,1) (1,5) (3,6) (1,3) [(0,5),(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_991 big),⟨(cornerNode100_992 big),True.intro⟩⟩
theorem cornerNode100_994 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (3,1) (2,4) := by
  exact checkMove (k:=4) big (4,6) (3,1) (2,4) (3,6) (3,1) [(1,4),(1,5),(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_925 big),⟨(liftBudget (cornerNode100_993 big) (by decide : 3≤4)),⟨(cornerNode100_239 big),True.intro⟩⟩⟩
theorem cornerNode100_995 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (5,1) (2,3) := by
  exact checkMove (k:=6) big (4,6) (5,1) (2,3) (4,6) (3,1) [(1,2),(1,4),(2,4)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_983 big) (by decide : 5≤6)),⟨(liftBudget (cornerNode100_990 big) (by decide : 5≤6)),⟨(liftBudget (cornerNode100_994 big) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem cornerNode100_996 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (5,1) (4,3) := by
  exact checkMove (k:=6) big (4,6) (5,1) (4,3) (3,5) (5,1) [(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_880 big),True.intro⟩
theorem cornerNode100_997 {n : ℕ} (big : 17<n) : Win n 8 (4,6) (1,5) (3,2) := by
  exact checkMove (k:=7) big (4,6) (1,5) (3,2) (4,6) (5,1) [(2,2),(2,3),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_979 big),⟨(cornerNode100_995 big),⟨(cornerNode100_996 big),True.intro⟩⟩⟩
theorem cornerNode100_998 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (4,2) (2,3) := by
  exact checkMove (k:=4) big (4,6) (4,2) (2,3) (3,5) (4,2) [(1,3),(1,4)]
    (by decide) (by decide) ⟨(cornerNode100_300 big),⟨(liftBudget (cornerNode100_304 big) (by decide : 3≤4)),True.intro⟩⟩
theorem cornerNode100_999 {n : ℕ} (big : 17<n) : Win n 1 (2,5) (4,4) (0,6) := by
  exact checkMove (k:=0) big (2,5) (4,4) (0,6) (2,5) (0,8) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1000 {n : ℕ} (big : 17<n) : Win n 2 (3,6) (4,4) (0,5) := by
  exact checkMove (k:=1) big (3,6) (4,4) (0,5) (2,5) (4,4) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_999 big),True.intro⟩
theorem cornerNode100_1001 {n : ℕ} (big : 17<n) : Win n 1 (2,7) (1,4) (0,6) := by
  simpa [Prod.swap] using (p1209 big)
theorem cornerNode100_1002 {n : ℕ} (big : 17<n) : Win n 1 (2,7) (1,4) (0,8) := by
  simpa [Prod.swap] using (p1210 big)
theorem cornerNode100_1003 {n : ℕ} (big : 17<n) : Win n 2 (3,6) (1,4) (0,7) := by
  simpa [Prod.swap] using (p1592 big)
theorem cornerNode100_1004 {n : ℕ} (big : 17<n) : Win n 4 (3,6) (4,4) (0,6) := by
  exact checkMove (k:=3) big (3,6) (4,4) (0,6) (3,6) (1,4) [(0,7)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1003 big) (by decide : 2≤3)),True.intro⟩
theorem cornerNode100_1006 {n : ℕ} (big : 17<n) : Win n 2 (3,6) (1,4) (0,6) := by
  simpa [Prod.swap] using (p1591 big)
theorem cornerNode100_1007 {n : ℕ} (big : 17<n) : Win n 4 (3,6) (4,4) (1,6) := by
  exact checkMove (k:=3) big (3,6) (4,4) (1,6) (3,6) (1,4) [(0,6),(0,7)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1006 big) (by decide : 2≤3)),⟨(liftBudget (cornerNode100_1003 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_1008 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (4,4) (1,5) := by
  exact checkMove (k:=4) big (4,6) (4,4) (1,5) (3,6) (4,4) [(0,5),(0,6),(1,6)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1000 big) (by decide : 2≤4)),⟨(cornerNode100_1004 big),⟨(cornerNode100_1007 big),True.intro⟩⟩⟩
theorem cornerNode100_1009 {n : ℕ} (big : 17<n) : Win n 1 (2,7) (4,4) (0,6) := by
  exact checkMove (k:=0) big (2,7) (4,4) (0,6) (2,7) (0,4) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1010 {n : ℕ} (big : 17<n) : Win n 2 (3,6) (4,4) (0,7) := by
  exact checkMove (k:=1) big (3,6) (4,4) (0,7) (2,7) (4,4) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1009 big),True.intro⟩
theorem cornerNode100_1011 {n : ℕ} (big : 17<n) : Win n 1 (2,6) (3,4) (0,6) := by
  simpa [Prod.swap] using (swapWin (p1095 big))
theorem cornerNode100_1012 {n : ℕ} (big : 17<n) : Win n 2 (3,6) (3,4) (0,5) := by
  exact checkMove (k:=1) big (3,6) (3,4) (0,5) (2,6) (3,4) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1011 big),True.intro⟩
theorem cornerNode100_1014 {n : ℕ} (big : 17<n) : Win n 2 (2,6) (3,4) (0,5) := by
  simpa [Prod.swap] using (p1276 big)
theorem cornerNode100_1015 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (3,4) (0,6) := by
  exact checkMove (k:=2) big (3,6) (3,4) (0,6) (2,6) (3,4) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_1014 big),True.intro⟩
theorem cornerNode100_1016 {n : ℕ} (big : 17<n) : Win n 4 (3,6) (4,4) (1,5) := by
  exact checkMove (k:=3) big (3,6) (4,4) (1,5) (3,6) (3,4) [(0,5),(0,6)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1012 big) (by decide : 2≤3)),⟨(cornerNode100_1015 big),True.intro⟩⟩
theorem cornerNode100_1017 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (4,4) (1,6) := by
  exact checkMove (k:=4) big (4,6) (4,4) (1,6) (3,6) (4,4) [(0,5),(0,6),(0,7),(1,5)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1000 big) (by decide : 2≤4)),⟨(cornerNode100_1004 big),⟨(liftBudget (cornerNode100_1010 big) (by decide : 2≤4)),⟨(cornerNode100_1016 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1018 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (4,2) (2,5) := by
  exact checkMove (k:=5) big (4,6) (4,2) (2,5) (4,6) (4,4) [(1,5),(1,6)]
    (by decide) (by decide) ⟨(cornerNode100_1008 big),⟨(cornerNode100_1017 big),True.intro⟩⟩
theorem cornerNode100_1019 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (1,5) (3,4) := by
  exact checkMove (k:=6) big (4,6) (1,5) (3,4) (4,6) (4,2) [(2,3),(2,5)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_998 big) (by decide : 5≤6)),⟨(cornerNode100_1018 big),True.intro⟩⟩
theorem cornerNode100_1020 {n : ℕ} (big : 17<n) : Win n 5 (5,6) (1,1) (4,0) := by
  exact checkMove (k:=4) big (5,6) (1,1) (4,0) (4,5) (1,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_884 big),⟨(cornerNode100_885 big),True.intro⟩⟩
theorem cornerNode100_1021 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (1,5) (3,0) := by
  exact checkMove (k:=5) big (5,6) (1,5) (3,0) (5,6) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1020 big),True.intro⟩
theorem cornerNode100_1022 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (0,1) (3,0) := by
  exact checkMove (k:=5) big (5,6) (0,1) (3,0) (5,6) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1020 big),True.intro⟩
theorem cornerNode100_1023 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (1,2) (2,0) := by
  exact checkMove (k:=6) big (5,6) (1,2) (2,0) (5,6) (0,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1022 big),True.intro⟩
theorem cornerNode100_1024 {n : ℕ} (big : 17<n) : Win n 5 (5,6) (2,1) (5,0) := by
  exact checkMove (k:=4) big (5,6) (2,1) (5,0) (5,5) (2,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_935 big),⟨(cornerNode100_936 big),True.intro⟩⟩
theorem cornerNode100_1025 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (1,2) (4,0) := by
  exact checkMove (k:=6) big (5,6) (1,2) (4,0) (5,6) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1024 big) (by decide : 5≤6)),True.intro⟩
theorem cornerNode100_1026 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (1,2) (4,1) := by
  exact checkMove (k:=6) big (5,6) (1,2) (4,1) (4,5) (1,2) [(3,1),(4,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_899 big),⟨(cornerNode100_901 big),⟨(cornerNode100_910 big),⟨(cornerNode100_911 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1027 {n : ℕ} (big : 17<n) : Win n 8 (5,6) (1,5) (3,1) := by
  exact checkMove (k:=7) big (5,6) (1,5) (3,1) (5,6) (1,2) [(2,0),(4,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_1023 big),⟨(cornerNode100_1025 big),⟨(cornerNode100_1026 big),True.intro⟩⟩⟩
theorem cornerNode100_1028 {n : ℕ} (big : 17<n) : Win n 1 (2,3) (1,0) (0,2) := by
  exact checkMove (k:=0) big (2,3) (1,0) (0,2) (2,3) (0,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1029 {n : ℕ} (big : 17<n) : Win n 1 (2,3) (1,0) (0,4) := by
  exact checkMove (k:=0) big (2,3) (1,0) (0,4) (2,3) (1,4) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1030 {n : ℕ} (big : 17<n) : Win n 2 (3,4) (1,0) (0,3) := by
  exact checkMove (k:=1) big (3,4) (1,0) (0,3) (2,3) (1,0) [(0,2),(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_1028 big),⟨(cornerNode100_1029 big),True.intro⟩⟩
theorem cornerNode100_1031 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (2,1) (0,2) := by
  exact checkMove (k:=2) big (3,4) (2,1) (0,2) (3,4) (1,0) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_1030 big),True.intro⟩
theorem cornerNode100_1032 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (2,1) (0,4) := by
  exact checkMove (k:=2) big (3,4) (2,1) (0,4) (2,4) (2,1) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_959 big),True.intro⟩
theorem cornerNode100_1033 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (2,1) (1,4) := by
  exact checkMove (k:=2) big (3,4) (2,1) (1,4) (3,4) (1,2) [(0,4),(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_363 big),⟨(cornerNode100_361 big),True.intro⟩⟩
theorem cornerNode100_1034 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (2,1) (1,3) := by
  exact checkMove (k:=3) big (4,5) (2,1) (1,3) (3,4) (2,1) [(0,2),(0,4),(1,4)]
    (by decide) (by decide) ⟨(cornerNode100_1031 big),⟨(cornerNode100_1032 big),⟨(cornerNode100_1033 big),True.intro⟩⟩⟩
theorem cornerNode100_1035 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (3,1) (0,2) := by
  exact checkMove (k:=4) big (4,5) (3,1) (0,2) (4,5) (2,1) [(1,3)]
    (by decide) (by decide) ⟨(cornerNode100_1034 big),True.intro⟩
theorem cornerNode100_1036 {n : ℕ} (big : 17<n) : Win n 3 (4,5) (1,2) (0,5) := by
  simpa [Prod.swap] using (p1253 big)
theorem cornerNode100_1037 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (1,1) (0,4) := by
  exact checkMove (k:=3) big (4,5) (1,1) (0,4) (4,5) (1,2) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_1036 big),True.intro⟩
theorem cornerNode100_1038 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (3,1) (0,3) := by
  exact checkMove (k:=4) big (4,5) (3,1) (0,3) (4,5) (1,1) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_1037 big),True.intro⟩
theorem cornerNode100_1039 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (3,1) (2,3) := by
  exact checkMove (k:=4) big (4,5) (3,1) (2,3) (3,5) (3,1) [(1,2),(1,4)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_276 big) (by decide : 3≤4)),⟨(cornerNode100_949 big),True.intro⟩⟩
theorem cornerNode100_1040 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (5,1) (1,2) := by
  exact checkMove (k:=5) big (4,5) (5,1) (1,2) (4,5) (3,1) [(0,2),(0,3),(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_1035 big),⟨(cornerNode100_1038 big),⟨(cornerNode100_1039 big),True.intro⟩⟩⟩
theorem cornerNode100_1041 {n : ℕ} (big : 17<n) : Win n 1 (2,3) (1,1) (0,4) := by
  exact checkMove (k:=0) big (2,3) (1,1) (0,4) (2,3) (1,4) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1042 {n : ℕ} (big : 17<n) : Win n 2 (3,4) (1,1) (0,3) := by
  exact checkMove (k:=1) big (3,4) (1,1) (0,3) (2,3) (1,1) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_1041 big),True.intro⟩
theorem cornerNode100_1043 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (1,1) (0,4) := by
  simpa [Prod.swap] using (liftBudget (p1009 big) (by decide : 2≤3))
theorem cornerNode100_1044 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (2,1) (1,3) := by
  exact checkMove (k:=3) big (3,4) (2,1) (1,3) (3,4) (1,1) [(0,3),(0,4)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1042 big) (by decide : 2≤3)),⟨(cornerNode100_1043 big),True.intro⟩⟩
theorem cornerNode100_1045 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (2,1) (0,2) := by
  exact checkMove (k:=4) big (4,5) (2,1) (0,2) (3,4) (2,1) [(1,3)]
    (by decide) (by decide) ⟨(cornerNode100_1044 big),True.intro⟩
theorem cornerNode100_1046 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (2,1) (0,4) := by
  exact checkMove (k:=3) big (4,5) (2,1) (0,4) (4,5) (1,2) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_1036 big),True.intro⟩
theorem cornerNode100_1049 {n : ℕ} (big : 17<n) : Win n 2 (3,4) (1,6) (0,3) := by
  simpa [Prod.swap] using (swapWin (p124 big))
theorem cornerNode100_1050 {n : ℕ} (big : 17<n) : Win n 1 (2,3) (1,6) (0,3) := by
  exact checkMove (k:=0) big (2,3) (1,6) (0,3) (2,3) (0,5) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1051 {n : ℕ} (big : 17<n) : Win n 2 (3,4) (1,6) (0,4) := by
  exact checkMove (k:=1) big (3,4) (1,6) (0,4) (2,3) (1,6) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_1050 big),True.intro⟩
theorem cornerNode100_1052 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (2,6) (1,4) := by
  exact checkMove (k:=2) big (3,4) (2,6) (1,4) (3,4) (1,6) [(0,3),(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_1049 big),⟨(cornerNode100_1051 big),True.intro⟩⟩
theorem cornerNode100_1053 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (2,1) (0,5) := by
  exact checkMove (k:=3) big (3,4) (2,1) (0,5) (3,4) (2,6) [(1,4)]
    (by decide) (by decide) ⟨(cornerNode100_1052 big),True.intro⟩
theorem cornerNode100_1055 {n : ℕ} (big : 17<n) : Win n 2 (2,4) (2,7) (0,3) := by
  simpa [Prod.swap] using (p1034 big)
theorem cornerNode100_1056 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (2,7) (0,4) := by
  exact checkMove (k:=2) big (3,4) (2,7) (0,4) (2,4) (2,7) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_1055 big),True.intro⟩
theorem cornerNode100_1057 {n : ℕ} (big : 17<n) : Win n 2 (3,4) (1,8) (0,5) := by
  exact checkMove (k:=1) big (3,4) (1,8) (0,5) (2,5) (1,8) [(0,4),(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_970 big),⟨(cornerNode100_971 big),True.intro⟩⟩
theorem cornerNode100_1058 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (2,7) (0,6) := by
  exact checkMove (k:=2) big (3,4) (2,7) (0,6) (3,4) (1,8) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_1057 big),True.intro⟩
theorem cornerNode100_1059 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (2,7) (1,4) := by
  exact checkMove (k:=2) big (3,4) (2,7) (1,4) (3,4) (1,6) [(0,3),(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_1049 big),⟨(cornerNode100_1051 big),True.intro⟩⟩
theorem cornerNode100_1060 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (2,1) (1,5) := by
  exact checkMove (k:=3) big (3,4) (2,1) (1,5) (3,4) (2,7) [(0,4),(0,6),(1,4)]
    (by decide) (by decide) ⟨(cornerNode100_1056 big),⟨(cornerNode100_1058 big),⟨(cornerNode100_1059 big),True.intro⟩⟩⟩
theorem cornerNode100_1061 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (2,1) (1,4) := by
  exact checkMove (k:=4) big (4,5) (2,1) (1,4) (3,4) (2,1) [(0,4),(0,5),(1,3),(1,5)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1032 big) (by decide : 3≤4)),⟨(cornerNode100_1053 big),⟨(cornerNode100_1044 big),⟨(cornerNode100_1060 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1062 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (5,1) (1,3) := by
  exact checkMove (k:=5) big (4,5) (5,1) (1,3) (4,5) (2,1) [(0,2),(0,4),(1,4)]
    (by decide) (by decide) ⟨(cornerNode100_1045 big),⟨(liftBudget (cornerNode100_1046 big) (by decide : 4≤5)),⟨(cornerNode100_1061 big),True.intro⟩⟩⟩
theorem cornerNode100_1063 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (5,1) (2,3) := by
  exact checkMove (k:=5) big (4,5) (5,1) (2,3) (4,5) (4,2) [(1,3),(1,4)]
    (by decide) (by decide) ⟨(cornerNode100_365 big),⟨(cornerNode100_370 big),True.intro⟩⟩
theorem cornerNode100_1064 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (5,1) (3,2) := by
  exact checkMove (k:=5) big (4,5) (5,1) (3,2) (3,4) (5,1) [(2,2)]
    (by decide) (by decide) ⟨(cornerNode100_879 big),True.intro⟩
theorem cornerNode100_1065 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (5,1) (2,2) := by
  exact checkMove (k:=6) big (5,6) (5,1) (2,2) (4,5) (5,1) [(1,2),(1,3),(2,3),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_1040 big),⟨(cornerNode100_1062 big),⟨(cornerNode100_1063 big),⟨(cornerNode100_1064 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1066 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (3,1) (1,2) := by
  exact checkMove (k:=5) big (5,6) (3,1) (1,2) (4,5) (3,1) [(0,2),(0,3),(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_1035 big),⟨(cornerNode100_1038 big),⟨(cornerNode100_1039 big),True.intro⟩⟩⟩
theorem cornerNode100_1067 {n : ℕ} (big : 17<n) : Win n 1 (2,4) (1,8) (0,3) := by
  simpa [Prod.swap] using (p1044 big)
theorem cornerNode100_1068 {n : ℕ} (big : 17<n) : Win n 1 (2,4) (1,8) (0,5) := by
  simpa [Prod.swap] using (p1045 big)
theorem cornerNode100_1069 {n : ℕ} (big : 17<n) : Win n 2 (3,4) (1,8) (0,4) := by
  exact checkMove (k:=1) big (3,4) (1,8) (0,4) (2,4) (1,8) [(0,3),(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_1067 big),⟨(cornerNode100_1068 big),True.intro⟩⟩
theorem cornerNode100_1070 {n : ℕ} (big : 17<n) : Win n 2 (3,4) (1,8) (0,6) := by
  exact checkMove (k:=1) big (3,4) (1,8) (0,6) (2,4) (1,8) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_1068 big),True.intro⟩
theorem cornerNode100_1071 {n : ℕ} (big : 17<n) : Win n 3 (4,5) (1,8) (0,5) := by
  exact checkMove (k:=2) big (4,5) (1,8) (0,5) (3,4) (1,8) [(0,4),(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1069 big),⟨(cornerNode100_1070 big),True.intro⟩⟩
theorem cornerNode100_1072 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (1,3) (0,6) := by
  exact checkMove (k:=3) big (4,5) (1,3) (0,6) (4,5) (1,8) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_1071 big),True.intro⟩
theorem cornerNode100_1073 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (3,1) (0,5) := by
  exact checkMove (k:=4) big (4,5) (3,1) (0,5) (4,5) (1,3) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1072 big),True.intro⟩
theorem cornerNode100_1074 {n : ℕ} (big : 17<n) : Win n 2 (2,6) (3,1) (0,5) := by
  exact checkMove (k:=1) big (2,6) (3,1) (0,5) (2,6) (1,3) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_827 big),True.intro⟩
theorem cornerNode100_1075 {n : ℕ} (big : 17<n) : Win n 1 (2,6) (3,8) (0,6) := by
  simpa [Prod.swap] using (p1182 big)
theorem cornerNode100_1076 {n : ℕ} (big : 17<n) : Win n 2 (2,6) (3,1) (0,7) := by
  exact checkMove (k:=1) big (2,6) (3,1) (0,7) (2,6) (3,8) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1075 big),True.intro⟩
theorem cornerNode100_1077 {n : ℕ} (big : 17<n) : Win n 3 (3,5) (3,1) (0,6) := by
  exact checkMove (k:=2) big (3,5) (3,1) (0,6) (2,6) (3,1) [(0,5),(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_1074 big),⟨(cornerNode100_1076 big),True.intro⟩⟩
theorem cornerNode100_1080 {n : ℕ} (big : 17<n) : Win n 2 (3,5) (1,7) (0,4) := by
  simpa [Prod.swap] using (p1056 big)
theorem cornerNode100_1081 {n : ℕ} (big : 17<n) : Win n 3 (3,5) (9,7) (0,5) := by
  exact checkMove (k:=2) big (3,5) (9,7) (0,5) (3,5) (1,7) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_1080 big),True.intro⟩
theorem cornerNode100_1082 {n : ℕ} (big : 17<n) : Win n 1 (2,5) (9,7) (0,5) := by
  exact checkMove (k:=0) big (2,5) (9,7) (0,5) (2,5) (0,7) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1083 {n : ℕ} (big : 17<n) : Win n 2 (3,5) (9,7) (0,6) := by
  exact checkMove (k:=1) big (3,5) (9,7) (0,6) (2,5) (9,7) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_1082 big),True.intro⟩
theorem cornerNode100_1085 {n : ℕ} (big : 17<n) : Win n 2 (3,5) (1,7) (0,5) := by
  simpa [Prod.swap] using (p1555 big)
theorem cornerNode100_1086 {n : ℕ} (big : 17<n) : Win n 3 (3,5) (9,7) (1,5) := by
  exact checkMove (k:=2) big (3,5) (9,7) (1,5) (3,5) (1,7) [(0,4),(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_1080 big),⟨(cornerNode100_1085 big),True.intro⟩⟩
theorem cornerNode100_1087 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (3,1) (1,6) := by
  exact checkMove (k:=3) big (3,5) (3,1) (1,6) (3,5) (9,7) [(0,5),(0,6),(1,5)]
    (by decide) (by decide) ⟨(cornerNode100_1081 big),⟨(liftBudget (cornerNode100_1083 big) (by decide : 2≤3)),⟨(cornerNode100_1086 big),True.intro⟩⟩⟩
theorem cornerNode100_1088 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (3,1) (1,5) := by
  exact checkMove (k:=4) big (4,5) (3,1) (1,5) (3,5) (3,1) [(0,5),(0,6),(1,4),(1,6)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_986 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_1077 big) (by decide : 3≤4)),⟨(cornerNode100_949 big),⟨(cornerNode100_1087 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1089 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (3,1) (2,4) := by
  exact checkMove (k:=4) big (4,5) (3,1) (2,4) (3,6) (3,1) [(1,4),(1,5),(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_925 big),⟨(liftBudget (cornerNode100_993 big) (by decide : 3≤4)),⟨(cornerNode100_239 big),True.intro⟩⟩⟩
theorem cornerNode100_1095 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (3,5) (1,4) := by
  simpa [Prod.swap] using (p1567 big)
theorem cornerNode100_1096 {n : ℕ} (big : 17<n) : Win n 1 (2,7) (3,5) (0,7) := by
  exact checkMove (k:=0) big (2,7) (3,5) (0,7) (2,7) (0,2) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1099 {n : ℕ} (big : 17<n) : Win n 2 (2,7) (3,5) (0,6) := by
  simpa [Prod.swap] using (p1571 big)
theorem cornerNode100_1101 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (3,5) (1,6) := by
  simpa [Prod.swap] using (p1573 big)
theorem cornerNode100_1102 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (3,1) (2,5) := by
  exact checkMove (k:=4) big (4,5) (3,1) (2,5) (4,5) (3,5) [(1,4),(1,6)]
    (by decide) (by decide) ⟨(cornerNode100_1095 big),⟨(cornerNode100_1101 big),True.intro⟩⟩
theorem cornerNode100_1103 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (3,1) (1,4) := by
  exact checkMove (k:=5) big (5,6) (3,1) (1,4) (4,5) (3,1) [(0,3),(0,5),(1,5),(2,3),(2,4),(2,5)]
    (by decide) (by decide) ⟨(cornerNode100_1038 big),⟨(cornerNode100_1073 big),⟨(cornerNode100_1088 big),⟨(cornerNode100_1039 big),⟨(cornerNode100_1089 big),⟨(cornerNode100_1102 big),True.intro⟩⟩⟩⟩⟩⟩
theorem cornerNode100_1104 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (3,1) (0,5) := by
  exact checkMove (k:=2) big (3,4) (3,1) (0,5) (2,5) (3,1) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_985 big),True.intro⟩
theorem cornerNode100_1105 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (8,6) (0,4) := by
  exact checkMove (k:=2) big (3,4) (8,6) (0,4) (3,4) (1,6) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_1049 big),True.intro⟩
theorem cornerNode100_1106 {n : ℕ} (big : 17<n) : Win n 1 (2,4) (8,6) (0,4) := by
  exact checkMove (k:=0) big (2,4) (8,6) (0,4) (2,4) (0,6) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1107 {n : ℕ} (big : 17<n) : Win n 2 (3,4) (8,6) (0,5) := by
  exact checkMove (k:=1) big (3,4) (8,6) (0,5) (2,4) (8,6) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_1106 big),True.intro⟩
theorem cornerNode100_1108 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (8,6) (1,4) := by
  exact checkMove (k:=2) big (3,4) (8,6) (1,4) (3,4) (1,6) [(0,3),(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_1049 big),⟨(cornerNode100_1051 big),True.intro⟩⟩
theorem cornerNode100_1109 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (3,1) (1,5) := by
  exact checkMove (k:=3) big (3,4) (3,1) (1,5) (3,4) (8,6) [(0,4),(0,5),(1,4)]
    (by decide) (by decide) ⟨(cornerNode100_1105 big),⟨(liftBudget (cornerNode100_1107 big) (by decide : 2≤3)),⟨(cornerNode100_1108 big),True.intro⟩⟩⟩
theorem cornerNode100_1110 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (3,1) (1,4) := by
  exact checkMove (k:=4) big (4,5) (3,1) (1,4) (3,4) (3,1) [(0,3),(0,5),(1,5)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_167 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_1104 big) (by decide : 3≤4)),⟨(cornerNode100_1109 big),True.intro⟩⟩⟩
theorem cornerNode100_1111 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (3,1) (2,4) := by
  exact checkMove (k:=5) big (5,6) (3,1) (2,4) (4,5) (3,1) [(1,4),(1,5),(2,3),(2,5)]
    (by decide) (by decide) ⟨(cornerNode100_1110 big),⟨(cornerNode100_1088 big),⟨(cornerNode100_1039 big),⟨(cornerNode100_1102 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1112 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (5,1) (2,3) := by
  exact checkMove (k:=6) big (5,6) (5,1) (2,3) (5,6) (3,1) [(1,2),(1,4),(2,4)]
    (by decide) (by decide) ⟨(cornerNode100_1066 big),⟨(cornerNode100_1103 big),⟨(cornerNode100_1111 big),True.intro⟩⟩⟩
theorem cornerNode100_1113 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (5,1) (4,3) := by
  exact checkMove (k:=6) big (5,6) (5,1) (4,3) (4,5) (5,1) [(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_1064 big),True.intro⟩
theorem cornerNode100_1114 {n : ℕ} (big : 17<n) : Win n 8 (5,6) (1,5) (3,2) := by
  exact checkMove (k:=7) big (5,6) (1,5) (3,2) (5,6) (5,1) [(2,2),(2,3),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_1065 big),⟨(cornerNode100_1112 big),⟨(cornerNode100_1113 big),True.intro⟩⟩⟩
theorem cornerNode100_1115 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (4,2) (2,3) := by
  exact checkMove (k:=5) big (5,6) (4,2) (2,3) (4,5) (4,2) [(1,3),(1,4)]
    (by decide) (by decide) ⟨(cornerNode100_365 big),⟨(cornerNode100_370 big),True.intro⟩⟩
theorem cornerNode100_1116 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (2,3) (0,4) := by
  simpa [Prod.swap] using (p1622 big)
theorem cornerNode100_1119 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (2,3) (0,6) := by
  simpa [Prod.swap] using (p1625 big)
theorem cornerNode100_1120 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (2,3) (1,6) := by
  simpa [Prod.swap] using (p1620 big)
theorem cornerNode100_1121 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (2,3) (1,5) := by
  exact checkMove (k:=3) big (4,5) (2,3) (1,5) (3,6) (2,3) [(0,4),(0,6),(1,6)]
    (by decide) (by decide) ⟨(cornerNode100_1116 big),⟨(cornerNode100_1119 big),⟨(cornerNode100_1120 big),True.intro⟩⟩⟩
theorem cornerNode100_1122 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (3,3) (0,4) := by
  exact checkMove (k:=4) big (4,5) (3,3) (0,4) (4,5) (2,3) [(1,5)]
    (by decide) (by decide) ⟨(cornerNode100_1121 big),True.intro⟩
theorem cornerNode100_1123 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (3,3) (0,5) := by
  exact checkMove (k:=4) big (4,5) (3,3) (0,5) (4,5) (1,3) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1072 big),True.intro⟩
theorem cornerNode100_1124 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (3,3) (2,5) := by
  exact checkMove (k:=4) big (4,5) (3,3) (2,5) (4,5) (3,5) [(1,4),(1,6)]
    (by decide) (by decide) ⟨(cornerNode100_1095 big),⟨(cornerNode100_1101 big),True.intro⟩⟩
theorem cornerNode100_1125 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (3,3) (1,4) := by
  exact checkMove (k:=5) big (5,6) (3,3) (1,4) (4,5) (3,3) [(0,4),(0,5),(2,5)]
    (by decide) (by decide) ⟨(cornerNode100_1122 big),⟨(cornerNode100_1123 big),⟨(cornerNode100_1124 big),True.intro⟩⟩⟩
theorem cornerNode100_1126 {n : ℕ} (big : 17<n) : Win n 1 (2,7) (1,3) (0,6) := by
  simpa [Prod.swap] using (p1639 big)
theorem cornerNode100_1129 {n : ℕ} (big : 17<n) : Win n 3 (4,7) (1,3) (0,6) := by
  simpa [Prod.swap] using (p1642 big)
theorem cornerNode100_1130 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (3,3) (0,5) := by
  exact checkMove (k:=4) big (4,7) (3,3) (0,5) (4,7) (1,3) [(0,6)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1129 big) (by decide : 3≤4)),True.intro⟩
theorem cornerNode100_1131 {n : ℕ} (big : 17<n) : Win n 1 (2,6) (1,10) (0,5) := by
  simpa [Prod.swap] using (p1503 big)
theorem cornerNode100_1132 {n : ℕ} (big : 17<n) : Win n 1 (2,6) (1,10) (0,7) := by
  simpa [Prod.swap] using (p1332 big)
theorem cornerNode100_1133 {n : ℕ} (big : 17<n) : Win n 2 (3,6) (1,10) (0,6) := by
  exact checkMove (k:=1) big (3,6) (1,10) (0,6) (2,6) (1,10) [(0,5),(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_1131 big),⟨(cornerNode100_1132 big),True.intro⟩⟩
theorem cornerNode100_1134 {n : ℕ} (big : 17<n) : Win n 2 (3,6) (1,10) (0,8) := by
  exact checkMove (k:=1) big (3,6) (1,10) (0,8) (2,6) (1,10) [(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_1132 big),True.intro⟩
theorem cornerNode100_1135 {n : ℕ} (big : 17<n) : Win n 3 (4,7) (1,10) (0,7) := by
  exact checkMove (k:=2) big (4,7) (1,10) (0,7) (3,6) (1,10) [(0,6),(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_1133 big),⟨(cornerNode100_1134 big),True.intro⟩⟩
theorem cornerNode100_1136 {n : ℕ} (big : 17<n) : Win n 4 (4,7) (1,5) (0,8) := by
  exact checkMove (k:=3) big (4,7) (1,5) (0,8) (4,7) (1,10) [(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_1135 big),True.intro⟩
theorem cornerNode100_1137 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (3,3) (0,7) := by
  exact checkMove (k:=4) big (4,7) (3,3) (0,7) (4,7) (1,5) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_1136 big),True.intro⟩
theorem cornerNode100_1138 {n : ℕ} (big : 17<n) : Win n 1 (2,7) (3,9) (0,7) := by
  simpa [Prod.swap] using (p1204 big)
theorem cornerNode100_1139 {n : ℕ} (big : 17<n) : Win n 2 (2,7) (3,3) (0,8) := by
  exact checkMove (k:=1) big (2,7) (3,3) (0,8) (2,7) (3,9) [(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_1138 big),True.intro⟩
theorem cornerNode100_1140 {n : ℕ} (big : 17<n) : Win n 3 (3,7) (3,3) (0,7) := by
  exact checkMove (k:=2) big (3,7) (3,3) (0,7) (2,7) (3,3) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_1139 big),True.intro⟩
theorem cornerNode100_1141 {n : ℕ} (big : 17<n) : Win n 1 (2,8) (1,5) (0,8) := by
  exact checkMove (k:=0) big (2,8) (1,5) (0,8) (2,8) (0,4) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1142 {n : ℕ} (big : 17<n) : Win n 2 (2,8) (3,3) (0,7) := by
  exact checkMove (k:=1) big (2,8) (3,3) (0,7) (2,8) (1,5) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_1141 big),True.intro⟩
theorem cornerNode100_1143 {n : ℕ} (big : 17<n) : Win n 1 (2,8) (3,10) (0,8) := by
  simpa [Prod.swap] using (p1434 big)
theorem cornerNode100_1144 {n : ℕ} (big : 17<n) : Win n 2 (2,8) (3,3) (0,9) := by
  exact checkMove (k:=1) big (2,8) (3,3) (0,9) (2,8) (3,10) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_1143 big),True.intro⟩
theorem cornerNode100_1145 {n : ℕ} (big : 17<n) : Win n 3 (3,7) (3,3) (0,8) := by
  exact checkMove (k:=2) big (3,7) (3,3) (0,8) (2,8) (3,3) [(0,7),(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_1142 big),⟨(cornerNode100_1144 big),True.intro⟩⟩
theorem cornerNode100_1146 {n : ℕ} (big : 17<n) : Win n 2 (3,7) (3,5) (0,6) := by
  exact checkMove (k:=1) big (3,7) (3,5) (0,6) (2,7) (3,5) [(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_1096 big),True.intro⟩
theorem cornerNode100_1147 {n : ℕ} (big : 17<n) : Win n 3 (3,7) (3,5) (0,7) := by
  exact checkMove (k:=2) big (3,7) (3,5) (0,7) (2,7) (3,5) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1099 big),True.intro⟩
theorem cornerNode100_1148 {n : ℕ} (big : 17<n) : Win n 4 (3,7) (3,3) (1,6) := by
  exact checkMove (k:=3) big (3,7) (3,3) (1,6) (3,7) (3,5) [(0,6),(0,7)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1146 big) (by decide : 2≤3)),⟨(cornerNode100_1147 big),True.intro⟩⟩
theorem cornerNode100_1151 {n : ℕ} (big : 17<n) : Win n 2 (3,7) (1,9) (0,6) := by
  simpa [Prod.swap] using (swapWin (p205 big))
theorem cornerNode100_1152 {n : ℕ} (big : 17<n) : Win n 3 (3,7) (9,9) (0,7) := by
  exact checkMove (k:=2) big (3,7) (9,9) (0,7) (3,7) (1,9) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1151 big),True.intro⟩
theorem cornerNode100_1153 {n : ℕ} (big : 17<n) : Win n 1 (2,7) (9,9) (0,7) := by
  exact checkMove (k:=0) big (2,7) (9,9) (0,7) (2,7) (0,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1154 {n : ℕ} (big : 17<n) : Win n 2 (3,7) (9,9) (0,8) := by
  exact checkMove (k:=1) big (3,7) (9,9) (0,8) (2,7) (9,9) [(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_1153 big),True.intro⟩
theorem cornerNode100_1156 {n : ℕ} (big : 17<n) : Win n 2 (3,7) (1,9) (0,7) := by
  simpa [Prod.swap] using (p1650 big)
theorem cornerNode100_1157 {n : ℕ} (big : 17<n) : Win n 3 (3,7) (9,9) (1,7) := by
  exact checkMove (k:=2) big (3,7) (9,9) (1,7) (3,7) (1,9) [(0,6),(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_1151 big),⟨(cornerNode100_1156 big),True.intro⟩⟩
theorem cornerNode100_1158 {n : ℕ} (big : 17<n) : Win n 4 (3,7) (3,3) (1,8) := by
  exact checkMove (k:=3) big (3,7) (3,3) (1,8) (3,7) (9,9) [(0,7),(0,8),(1,7)]
    (by decide) (by decide) ⟨(cornerNode100_1152 big),⟨(liftBudget (cornerNode100_1154 big) (by decide : 2≤3)),⟨(cornerNode100_1157 big),True.intro⟩⟩⟩
theorem cornerNode100_1159 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (3,3) (1,7) := by
  exact checkMove (k:=4) big (4,7) (3,3) (1,7) (3,7) (3,3) [(0,7),(0,8),(1,6),(1,8)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1140 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_1145 big) (by decide : 3≤4)),⟨(cornerNode100_1148 big),⟨(cornerNode100_1158 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1160 {n : ℕ} (big : 17<n) : Win n 3 (3,7) (3,3) (1,4) := by
  exact checkMove (k:=2) big (3,7) (3,3) (1,4) (2,6) (3,3) [(0,4),(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_217 big),⟨(liftBudget (cornerNode100_218 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_1161 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (3,3) (2,5) := by
  exact checkMove (k:=4) big (4,7) (3,3) (2,5) (3,7) (3,3) [(1,4),(1,6)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1160 big) (by decide : 3≤4)),⟨(cornerNode100_1148 big),True.intro⟩⟩
theorem cornerNode100_1162 {n : ℕ} (big : 17<n) : Win n 2 (3,8) (3,5) (0,6) := by
  exact checkMove (k:=1) big (3,8) (3,5) (0,6) (2,7) (3,5) [(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_1096 big),True.intro⟩
theorem cornerNode100_1163 {n : ℕ} (big : 17<n) : Win n 3 (3,8) (3,5) (0,7) := by
  exact checkMove (k:=2) big (3,8) (3,5) (0,7) (2,7) (3,5) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1099 big),True.intro⟩
theorem cornerNode100_1164 {n : ℕ} (big : 17<n) : Win n 4 (3,8) (3,3) (1,6) := by
  exact checkMove (k:=3) big (3,8) (3,3) (1,6) (3,8) (3,5) [(0,6),(0,7)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1162 big) (by decide : 2≤3)),⟨(cornerNode100_1163 big),True.intro⟩⟩
theorem cornerNode100_1165 {n : ℕ} (big : 17<n) : Win n 1 (2,7) (1,5) (0,8) := by
  simpa [Prod.swap] using (swapWin (p1101 big))
theorem cornerNode100_1166 {n : ℕ} (big : 17<n) : Win n 2 (3,8) (1,5) (0,7) := by
  exact checkMove (k:=1) big (3,8) (1,5) (0,7) (2,7) (1,5) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_1165 big),True.intro⟩
theorem cornerNode100_1167 {n : ℕ} (big : 17<n) : Win n 1 (2,9) (1,6) (0,8) := by
  exact checkMove (k:=0) big (2,9) (1,6) (0,8) (2,9) (0,6) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1168 {n : ℕ} (big : 17<n) : Win n 1 (2,9) (1,6) (0,10) := by
  exact checkMove (k:=0) big (2,9) (1,6) (0,10) (2,9) (1,10) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1169 {n : ℕ} (big : 17<n) : Win n 2 (3,8) (1,6) (0,9) := by
  exact checkMove (k:=1) big (3,8) (1,6) (0,9) (2,9) (1,6) [(0,8),(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_1167 big),⟨(cornerNode100_1168 big),True.intro⟩⟩
theorem cornerNode100_1170 {n : ℕ} (big : 17<n) : Win n 3 (3,8) (1,5) (0,8) := by
  exact checkMove (k:=2) big (3,8) (1,5) (0,8) (3,8) (1,6) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_1169 big),True.intro⟩
theorem cornerNode100_1171 {n : ℕ} (big : 17<n) : Win n 4 (3,8) (3,3) (1,7) := by
  exact checkMove (k:=3) big (3,8) (3,3) (1,7) (3,8) (1,5) [(0,7),(0,8)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1166 big) (by decide : 2≤3)),⟨(cornerNode100_1170 big),True.intro⟩⟩
theorem cornerNode100_1172 {n : ℕ} (big : 17<n) : Win n 3 (2,7) (3,3) (1,4) := by
  exact checkMove (k:=2) big (2,7) (3,3) (1,4) (1,6) (3,3) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_101 big),True.intro⟩
theorem cornerNode100_1173 {n : ℕ} (big : 17<n) : Win n 4 (3,8) (3,3) (2,5) := by
  exact checkMove (k:=3) big (3,8) (3,3) (2,5) (2,7) (3,3) [(1,4)]
    (by decide) (by decide) ⟨(cornerNode100_1172 big),True.intro⟩
theorem cornerNode100_1174 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (3,3) (2,6) := by
  exact checkMove (k:=4) big (4,7) (3,3) (2,6) (3,8) (3,3) [(1,6),(1,7),(2,5)]
    (by decide) (by decide) ⟨(cornerNode100_1164 big),⟨(cornerNode100_1171 big),⟨(cornerNode100_1173 big),True.intro⟩⟩⟩
theorem cornerNode100_1177 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (3,7) (0,5) := by
  simpa [Prod.swap] using (p1195 big)
theorem cornerNode100_1178 {n : ℕ} (big : 17<n) : Win n 2 (3,6) (3,7) (0,6) := by
  simpa [Prod.swap] using (p1197 big)
theorem cornerNode100_1179 {n : ℕ} (big : 17<n) : Win n 4 (4,7) (3,7) (1,6) := by
  exact checkMove (k:=3) big (4,7) (3,7) (1,6) (3,6) (3,7) [(0,5),(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1177 big),⟨(liftBudget (cornerNode100_1178 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_1180 {n : ℕ} (big : 17<n) : Win n 1 (2,9) (3,7) (0,9) := by
  exact checkMove (k:=0) big (2,9) (3,7) (0,9) (2,9) (0,4) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1181 {n : ℕ} (big : 17<n) : Win n 2 (3,8) (3,7) (0,8) := by
  exact checkMove (k:=1) big (3,8) (3,7) (0,8) (2,9) (3,7) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_1180 big),True.intro⟩
theorem cornerNode100_1182 {n : ℕ} (big : 17<n) : Win n 1 (2,9) (4,7) (0,9) := by
  exact checkMove (k:=0) big (2,9) (4,7) (0,9) (2,9) (0,3) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1183 {n : ℕ} (big : 17<n) : Win n 2 (2,9) (3,7) (0,8) := by
  exact checkMove (k:=1) big (2,9) (3,7) (0,8) (2,9) (4,7) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_1182 big),True.intro⟩
theorem cornerNode100_1184 {n : ℕ} (big : 17<n) : Win n 3 (3,8) (3,7) (0,9) := by
  exact checkMove (k:=2) big (3,8) (3,7) (0,9) (2,9) (3,7) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_1183 big),True.intro⟩
theorem cornerNode100_1185 {n : ℕ} (big : 17<n) : Win n 4 (4,7) (3,7) (1,8) := by
  exact checkMove (k:=3) big (4,7) (3,7) (1,8) (3,8) (3,7) [(0,8),(0,9)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1181 big) (by decide : 2≤3)),⟨(cornerNode100_1184 big),True.intro⟩⟩
theorem cornerNode100_1186 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (3,3) (2,7) := by
  exact checkMove (k:=4) big (4,7) (3,3) (2,7) (4,7) (3,7) [(1,6),(1,8)]
    (by decide) (by decide) ⟨(cornerNode100_1179 big),⟨(cornerNode100_1185 big),True.intro⟩⟩
theorem cornerNode100_1187 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (3,3) (1,6) := by
  exact checkMove (k:=5) big (5,6) (3,3) (1,6) (4,7) (3,3) [(0,5),(0,7),(1,7),(2,5),(2,6),(2,7)]
    (by decide) (by decide) ⟨(cornerNode100_1130 big),⟨(cornerNode100_1137 big),⟨(cornerNode100_1159 big),⟨(cornerNode100_1161 big),⟨(cornerNode100_1174 big),⟨(cornerNode100_1186 big),True.intro⟩⟩⟩⟩⟩⟩
theorem cornerNode100_1188 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (3,3) (0,7) := by
  exact checkMove (k:=2) big (3,6) (3,3) (0,7) (2,7) (3,3) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_1139 big),True.intro⟩
theorem cornerNode100_1189 {n : ℕ} (big : 17<n) : Win n 2 (3,6) (1,8) (0,5) := by
  exact checkMove (k:=1) big (3,6) (1,8) (0,5) (2,5) (1,8) [(0,4),(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_970 big),⟨(cornerNode100_971 big),True.intro⟩⟩
theorem cornerNode100_1190 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (8,8) (0,6) := by
  exact checkMove (k:=2) big (3,6) (8,8) (0,6) (3,6) (1,8) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_1189 big),True.intro⟩
theorem cornerNode100_1191 {n : ℕ} (big : 17<n) : Win n 1 (2,6) (8,8) (0,6) := by
  exact checkMove (k:=0) big (2,6) (8,8) (0,6) (2,6) (0,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1192 {n : ℕ} (big : 17<n) : Win n 2 (3,6) (8,8) (0,7) := by
  exact checkMove (k:=1) big (3,6) (8,8) (0,7) (2,6) (8,8) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1191 big),True.intro⟩
theorem cornerNode100_1194 {n : ℕ} (big : 17<n) : Win n 2 (3,6) (1,8) (0,6) := by
  simpa [Prod.swap] using (p1364 big)
theorem cornerNode100_1195 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (8,8) (1,6) := by
  exact checkMove (k:=2) big (3,6) (8,8) (1,6) (3,6) (1,8) [(0,5),(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1189 big),⟨(cornerNode100_1194 big),True.intro⟩⟩
theorem cornerNode100_1196 {n : ℕ} (big : 17<n) : Win n 4 (3,6) (3,3) (1,7) := by
  exact checkMove (k:=3) big (3,6) (3,3) (1,7) (3,6) (8,8) [(0,6),(0,7),(1,6)]
    (by decide) (by decide) ⟨(cornerNode100_1190 big),⟨(liftBudget (cornerNode100_1192 big) (by decide : 2≤3)),⟨(cornerNode100_1195 big),True.intro⟩⟩⟩
theorem cornerNode100_1197 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (3,3) (1,6) := by
  exact checkMove (k:=4) big (4,7) (3,3) (1,6) (3,6) (3,3) [(0,5),(0,7),(1,7)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_252 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_1188 big) (by decide : 3≤4)),⟨(cornerNode100_1196 big),True.intro⟩⟩⟩
theorem cornerNode100_1198 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (3,3) (2,6) := by
  exact checkMove (k:=5) big (5,6) (3,3) (2,6) (4,7) (3,3) [(1,6),(1,7),(2,5),(2,7)]
    (by decide) (by decide) ⟨(cornerNode100_1197 big),⟨(cornerNode100_1159 big),⟨(cornerNode100_1161 big),⟨(cornerNode100_1186 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1199 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (4,2) (2,5) := by
  exact checkMove (k:=6) big (5,6) (4,2) (2,5) (5,6) (3,3) [(1,4),(1,6),(2,6)]
    (by decide) (by decide) ⟨(cornerNode100_1125 big),⟨(cornerNode100_1187 big),⟨(cornerNode100_1198 big),True.intro⟩⟩⟩
theorem cornerNode100_1200 {n : ℕ} (big : 17<n) : Win n 4 (4,6) (3,3) (1,4) := by
  exact checkMove (k:=3) big (4,6) (3,3) (1,4) (3,5) (3,3) [(0,4),(0,5)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_947 big) (by decide : 2≤3)),⟨(cornerNode100_948 big),True.intro⟩⟩
theorem cornerNode100_1201 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (3,3) (1,6) := by
  exact checkMove (k:=4) big (4,6) (3,3) (1,6) (3,6) (3,3) [(0,5),(0,7),(1,7)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_252 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_1188 big) (by decide : 3≤4)),⟨(cornerNode100_1196 big),True.intro⟩⟩⟩
theorem cornerNode100_1207 {n : ℕ} (big : 17<n) : Win n 4 (4,6) (3,6) (1,5) := by
  simpa [Prod.swap] using (swapWin (p1072 big))
theorem cornerNode100_1208 {n : ℕ} (big : 17<n) : Win n 1 (2,8) (3,6) (0,8) := by
  exact checkMove (k:=0) big (2,8) (3,6) (0,8) (2,8) (0,3) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1211 {n : ℕ} (big : 17<n) : Win n 2 (2,8) (3,6) (0,7) := by
  simpa [Prod.swap] using (swapWin (p1076 big))
theorem cornerNode100_1213 {n : ℕ} (big : 17<n) : Win n 4 (4,6) (3,6) (1,7) := by
  simpa [Prod.swap] using (swapWin (p1078 big))
theorem cornerNode100_1214 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (3,3) (2,6) := by
  exact checkMove (k:=4) big (4,6) (3,3) (2,6) (4,6) (3,6) [(1,5),(1,7)]
    (by decide) (by decide) ⟨(cornerNode100_1207 big),⟨(cornerNode100_1213 big),True.intro⟩⟩
theorem cornerNode100_1215 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (3,3) (2,5) := by
  exact checkMove (k:=5) big (5,6) (3,3) (2,5) (4,6) (3,3) [(1,4),(1,6),(2,6)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1200 big) (by decide : 4≤5)),⟨(cornerNode100_1201 big),⟨(cornerNode100_1214 big),True.intro⟩⟩⟩
theorem cornerNode100_1216 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (4,2) (3,5) := by
  exact checkMove (k:=6) big (5,6) (4,2) (3,5) (5,6) (3,3) [(2,5),(2,6)]
    (by decide) (by decide) ⟨(cornerNode100_1215 big),⟨(cornerNode100_1198 big),True.intro⟩⟩
theorem cornerNode100_1217 {n : ℕ} (big : 17<n) : Win n 8 (5,6) (1,5) (3,4) := by
  exact checkMove (k:=7) big (5,6) (1,5) (3,4) (5,6) (4,2) [(2,3),(2,5),(3,5)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1115 big) (by decide : 6≤7)),⟨(cornerNode100_1199 big),⟨(cornerNode100_1216 big),True.intro⟩⟩⟩
theorem cornerNode100_1218 {n : ℕ} (big : 17<n) : Win n 6 (6,6) (1,5) (3,0) := by
  exact checkMove (k:=5) big (6,6) (1,5) (3,0) (6,6) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_416 big),True.intro⟩
theorem cornerNode100_1219 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (0,1) (3,0) := by
  exact checkMove (k:=0) big (2,2) (0,1) (3,0) (2,2) (3,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1220 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (0,1) (2,0) := by
  exact checkMove (k:=1) big (3,3) (0,1) (2,0) (2,2) (0,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1219 big),True.intro⟩
theorem cornerNode100_1221 {n : ℕ} (big : 17<n) : Win n 1 (4,2) (0,1) (3,0) := by
  exact checkMove (k:=0) big (4,2) (0,1) (3,0) (4,2) (1,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1222 {n : ℕ} (big : 17<n) : Win n 1 (4,2) (0,1) (5,0) := by
  exact checkMove (k:=0) big (4,2) (0,1) (5,0) (4,2) (5,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1223 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (0,1) (4,0) := by
  exact checkMove (k:=1) big (3,3) (0,1) (4,0) (4,2) (0,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1221 big),⟨(cornerNode100_1222 big),True.intro⟩⟩
theorem cornerNode100_1224 {n : ℕ} (big : 17<n) : Win n 3 (4,4) (0,1) (3,0) := by
  exact checkMove (k:=2) big (4,4) (0,1) (3,0) (3,3) (0,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1220 big),⟨(cornerNode100_1223 big),True.intro⟩⟩
theorem cornerNode100_1225 {n : ℕ} (big : 17<n) : Win n 4 (5,5) (0,1) (2,0) := by
  exact checkMove (k:=3) big (5,5) (0,1) (2,0) (4,4) (0,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1224 big),True.intro⟩
theorem cornerNode100_1226 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (0,1) (4,0) := by
  exact checkMove (k:=1) big (5,3) (0,1) (4,0) (4,2) (0,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1221 big),⟨(cornerNode100_1222 big),True.intro⟩⟩
theorem cornerNode100_1227 {n : ℕ} (big : 17<n) : Win n 1 (6,2) (0,1) (5,0) := by
  exact checkMove (k:=0) big (6,2) (0,1) (5,0) (6,2) (5,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1228 {n : ℕ} (big : 17<n) : Win n 1 (6,2) (0,1) (7,0) := by
  exact checkMove (k:=0) big (6,2) (0,1) (7,0) (6,2) (7,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1229 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (0,1) (6,0) := by
  exact checkMove (k:=1) big (5,3) (0,1) (6,0) (6,2) (0,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1227 big),⟨(cornerNode100_1228 big),True.intro⟩⟩
theorem cornerNode100_1230 {n : ℕ} (big : 17<n) : Win n 3 (4,4) (0,1) (5,0) := by
  exact checkMove (k:=2) big (4,4) (0,1) (5,0) (5,3) (0,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1226 big),⟨(cornerNode100_1229 big),True.intro⟩⟩
theorem cornerNode100_1231 {n : ℕ} (big : 17<n) : Win n 4 (5,5) (0,1) (4,0) := by
  exact checkMove (k:=3) big (5,5) (0,1) (4,0) (4,4) (0,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1224 big),⟨(cornerNode100_1230 big),True.intro⟩⟩
theorem cornerNode100_1232 {n : ℕ} (big : 17<n) : Win n 5 (6,6) (0,1) (3,0) := by
  exact checkMove (k:=4) big (6,6) (0,1) (3,0) (5,5) (0,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1225 big),⟨(cornerNode100_1231 big),True.intro⟩⟩
theorem cornerNode100_1233 {n : ℕ} (big : 17<n) : Win n 7 (6,6) (1,2) (2,0) := by
  exact checkMove (k:=6) big (6,6) (1,2) (2,0) (6,6) (0,1) [(3,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1232 big) (by decide : 5≤6)),True.intro⟩
theorem cornerNode100_1234 {n : ℕ} (big : 17<n) : Win n 5 (6,6) (2,1) (5,0) := by
  exact checkMove (k:=4) big (6,6) (2,1) (5,0) (5,5) (2,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_935 big),⟨(cornerNode100_936 big),True.intro⟩⟩
theorem cornerNode100_1235 {n : ℕ} (big : 17<n) : Win n 6 (6,6) (1,2) (4,0) := by
  exact checkMove (k:=5) big (6,6) (1,2) (4,0) (6,6) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1234 big),True.intro⟩
theorem cornerNode100_1236 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (1,2) (3,1) := by
  exact checkMove (k:=5) big (5,5) (1,2) (3,1) (4,4) (1,2) [(2,0),(4,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_589 big),⟨(liftBudget (cornerNode100_545 big) (by decide : 4≤5)),⟨(cornerNode100_528 big),True.intro⟩⟩⟩
theorem cornerNode100_1237 {n : ℕ} (big : 17<n) : Win n 3 (4,4) (8,1) (4,0) := by
  exact checkMove (k:=2) big (4,4) (8,1) (4,0) (4,3) (8,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_905 big),⟨(cornerNode100_667 big),True.intro⟩⟩
theorem cornerNode100_1238 {n : ℕ} (big : 17<n) : Win n 3 (4,4) (8,1) (6,0) := by
  exact checkMove (k:=2) big (4,4) (8,1) (6,0) (4,3) (8,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_667 big),True.intro⟩
theorem cornerNode100_1239 {n : ℕ} (big : 17<n) : Win n 4 (5,5) (8,1) (5,0) := by
  exact checkMove (k:=3) big (5,5) (8,1) (5,0) (4,4) (8,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1237 big),⟨(cornerNode100_1238 big),True.intro⟩⟩
theorem cornerNode100_1240 {n : ℕ} (big : 17<n) : Win n 5 (5,5) (0,1) (6,0) := by
  exact checkMove (k:=4) big (5,5) (0,1) (6,0) (5,5) (8,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1239 big),True.intro⟩
theorem cornerNode100_1241 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (1,2) (5,0) := by
  exact checkMove (k:=5) big (5,5) (1,2) (5,0) (5,5) (0,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1231 big) (by decide : 4≤5)),⟨(cornerNode100_1240 big),True.intro⟩⟩
theorem cornerNode100_1242 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (1,2) (5,1) := by
  exact checkMove (k:=5) big (5,5) (1,2) (5,1) (5,4) (1,2) [(4,0),(4,1),(5,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_641 big) (by decide : 4≤5)),⟨(cornerNode100_642 big),⟨(cornerNode100_660 big),⟨(cornerNode100_670 big),⟨(cornerNode100_694 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_1243 {n : ℕ} (big : 17<n) : Win n 7 (6,6) (1,2) (4,1) := by
  exact checkMove (k:=6) big (6,6) (1,2) (4,1) (5,5) (1,2) [(3,1),(4,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_1236 big),⟨(liftBudget (cornerNode100_539 big) (by decide : 5≤6)),⟨(cornerNode100_1241 big),⟨(cornerNode100_1242 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1244 {n : ℕ} (big : 17<n) : Win n 8 (6,6) (1,5) (3,1) := by
  exact checkMove (k:=7) big (6,6) (1,5) (3,1) (6,6) (1,2) [(2,0),(4,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_1233 big),⟨(liftBudget (cornerNode100_1235 big) (by decide : 6≤7)),⟨(cornerNode100_1243 big),True.intro⟩⟩⟩
theorem cornerNode100_1245 {n : ℕ} (big : 17<n) : Win n 7 (6,6) (1,3) (2,1) := by
  exact checkMove (k:=6) big (6,6) (1,3) (2,1) (5,5) (1,3) [(2,0),(3,0),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_493 big),⟨(cornerNode100_406 big),⟨(cornerNode100_508 big),True.intro⟩⟩⟩
theorem cornerNode100_1246 {n : ℕ} (big : 17<n) : Win n 6 (6,6) (2,2) (3,0) := by
  exact checkMove (k:=5) big (6,6) (2,2) (3,0) (6,6) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_416 big),True.intro⟩
theorem cornerNode100_1247 {n : ℕ} (big : 17<n) : Win n 4 (6,5) (3,1) (5,0) := by
  exact checkMove (k:=3) big (6,5) (3,1) (5,0) (5,4) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_437 big),True.intro⟩
theorem cornerNode100_1248 {n : ℕ} (big : 17<n) : Win n 3 (7,4) (3,1) (6,0) := by
  simpa [Prod.swap] using (swapWin (p1642 big))
theorem cornerNode100_1249 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (3,1) (7,0) := by
  exact checkMove (k:=1) big (8,3) (3,1) (7,0) (7,2) (3,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_434 big),⟨(cornerNode100_435 big),True.intro⟩⟩
theorem cornerNode100_1250 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (3,1) (8,0) := by
  exact checkMove (k:=0) big (9,2) (3,1) (8,0) (9,2) (8,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1251 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (3,1) (10,0) := by
  exact checkMove (k:=0) big (9,2) (3,1) (10,0) (9,2) (10,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1252 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (3,1) (9,0) := by
  exact checkMove (k:=1) big (8,3) (3,1) (9,0) (9,2) (3,1) [(8,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_1250 big),⟨(cornerNode100_1251 big),True.intro⟩⟩
theorem cornerNode100_1253 {n : ℕ} (big : 17<n) : Win n 3 (7,4) (3,1) (8,0) := by
  exact checkMove (k:=2) big (7,4) (3,1) (8,0) (8,3) (3,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_1249 big),⟨(cornerNode100_1252 big),True.intro⟩⟩
theorem cornerNode100_1254 {n : ℕ} (big : 17<n) : Win n 4 (6,5) (3,1) (7,0) := by
  exact checkMove (k:=3) big (6,5) (3,1) (7,0) (7,4) (3,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1248 big),⟨(cornerNode100_1253 big),True.intro⟩⟩
theorem cornerNode100_1255 {n : ℕ} (big : 17<n) : Win n 5 (6,6) (3,1) (6,0) := by
  exact checkMove (k:=4) big (6,6) (3,1) (6,0) (6,5) (3,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1247 big),⟨(cornerNode100_1254 big),True.intro⟩⟩
theorem cornerNode100_1256 {n : ℕ} (big : 17<n) : Win n 7 (6,6) (2,2) (5,0) := by
  exact checkMove (k:=6) big (6,6) (2,2) (5,0) (6,6) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1255 big) (by decide : 5≤6)),True.intro⟩
theorem cornerNode100_1257 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (2,2) (4,1) := by
  exact checkMove (k:=2) big (4,3) (2,2) (4,1) (4,3) (2,1) [(4,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_149 big),⟨(cornerNode100_152 big),True.intro⟩⟩
theorem cornerNode100_1258 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (2,2) (3,0) := by
  exact checkMove (k:=3) big (4,4) (2,2) (3,0) (4,3) (2,2) [(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_1257 big),True.intro⟩

#print axioms cornerNode100_1258
end OMA.S_oeis_a225551.SolUpper100
