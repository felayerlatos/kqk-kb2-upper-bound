import SolRing
import U100CornerPart00
import U100CornerPart01
import U100CornerPart02
import U100CornerPart03
import U100CornerPart04
import U100CornerPart05
import U100CornerPart06
import U100CornerPart07
import U100Track

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolHandoff.RingCert
set_option maxHeartbeats 3000000
set_option linter.unnecessarySeqFocus false

theorem cornerNode100_1989 {n : ℕ} (big : 17<n) : Win n 8 (4,7) (4,4) (2,0) := by
  exact checkMove (k:=7) big (4,7) (4,4) (2,0) (4,7) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1988 big),True.intro⟩
theorem cornerNode100_1990 {n : ℕ} (big : 17<n) : Win n 7 (4,7) (3,3) (1,0) := by
  exact checkMove (k:=6) big (4,7) (3,3) (1,0) (4,7) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_1987 big),True.intro⟩
theorem cornerNode100_1991 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (1,3) (0,1) := by
  exact checkMove (k:=3) big (2,5) (1,3) (0,1) (1,4) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_1556 big),True.intro⟩
theorem cornerNode100_1992 {n : ℕ} (big : 17<n) : Win n 5 (3,6) (1,3) (0,0) := by
  exact checkMove (k:=4) big (3,6) (1,3) (0,0) (2,5) (1,3) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_1991 big),True.intro⟩
theorem cornerNode100_1993 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (3,3) (0,1) := by
  exact checkMove (k:=5) big (3,6) (3,3) (0,1) (3,6) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_1992 big),True.intro⟩
theorem cornerNode100_1994 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (1,3) (0,0) := by
  exact checkMove (k:=3) big (2,5) (1,3) (0,0) (1,4) (1,3) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_133 big),True.intro⟩
theorem cornerNode100_1995 {n : ℕ} (big : 17<n) : Win n 5 (2,5) (3,3) (0,1) := by
  exact checkMove (k:=4) big (2,5) (3,3) (0,1) (2,5) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_1994 big),True.intro⟩
theorem cornerNode100_1996 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (3,3) (0,2) := by
  exact checkMove (k:=5) big (3,6) (3,3) (0,2) (2,5) (3,3) [(0,1),(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_1995 big),⟨(cornerNode100_137 big),True.intro⟩⟩
theorem cornerNode100_1997 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (3,3) (2,1) := by
  exact checkMove (k:=5) big (3,6) (3,3) (2,1) (2,5) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_129 big),⟨(cornerNode100_137 big),⟨(cornerNode100_138 big),True.intro⟩⟩⟩
theorem cornerNode100_1998 {n : ℕ} (big : 17<n) : Win n 7 (4,7) (3,3) (1,2) := by
  exact checkMove (k:=6) big (4,7) (3,3) (1,2) (3,6) (3,3) [(0,1),(0,2),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_1993 big),⟨(cornerNode100_1996 big),⟨(cornerNode100_1997 big),True.intro⟩⟩⟩
theorem cornerNode100_1999 {n : ℕ} (big : 17<n) : Win n 7 (4,7) (3,3) (2,0) := by
  exact checkMove (k:=6) big (4,7) (3,3) (2,0) (3,6) (3,3) [(1,0),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_232 big),⟨(cornerNode100_1997 big),True.intro⟩⟩
theorem cornerNode100_2000 {n : ℕ} (big : 17<n) : Win n 8 (4,7) (4,4) (2,1) := by
  exact checkMove (k:=7) big (4,7) (4,4) (2,1) (4,7) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1990 big),⟨(cornerNode100_1998 big),⟨(cornerNode100_1999 big),True.intro⟩⟩⟩
theorem cornerNode100_2001 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (1,1) (4,0) := by
  exact checkMove (k:=3) big (3,5) (1,1) (4,0) (4,4) (1,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_399 big),⟨(cornerNode100_404 big),True.intro⟩⟩
theorem cornerNode100_2002 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (1,1) (3,0) := by
  exact checkMove (k:=4) big (4,6) (1,1) (3,0) (3,5) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2001 big),True.intro⟩
theorem cornerNode100_2003 {n : ℕ} (big : 17<n) : Win n 4 (5,5) (1,1) (6,0) := by
  exact checkMove (k:=3) big (5,5) (1,1) (6,0) (6,4) (1,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1290 big),⟨(cornerNode100_1295 big),True.intro⟩⟩
theorem cornerNode100_2004 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (1,1) (5,0) := by
  exact checkMove (k:=4) big (4,6) (1,1) (5,0) (5,5) (1,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_405 big),⟨(cornerNode100_2003 big),True.intro⟩⟩
theorem cornerNode100_2005 {n : ℕ} (big : 17<n) : Win n 6 (4,7) (1,1) (4,0) := by
  exact checkMove (k:=5) big (4,7) (1,1) (4,0) (4,6) (1,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2002 big),⟨(cornerNode100_2004 big),True.intro⟩⟩
theorem cornerNode100_2006 {n : ℕ} (big : 17<n) : Win n 8 (4,7) (4,4) (3,0) := by
  exact checkMove (k:=7) big (4,7) (4,4) (3,0) (4,7) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2005 big) (by decide : 6≤7)),True.intro⟩
theorem cornerNode100_2007 {n : ℕ} (big : 17<n) : Win n 8 (4,7) (4,4) (3,2) := by
  exact checkMove (k:=7) big (4,7) (4,4) (3,2) (3,6) (4,4) [(2,1),(2,3),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_1823 big),⟨(liftBudget (cornerNode100_1824 big) (by decide : 6≤7)),⟨(cornerNode100_1840 big),True.intro⟩⟩⟩
theorem cornerNode100_2008 {n : ℕ} (big : 17<n) : Win n 9 (4,7) (2,6) (3,1) := by
  exact checkMove (k:=8) big (4,7) (2,6) (3,1) (4,7) (4,4) [(2,0),(2,1),(3,0),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_1989 big),⟨(cornerNode100_2000 big),⟨(cornerNode100_2006 big),⟨(cornerNode100_2007 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2009 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (3,2) (1,3) := by
  exact checkMove (k:=2) big (3,6) (3,2) (1,3) (2,5) (3,2) [(0,3),(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_103 big),⟨(liftBudget (cornerNode100_104 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_2010 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (3,2) (0,3) := by
  exact checkMove (k:=4) big (4,7) (3,2) (0,3) (3,6) (3,2) [(0,4),(1,3)]
    (by decide) (by decide) ⟨(cornerNode100_917 big),⟨(liftBudget (cornerNode100_2009 big) (by decide : 3≤4)),True.intro⟩⟩
theorem cornerNode100_2011 {n : ℕ} (big : 17<n) : Win n 2 (3,6) (1,2) (0,4) := by
  exact checkMove (k:=1) big (3,6) (1,2) (0,4) (2,5) (1,2) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_863 big),True.intro⟩
theorem cornerNode100_2012 {n : ℕ} (big : 17<n) : Win n 2 (3,6) (1,2) (0,6) := by
  exact checkMove (k:=1) big (3,6) (1,2) (0,6) (2,6) (1,2) [(0,5),(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_118 big),⟨(cornerNode100_954 big),True.intro⟩⟩
theorem cornerNode100_2013 {n : ℕ} (big : 17<n) : Win n 3 (4,7) (1,2) (0,5) := by
  exact checkMove (k:=2) big (4,7) (1,2) (0,5) (3,6) (1,2) [(0,4),(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_2011 big),⟨(cornerNode100_2012 big),True.intro⟩⟩
theorem cornerNode100_2014 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (3,2) (0,4) := by
  exact checkMove (k:=4) big (4,7) (3,2) (0,4) (4,7) (1,2) [(0,5)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2013 big) (by decide : 3≤4)),True.intro⟩
theorem cornerNode100_2015 {n : ℕ} (big : 17<n) : Win n 4 (3,6) (3,2) (1,5) := by
  exact checkMove (k:=3) big (3,6) (3,2) (1,5) (3,6) (3,4) [(0,5),(0,6)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1012 big) (by decide : 2≤3)),⟨(cornerNode100_1015 big),True.intro⟩⟩
theorem cornerNode100_2016 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (3,2) (2,4) := by
  exact checkMove (k:=4) big (4,7) (3,2) (2,4) (3,6) (3,2) [(1,3),(1,5)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2009 big) (by decide : 3≤4)),⟨(cornerNode100_2015 big),True.intro⟩⟩
theorem cornerNode100_2017 {n : ℕ} (big : 17<n) : Win n 6 (4,7) (4,2) (1,3) := by
  exact checkMove (k:=5) big (4,7) (4,2) (1,3) (4,7) (3,2) [(0,3),(0,4),(2,4)]
    (by decide) (by decide) ⟨(cornerNode100_2010 big),⟨(cornerNode100_2014 big),⟨(cornerNode100_2016 big),True.intro⟩⟩⟩
theorem cornerNode100_2018 {n : ℕ} (big : 17<n) : Win n 4 (4,7) (1,1) (0,4) := by
  exact checkMove (k:=3) big (4,7) (1,1) (0,4) (4,7) (1,2) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_2013 big),True.intro⟩
theorem cornerNode100_2019 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (2,2) (0,3) := by
  exact checkMove (k:=4) big (4,7) (2,2) (0,3) (4,7) (1,1) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_2018 big),True.intro⟩
theorem cornerNode100_2020 {n : ℕ} (big : 17<n) : Win n 4 (4,7) (2,2) (0,5) := by
  exact checkMove (k:=3) big (4,7) (2,2) (0,5) (4,7) (1,3) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1129 big),True.intro⟩
theorem cornerNode100_2022 {n : ℕ} (big : 17<n) : Win n 2 (2,5) (2,2) (0,6) := by
  simpa [Prod.swap] using (p1347 big)
theorem cornerNode100_2023 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (2,2) (0,5) := by
  exact checkMove (k:=2) big (3,6) (2,2) (0,5) (2,5) (2,2) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_2022 big),True.intro⟩
theorem cornerNode100_2024 {n : ℕ} (big : 17<n) : Win n 2 (2,6) (2,2) (0,7) := by
  exact checkMove (k:=1) big (2,6) (2,2) (0,7) (2,6) (8,8) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1191 big),True.intro⟩
theorem cornerNode100_2025 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (2,2) (0,6) := by
  exact checkMove (k:=2) big (3,6) (2,2) (0,6) (2,6) (2,2) [(0,5),(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_828 big),⟨(cornerNode100_2024 big),True.intro⟩⟩
theorem cornerNode100_2026 {n : ℕ} (big : 17<n) : Win n 4 (3,6) (2,2) (1,4) := by
  exact checkMove (k:=3) big (3,6) (2,2) (1,4) (2,6) (2,2) [(0,3),(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_826 big),⟨(liftBudget (cornerNode100_828 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_2027 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (1,1) (0,5) := by
  exact checkMove (k:=2) big (3,6) (1,1) (0,5) (3,6) (1,3) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_992 big),True.intro⟩
theorem cornerNode100_2028 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (1,1) (0,6) := by
  exact checkMove (k:=2) big (3,6) (1,1) (0,6) (3,6) (1,4) [(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_1003 big),True.intro⟩
theorem cornerNode100_2029 {n : ℕ} (big : 17<n) : Win n 2 (3,6) (1,9) (0,6) := by
  simpa [Prod.swap] using (p1396 big)
theorem cornerNode100_2030 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (1,1) (0,7) := by
  exact checkMove (k:=2) big (3,6) (1,1) (0,7) (3,6) (1,9) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_2029 big),True.intro⟩
theorem cornerNode100_2031 {n : ℕ} (big : 17<n) : Win n 4 (3,6) (2,2) (1,6) := by
  exact checkMove (k:=3) big (3,6) (2,2) (1,6) (3,6) (1,1) [(0,5),(0,6),(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_2027 big),⟨(cornerNode100_2028 big),⟨(cornerNode100_2030 big),True.intro⟩⟩⟩
theorem cornerNode100_2032 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (2,2) (1,5) := by
  exact checkMove (k:=4) big (4,7) (2,2) (1,5) (3,6) (2,2) [(0,5),(0,6),(1,4),(1,6)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2023 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_2025 big) (by decide : 3≤4)),⟨(cornerNode100_2026 big),⟨(cornerNode100_2031 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2033 {n : ℕ} (big : 17<n) : Win n 6 (4,7) (4,2) (1,4) := by
  exact checkMove (k:=5) big (4,7) (4,2) (1,4) (4,7) (2,2) [(0,3),(0,5),(1,5)]
    (by decide) (by decide) ⟨(cornerNode100_2019 big),⟨(liftBudget (cornerNode100_2020 big) (by decide : 4≤5)),⟨(cornerNode100_2032 big),True.intro⟩⟩⟩
theorem cornerNode100_2034 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (4,2) (3,4) := by
  exact checkMove (k:=4) big (4,7) (4,2) (3,4) (3,6) (4,2) [(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_220 big),True.intro⟩
theorem cornerNode100_2035 {n : ℕ} (big : 17<n) : Win n 8 (4,7) (4,4) (2,3) := by
  exact checkMove (k:=7) big (4,7) (4,4) (2,3) (4,7) (4,2) [(1,3),(1,4),(3,4)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2017 big) (by decide : 6≤7)),⟨(liftBudget (cornerNode100_2033 big) (by decide : 6≤7)),⟨(liftBudget (cornerNode100_2034 big) (by decide : 5≤7)),True.intro⟩⟩⟩
theorem cornerNode100_2036 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (4,4) (2,0) := by
  exact checkMove (k:=5) big (3,6) (4,4) (2,0) (3,6) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1828 big),True.intro⟩
theorem cornerNode100_2037 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (4,4) (3,0) := by
  exact checkMove (k:=5) big (3,6) (4,4) (3,0) (3,6) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_886 big),True.intro⟩
theorem cornerNode100_2038 {n : ℕ} (big : 17<n) : Win n 6 (2,5) (4,4) (2,1) := by
  exact checkMove (k:=5) big (2,5) (4,4) (2,1) (2,5) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_129 big),⟨(cornerNode100_137 big),⟨(cornerNode100_138 big),True.intro⟩⟩⟩
theorem cornerNode100_2039 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (4,4) (2,3) := by
  exact checkMove (k:=3) big (2,5) (4,4) (2,3) (2,5) (4,2) [(1,3)]
    (by decide) (by decide) ⟨(cornerNode100_105 big),True.intro⟩
theorem cornerNode100_2040 {n : ℕ} (big : 17<n) : Win n 4 (1,4) (4,4) (2,0) := by
  exact checkMove (k:=3) big (1,4) (4,4) (2,0) (1,4) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1825 big),True.intro⟩
theorem cornerNode100_2041 {n : ℕ} (big : 17<n) : Win n 5 (1,4) (4,4) (2,1) := by
  exact checkMove (k:=4) big (1,4) (4,4) (2,1) (1,4) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_38 big),⟨(liftBudget (cornerNode100_39 big) (by decide : 3≤4)),⟨(cornerNode100_45 big),True.intro⟩⟩⟩
theorem cornerNode100_2042 {n : ℕ} (big : 17<n) : Win n 3 (1,4) (6,1) (3,0) := by
  exact checkMove (k:=2) big (1,4) (6,1) (3,0) (1,3) (6,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1654 big),⟨(cornerNode100_1656 big),True.intro⟩⟩
theorem cornerNode100_2043 {n : ℕ} (big : 17<n) : Win n 4 (1,4) (1,1) (4,0) := by
  exact checkMove (k:=3) big (1,4) (1,1) (4,0) (1,4) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_2042 big),True.intro⟩
theorem cornerNode100_2044 {n : ℕ} (big : 17<n) : Win n 5 (1,4) (4,4) (3,0) := by
  exact checkMove (k:=4) big (1,4) (4,4) (3,0) (1,4) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2043 big),True.intro⟩
theorem cornerNode100_2045 {n : ℕ} (big : 17<n) : Win n 5 (1,4) (4,4) (3,2) := by
  exact checkMove (k:=4) big (1,4) (4,4) (3,2) (1,3) (4,4) [(2,1),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_1675 big),⟨(cornerNode100_1678 big),True.intro⟩⟩
theorem cornerNode100_2046 {n : ℕ} (big : 17<n) : Win n 6 (2,5) (4,4) (3,1) := by
  exact checkMove (k:=5) big (2,5) (4,4) (3,1) (1,4) (4,4) [(2,0),(2,1),(3,0),(3,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2040 big) (by decide : 4≤5)),⟨(cornerNode100_2041 big),⟨(cornerNode100_2044 big),⟨(cornerNode100_2045 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2047 {n : ℕ} (big : 17<n) : Win n 7 (3,6) (4,4) (3,2) := by
  exact checkMove (k:=6) big (3,6) (4,4) (3,2) (2,5) (4,4) [(2,1),(2,3),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_2038 big),⟨(liftBudget (cornerNode100_2039 big) (by decide : 4≤6)),⟨(cornerNode100_2046 big),True.intro⟩⟩⟩
theorem cornerNode100_2048 {n : ℕ} (big : 17<n) : Win n 8 (4,7) (4,4) (3,1) := by
  exact checkMove (k:=7) big (4,7) (4,4) (3,1) (3,6) (4,4) [(2,0),(2,1),(3,0),(3,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2036 big) (by decide : 6≤7)),⟨(cornerNode100_1823 big),⟨(liftBudget (cornerNode100_2037 big) (by decide : 6≤7)),⟨(cornerNode100_2047 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2049 {n : ℕ} (big : 17<n) : Win n 9 (4,7) (2,6) (3,2) := by
  exact checkMove (k:=8) big (4,7) (2,6) (3,2) (4,7) (4,4) [(2,1),(2,3),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_2000 big),⟨(cornerNode100_2035 big),⟨(cornerNode100_2048 big),True.intro⟩⟩⟩
theorem cornerNode100_2050 {n : ℕ} (big : 17<n) : Win n 9 (4,7) (2,6) (3,3) := by
  exact checkMove (k:=8) big (4,7) (2,6) (3,3) (3,6) (2,6) [(3,2),(3,4),(4,2),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_1841 big),⟨(liftBudget (cornerNode100_1845 big) (by decide : 6≤8)),⟨(cornerNode100_1951 big),⟨(cornerNode100_1962 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2051 {n : ℕ} (big : 17<n) : Win n 7 (4,7) (4,6) (2,3) := by
  exact checkMove (k:=6) big (4,7) (4,6) (2,3) (4,7) (4,2) [(1,3),(1,4),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_2017 big),⟨(cornerNode100_2033 big),⟨(liftBudget (cornerNode100_2034 big) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem cornerNode100_2052 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (4,4) (1,5) := by
  exact checkMove (k:=4) big (4,7) (4,4) (1,5) (3,6) (4,4) [(0,5),(0,6),(1,6)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1000 big) (by decide : 2≤4)),⟨(cornerNode100_1004 big),⟨(cornerNode100_1007 big),True.intro⟩⟩⟩
theorem cornerNode100_2053 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (2,4) (1,6) := by
  exact checkMove (k:=2) big (3,6) (2,4) (1,6) (3,6) (1,4) [(0,6),(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_1006 big),⟨(cornerNode100_1003 big),True.intro⟩⟩
theorem cornerNode100_2054 {n : ℕ} (big : 17<n) : Win n 4 (4,7) (2,4) (0,5) := by
  exact checkMove (k:=3) big (4,7) (2,4) (0,5) (3,6) (2,4) [(1,6)]
    (by decide) (by decide) ⟨(cornerNode100_2053 big),True.intro⟩
theorem cornerNode100_2055 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (2,4) (0,7) := by
  exact checkMove (k:=4) big (4,7) (2,4) (0,7) (4,7) (1,5) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_1136 big),True.intro⟩
theorem cornerNode100_2057 {n : ℕ} (big : 17<n) : Win n 2 (2,7) (2,4) (0,8) := by
  simpa [Prod.swap] using (swapWin (p1141 big))
theorem cornerNode100_2058 {n : ℕ} (big : 17<n) : Win n 3 (3,7) (2,4) (0,7) := by
  simpa [Prod.swap] using (swapWin (p1142 big))
theorem cornerNode100_2059 {n : ℕ} (big : 17<n) : Win n 3 (3,7) (2,9) (1,7) := by
  exact checkMove (k:=2) big (3,7) (2,9) (1,7) (3,7) (1,9) [(0,6),(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_1151 big),⟨(cornerNode100_1156 big),True.intro⟩⟩
theorem cornerNode100_2060 {n : ℕ} (big : 17<n) : Win n 4 (3,7) (2,4) (0,8) := by
  exact checkMove (k:=3) big (3,7) (2,4) (0,8) (3,7) (2,9) [(1,7)]
    (by decide) (by decide) ⟨(cornerNode100_2059 big),True.intro⟩
theorem cornerNode100_2061 {n : ℕ} (big : 17<n) : Win n 3 (3,7) (2,4) (1,6) := by
  exact checkMove (k:=2) big (3,7) (2,4) (1,6) (3,7) (1,4) [(0,6),(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_1968 big),⟨(cornerNode100_1798 big),True.intro⟩⟩
theorem cornerNode100_2064 {n : ℕ} (big : 17<n) : Win n 3 (3,7) (2,10) (0,7) := by
  simpa [Prod.swap] using (swapWin (p1146 big))
theorem cornerNode100_2065 {n : ℕ} (big : 17<n) : Win n 1 (2,8) (1,11) (0,7) := by
  simpa [Prod.swap] using (p1379 big)
theorem cornerNode100_2066 {n : ℕ} (big : 17<n) : Win n 1 (2,8) (1,11) (0,9) := by
  simpa [Prod.swap] using (p1380 big)
theorem cornerNode100_2067 {n : ℕ} (big : 17<n) : Win n 2 (3,7) (1,11) (0,8) := by
  exact checkMove (k:=1) big (3,7) (1,11) (0,8) (2,8) (1,11) [(0,7),(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_2065 big),⟨(cornerNode100_2066 big),True.intro⟩⟩
theorem cornerNode100_2068 {n : ℕ} (big : 17<n) : Win n 3 (3,7) (2,10) (0,9) := by
  exact checkMove (k:=2) big (3,7) (2,10) (0,9) (3,7) (1,11) [(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_2067 big),True.intro⟩
theorem cornerNode100_2069 {n : ℕ} (big : 17<n) : Win n 3 (3,7) (2,10) (1,7) := by
  exact checkMove (k:=2) big (3,7) (2,10) (1,7) (3,7) (1,9) [(0,6),(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_1151 big),⟨(cornerNode100_1156 big),True.intro⟩⟩
theorem cornerNode100_2070 {n : ℕ} (big : 17<n) : Win n 4 (3,7) (2,4) (1,8) := by
  exact checkMove (k:=3) big (3,7) (2,4) (1,8) (3,7) (2,10) [(0,7),(0,9),(1,7)]
    (by decide) (by decide) ⟨(cornerNode100_2064 big),⟨(cornerNode100_2068 big),⟨(cornerNode100_2069 big),True.intro⟩⟩⟩
theorem cornerNode100_2071 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (2,4) (1,7) := by
  exact checkMove (k:=4) big (4,7) (2,4) (1,7) (3,7) (2,4) [(0,7),(0,8),(1,6),(1,8)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2058 big) (by decide : 3≤4)),⟨(cornerNode100_2060 big),⟨(liftBudget (cornerNode100_2061 big) (by decide : 3≤4)),⟨(cornerNode100_2070 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2072 {n : ℕ} (big : 17<n) : Win n 6 (4,7) (4,4) (1,6) := by
  exact checkMove (k:=5) big (4,7) (4,4) (1,6) (4,7) (2,4) [(0,5),(0,7),(1,7)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2054 big) (by decide : 4≤5)),⟨(cornerNode100_2055 big),⟨(cornerNode100_2071 big),True.intro⟩⟩⟩
theorem cornerNode100_2073 {n : ℕ} (big : 17<n) : Win n 7 (4,7) (4,6) (2,5) := by
  exact checkMove (k:=6) big (4,7) (4,6) (2,5) (4,7) (4,4) [(1,5),(1,6)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2052 big) (by decide : 5≤6)),⟨(cornerNode100_2072 big),True.intro⟩⟩
theorem cornerNode100_2074 {n : ℕ} (big : 17<n) : Win n 6 (4,7) (4,1) (2,2) := by
  exact checkMove (k:=5) big (4,7) (4,1) (2,2) (3,6) (4,1) [(1,2),(1,3),(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_914 big),⟨(cornerNode100_919 big),⟨(cornerNode100_920 big),True.intro⟩⟩⟩
theorem cornerNode100_2075 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (3,2) (1,3) := by
  exact checkMove (k:=4) big (4,7) (3,2) (1,3) (3,6) (3,2) [(0,3),(0,4),(2,4)]
    (by decide) (by decide) ⟨(cornerNode100_916 big),⟨(cornerNode100_917 big),⟨(cornerNode100_918 big),True.intro⟩⟩⟩
theorem cornerNode100_2076 {n : ℕ} (big : 17<n) : Win n 2 (2,6) (3,2) (0,7) := by
  exact checkMove (k:=1) big (2,6) (3,2) (0,7) (2,6) (3,8) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1075 big),True.intro⟩
theorem cornerNode100_2077 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (3,2) (0,6) := by
  exact checkMove (k:=2) big (3,6) (3,2) (0,6) (2,6) (3,2) [(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_2076 big),True.intro⟩
theorem cornerNode100_2078 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (3,2) (1,6) := by
  exact checkMove (k:=2) big (3,6) (3,2) (1,6) (3,6) (1,4) [(0,6),(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_1006 big),⟨(cornerNode100_1003 big),True.intro⟩⟩
theorem cornerNode100_2079 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (3,2) (1,5) := by
  exact checkMove (k:=4) big (4,7) (3,2) (1,5) (3,6) (3,2) [(0,4),(0,6),(1,6),(2,4)]
    (by decide) (by decide) ⟨(cornerNode100_917 big),⟨(liftBudget (cornerNode100_2077 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_2078 big) (by decide : 3≤4)),⟨(cornerNode100_918 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2080 {n : ℕ} (big : 17<n) : Win n 4 (3,7) (3,2) (1,5) := by
  exact checkMove (k:=3) big (3,7) (3,2) (1,5) (3,7) (3,4) [(0,5),(0,6)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1965 big) (by decide : 2≤3)),⟨(cornerNode100_1966 big),True.intro⟩⟩
theorem cornerNode100_2081 {n : ℕ} (big : 17<n) : Win n 3 (3,7) (3,2) (1,6) := by
  exact checkMove (k:=2) big (3,7) (3,2) (1,6) (3,7) (1,4) [(0,6),(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_1968 big),⟨(cornerNode100_1798 big),True.intro⟩⟩
theorem cornerNode100_2082 {n : ℕ} (big : 17<n) : Win n 5 (4,7) (3,2) (2,5) := by
  exact checkMove (k:=4) big (4,7) (3,2) (2,5) (3,7) (3,2) [(1,5),(1,6),(2,4)]
    (by decide) (by decide) ⟨(cornerNode100_2080 big),⟨(liftBudget (cornerNode100_2081 big) (by decide : 3≤4)),⟨(cornerNode100_1802 big),True.intro⟩⟩⟩
theorem cornerNode100_2083 {n : ℕ} (big : 17<n) : Win n 6 (4,7) (4,1) (2,4) := by
  exact checkMove (k:=5) big (4,7) (4,1) (2,4) (4,7) (3,2) [(1,3),(1,5),(2,5)]
    (by decide) (by decide) ⟨(cornerNode100_2075 big),⟨(cornerNode100_2079 big),⟨(cornerNode100_2082 big),True.intro⟩⟩⟩
theorem cornerNode100_2084 {n : ℕ} (big : 17<n) : Win n 5 (3,6) (4,1) (2,4) := by
  exact checkMove (k:=4) big (3,6) (4,1) (2,4) (3,6) (3,2) [(1,3),(1,5)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2009 big) (by decide : 3≤4)),⟨(cornerNode100_2015 big),True.intro⟩⟩
theorem cornerNode100_2085 {n : ℕ} (big : 17<n) : Win n 6 (4,7) (4,1) (3,4) := by
  exact checkMove (k:=5) big (4,7) (4,1) (3,4) (3,6) (4,1) [(2,4),(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_2084 big),⟨(cornerNode100_920 big),True.intro⟩⟩
theorem cornerNode100_2086 {n : ℕ} (big : 17<n) : Win n 7 (4,7) (4,6) (3,3) := by
  exact checkMove (k:=6) big (4,7) (4,6) (3,3) (4,7) (4,1) [(2,2),(2,4),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_2074 big),⟨(cornerNode100_2083 big),⟨(cornerNode100_2085 big),True.intro⟩⟩⟩
theorem cornerNode100_2087 {n : ℕ} (big : 17<n) : Win n 8 (4,7) (2,6) (3,4) := by
  exact checkMove (k:=7) big (4,7) (2,6) (3,4) (4,7) (4,6) [(2,3),(2,5),(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_2051 big),⟨(cornerNode100_2073 big),⟨(cornerNode100_2086 big),True.intro⟩⟩⟩
theorem cornerNode100_2088 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (7,1) (0,0) := by
  exact checkMove (k:=3) big (3,5) (7,1) (0,0) (2,4) (7,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1540 big),True.intro⟩
theorem cornerNode100_2089 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (7,1) (2,0) := by
  exact checkMove (k:=3) big (3,5) (7,1) (2,0) (2,4) (7,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1540 big),⟨(cornerNode100_1542 big),True.intro⟩⟩
theorem cornerNode100_2090 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (7,1) (1,0) := by
  exact checkMove (k:=4) big (4,6) (7,1) (1,0) (3,5) (7,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_2088 big),⟨(cornerNode100_2089 big),True.intro⟩⟩
theorem cornerNode100_2091 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (7,1) (4,0) := by
  exact checkMove (k:=3) big (3,5) (7,1) (4,0) (2,4) (7,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1542 big),⟨(cornerNode100_1545 big),True.intro⟩⟩
theorem cornerNode100_2092 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (7,1) (3,0) := by
  exact checkMove (k:=4) big (4,6) (7,1) (3,0) (3,5) (7,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2089 big),⟨(cornerNode100_2091 big),True.intro⟩⟩
theorem cornerNode100_2093 {n : ℕ} (big : 17<n) : Win n 6 (5,7) (7,1) (2,0) := by
  exact checkMove (k:=5) big (5,7) (7,1) (2,0) (4,6) (7,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_2090 big),⟨(cornerNode100_2092 big),True.intro⟩⟩
theorem cornerNode100_2094 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (7,1) (5,0) := by
  exact checkMove (k:=4) big (4,6) (7,1) (5,0) (3,5) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2091 big),True.intro⟩
theorem cornerNode100_2095 {n : ℕ} (big : 17<n) : Win n 6 (5,7) (7,1) (4,0) := by
  exact checkMove (k:=5) big (5,7) (7,1) (4,0) (4,6) (7,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2092 big),⟨(cornerNode100_2094 big),True.intro⟩⟩
theorem cornerNode100_2096 {n : ℕ} (big : 17<n) : Win n 7 (5,7) (2,6) (3,0) := by
  exact checkMove (k:=6) big (5,7) (2,6) (3,0) (5,7) (7,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2093 big),⟨(cornerNode100_2095 big),True.intro⟩⟩
theorem cornerNode100_2097 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (3,1) (1,0) := by
  exact checkMove (k:=4) big (4,6) (3,1) (1,0) (3,5) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_286 big),True.intro⟩
theorem cornerNode100_2098 {n : ℕ} (big : 17<n) : Win n 6 (5,7) (3,1) (0,0) := by
  exact checkMove (k:=5) big (5,7) (3,1) (0,0) (4,6) (3,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_2097 big),True.intro⟩
theorem cornerNode100_2099 {n : ℕ} (big : 17<n) : Win n 7 (5,7) (4,1) (1,0) := by
  exact checkMove (k:=6) big (5,7) (4,1) (1,0) (5,7) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_2098 big),True.intro⟩
theorem cornerNode100_2100 {n : ℕ} (big : 17<n) : Win n 8 (5,7) (4,4) (2,0) := by
  exact checkMove (k:=7) big (5,7) (4,4) (2,0) (5,7) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_2099 big),True.intro⟩
theorem cornerNode100_2101 {n : ℕ} (big : 17<n) : Win n 7 (5,7) (3,3) (1,0) := by
  exact checkMove (k:=6) big (5,7) (3,3) (1,0) (5,7) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_2098 big),True.intro⟩
theorem cornerNode100_2102 {n : ℕ} (big : 17<n) : Win n 3 (2,4) (1,3) (0,0) := by
  exact checkMove (k:=2) big (2,4) (1,3) (0,0) (2,3) (1,3) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_336 big),True.intro⟩
theorem cornerNode100_2103 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (1,3) (0,1) := by
  exact checkMove (k:=3) big (3,5) (1,3) (0,1) (2,4) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_2102 big),True.intro⟩
theorem cornerNode100_2104 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (1,3) (0,0) := by
  exact checkMove (k:=4) big (4,6) (1,3) (0,0) (3,5) (1,3) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_2103 big),True.intro⟩
theorem cornerNode100_2105 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (3,3) (0,1) := by
  exact checkMove (k:=5) big (4,6) (3,3) (0,1) (4,6) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_2104 big),True.intro⟩
theorem cornerNode100_2106 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (3,3) (0,2) := by
  exact checkMove (k:=5) big (4,6) (3,3) (0,2) (3,5) (3,3) [(0,1),(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_271 big),⟨(cornerNode100_294 big),True.intro⟩⟩
theorem cornerNode100_2107 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (3,3) (2,1) := by
  exact checkMove (k:=5) big (4,6) (3,3) (2,1) (3,5) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_287 big),⟨(cornerNode100_294 big),⟨(cornerNode100_295 big),True.intro⟩⟩⟩
theorem cornerNode100_2108 {n : ℕ} (big : 17<n) : Win n 7 (5,7) (3,3) (1,2) := by
  exact checkMove (k:=6) big (5,7) (3,3) (1,2) (4,6) (3,3) [(0,1),(0,2),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_2105 big),⟨(cornerNode100_2106 big),⟨(cornerNode100_2107 big),True.intro⟩⟩⟩
theorem cornerNode100_2109 {n : ℕ} (big : 17<n) : Win n 7 (5,7) (3,3) (2,0) := by
  exact checkMove (k:=6) big (5,7) (3,3) (2,0) (4,6) (3,3) [(1,0),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_267 big),⟨(cornerNode100_2107 big),True.intro⟩⟩
theorem cornerNode100_2110 {n : ℕ} (big : 17<n) : Win n 8 (5,7) (4,4) (2,1) := by
  exact checkMove (k:=7) big (5,7) (4,4) (2,1) (5,7) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_2101 big),⟨(cornerNode100_2108 big),⟨(cornerNode100_2109 big),True.intro⟩⟩⟩
theorem cornerNode100_2111 {n : ℕ} (big : 17<n) : Win n 5 (5,6) (2,1) (4,0) := by
  exact checkMove (k:=4) big (5,6) (2,1) (4,0) (4,5) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_900 big),True.intro⟩
theorem cornerNode100_2112 {n : ℕ} (big : 17<n) : Win n 3 (7,4) (2,1) (6,0) := by
  exact checkMove (k:=2) big (7,4) (2,1) (6,0) (6,3) (2,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_533 big),⟨(cornerNode100_536 big),True.intro⟩⟩
theorem cornerNode100_2113 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (2,1) (7,0) := by
  exact checkMove (k:=1) big (8,3) (2,1) (7,0) (7,2) (2,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_534 big),⟨(cornerNode100_535 big),True.intro⟩⟩
theorem cornerNode100_2114 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (2,1) (8,0) := by
  exact checkMove (k:=0) big (9,2) (2,1) (8,0) (9,2) (8,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2115 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (2,1) (10,0) := by
  exact checkMove (k:=0) big (9,2) (2,1) (10,0) (9,2) (10,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2116 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (2,1) (9,0) := by
  exact checkMove (k:=1) big (8,3) (2,1) (9,0) (9,2) (2,1) [(8,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_2114 big),⟨(cornerNode100_2115 big),True.intro⟩⟩
theorem cornerNode100_2117 {n : ℕ} (big : 17<n) : Win n 3 (7,4) (2,1) (8,0) := by
  exact checkMove (k:=2) big (7,4) (2,1) (8,0) (8,3) (2,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2113 big),⟨(cornerNode100_2116 big),True.intro⟩⟩
theorem cornerNode100_2118 {n : ℕ} (big : 17<n) : Win n 4 (6,5) (2,1) (7,0) := by
  exact checkMove (k:=3) big (6,5) (2,1) (7,0) (7,4) (2,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2112 big),⟨(cornerNode100_2117 big),True.intro⟩⟩
theorem cornerNode100_2119 {n : ℕ} (big : 17<n) : Win n 5 (5,6) (2,1) (6,0) := by
  exact checkMove (k:=4) big (5,6) (2,1) (6,0) (6,5) (2,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_614 big),⟨(cornerNode100_2118 big),True.intro⟩⟩
theorem cornerNode100_2120 {n : ℕ} (big : 17<n) : Win n 6 (5,7) (2,1) (5,0) := by
  exact checkMove (k:=5) big (5,7) (2,1) (5,0) (5,6) (2,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_2111 big),⟨(cornerNode100_2119 big),True.intro⟩⟩
theorem cornerNode100_2121 {n : ℕ} (big : 17<n) : Win n 7 (5,7) (1,1) (4,0) := by
  exact checkMove (k:=6) big (5,7) (1,1) (4,0) (5,7) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2120 big),True.intro⟩
theorem cornerNode100_2122 {n : ℕ} (big : 17<n) : Win n 8 (5,7) (4,4) (3,0) := by
  exact checkMove (k:=7) big (5,7) (4,4) (3,0) (5,7) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2121 big),True.intro⟩
theorem cornerNode100_2123 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (4,4) (2,1) := by
  exact checkMove (k:=6) big (4,6) (4,4) (2,1) (4,6) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_267 big),⟨(cornerNode100_284 big),⟨(cornerNode100_288 big),True.intro⟩⟩⟩
theorem cornerNode100_2124 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (4,4) (2,3) := by
  exact checkMove (k:=5) big (4,6) (4,4) (2,3) (4,6) (4,2) [(1,3),(1,4),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_312 big),⟨(cornerNode100_314 big),⟨(cornerNode100_315 big),True.intro⟩⟩⟩
theorem cornerNode100_2125 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (4,1) (1,0) := by
  exact checkMove (k:=4) big (3,5) (4,1) (1,0) (3,5) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_286 big),True.intro⟩
theorem cornerNode100_2126 {n : ℕ} (big : 17<n) : Win n 6 (3,5) (4,4) (2,0) := by
  exact checkMove (k:=5) big (3,5) (4,4) (2,0) (3,5) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_2125 big),True.intro⟩
theorem cornerNode100_2127 {n : ℕ} (big : 17<n) : Win n 6 (3,5) (4,4) (2,1) := by
  exact checkMove (k:=5) big (3,5) (4,4) (2,1) (3,5) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_287 big),⟨(cornerNode100_294 big),⟨(cornerNode100_295 big),True.intro⟩⟩⟩
theorem cornerNode100_2128 {n : ℕ} (big : 17<n) : Win n 6 (3,5) (4,4) (3,0) := by
  exact checkMove (k:=5) big (3,5) (4,4) (3,0) (3,5) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2001 big) (by decide : 4≤5)),True.intro⟩
theorem cornerNode100_2129 {n : ℕ} (big : 17<n) : Win n 5 (2,4) (4,4) (2,1) := by
  exact checkMove (k:=4) big (2,4) (4,4) (2,1) (2,4) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_278 big),⟨(liftBudget (cornerNode100_279 big) (by decide : 3≤4)),⟨(cornerNode100_282 big),True.intro⟩⟩⟩
theorem cornerNode100_2130 {n : ℕ} (big : 17<n) : Win n 5 (2,4) (4,4) (3,1) := by
  exact checkMove (k:=4) big (2,4) (4,4) (3,1) (2,3) (4,4) [(2,0),(2,1),(3,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1896 big) (by decide : 3≤4)),⟨(cornerNode100_1897 big),⟨(liftBudget (cornerNode100_1898 big) (by decide : 2≤4)),True.intro⟩⟩⟩
theorem cornerNode100_2131 {n : ℕ} (big : 17<n) : Win n 6 (3,5) (4,4) (3,2) := by
  exact checkMove (k:=5) big (3,5) (4,4) (3,2) (2,4) (4,4) [(2,1),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_2129 big),⟨(cornerNode100_2130 big),True.intro⟩⟩
theorem cornerNode100_2132 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (4,4) (3,1) := by
  exact checkMove (k:=6) big (4,6) (4,4) (3,1) (3,5) (4,4) [(2,0),(2,1),(3,0),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_2126 big),⟨(cornerNode100_2127 big),⟨(cornerNode100_2128 big),⟨(cornerNode100_2131 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2133 {n : ℕ} (big : 17<n) : Win n 8 (5,7) (4,4) (3,2) := by
  exact checkMove (k:=7) big (5,7) (4,4) (3,2) (4,6) (4,4) [(2,1),(2,3),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_2123 big),⟨(liftBudget (cornerNode100_2124 big) (by decide : 6≤7)),⟨(cornerNode100_2132 big),True.intro⟩⟩⟩
theorem cornerNode100_2134 {n : ℕ} (big : 17<n) : Win n 9 (5,7) (2,6) (3,1) := by
  exact checkMove (k:=8) big (5,7) (2,6) (3,1) (5,7) (4,4) [(2,0),(2,1),(3,0),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_2100 big),⟨(cornerNode100_2110 big),⟨(cornerNode100_2122 big),⟨(cornerNode100_2133 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2135 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (2,4) (0,1) := by
  exact checkMove (k:=5) big (4,6) (2,4) (0,1) (4,6) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_2104 big),True.intro⟩
theorem cornerNode100_2136 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (1,5) (0,2) := by
  exact checkMove (k:=4) big (4,6) (1,5) (0,2) (4,6) (1,0) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_952 big),True.intro⟩
theorem cornerNode100_2137 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (2,4) (0,3) := by
  exact checkMove (k:=5) big (4,6) (2,4) (0,3) (4,6) (1,5) [(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_2136 big),True.intro⟩
theorem cornerNode100_2138 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (2,4) (0,0) := by
  exact checkMove (k:=4) big (3,5) (2,4) (0,0) (3,5) (1,3) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_2103 big),True.intro⟩
theorem cornerNode100_2139 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (2,4) (0,1) := by
  exact checkMove (k:=4) big (3,5) (2,4) (0,1) (3,5) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_270 big),True.intro⟩
theorem cornerNode100_2140 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (2,4) (1,0) := by
  exact checkMove (k:=4) big (3,5) (2,4) (1,0) (3,5) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_257 big),⟨(cornerNode100_259 big),True.intro⟩⟩
theorem cornerNode100_2141 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (2,4) (0,1) := by
  exact checkMove (k:=3) big (3,4) (2,4) (0,1) (3,4) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_337 big),True.intro⟩
theorem cornerNode100_2142 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (1,5) (0,2) := by
  exact checkMove (k:=2) big (3,4) (1,5) (0,2) (3,4) (1,0) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_1030 big),True.intro⟩
theorem cornerNode100_2143 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (2,4) (0,3) := by
  exact checkMove (k:=3) big (3,4) (2,4) (0,3) (3,4) (1,5) [(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_2142 big),True.intro⟩
theorem cornerNode100_2144 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (2,4) (0,0) := by
  exact checkMove (k:=1) big (2,3) (2,4) (0,0) (1,2) (2,4) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1664 big),True.intro⟩
theorem cornerNode100_2145 {n : ℕ} (big : 17<n) : Win n 3 (2,3) (2,4) (0,1) := by
  exact checkMove (k:=2) big (2,3) (2,4) (0,1) (2,3) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_268 big),True.intro⟩
theorem cornerNode100_2146 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (2,4) (0,0) := by
  exact checkMove (k:=0) big (1,2) (2,4) (0,0) (1,2) (2,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2147 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (2,4) (1,0) := by
  exact checkMove (k:=1) big (2,3) (2,4) (1,0) (1,2) (2,4) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_2146 big),True.intro⟩
theorem cornerNode100_2148 {n : ℕ} (big : 17<n) : Win n 2 (2,2) (2,4) (1,0) := by
  exact checkMove (k:=1) big (2,2) (2,4) (1,0) (1,2) (2,4) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_2146 big),True.intro⟩
theorem cornerNode100_2149 {n : ℕ} (big : 17<n) : Win n 2 (2,2) (2,4) (3,0) := by
  exact checkMove (k:=1) big (2,2) (2,4) (3,0) (2,2) (4,4) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_495 big),True.intro⟩
theorem cornerNode100_2150 {n : ℕ} (big : 17<n) : Win n 3 (2,3) (2,4) (2,0) := by
  exact checkMove (k:=2) big (2,3) (2,4) (2,0) (2,2) (2,4) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_2148 big),⟨(cornerNode100_2149 big),True.intro⟩⟩
theorem cornerNode100_2151 {n : ℕ} (big : 17<n) : Win n 3 (2,3) (2,4) (2,1) := by
  exact checkMove (k:=2) big (2,3) (2,4) (2,1) (2,3) (5,1) [(1,0),(2,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_208 big),⟨(cornerNode100_158 big),⟨(cornerNode100_161 big),True.intro⟩⟩⟩
theorem cornerNode100_2152 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (2,4) (1,1) := by
  exact checkMove (k:=3) big (3,4) (2,4) (1,1) (2,3) (2,4) [(0,0),(0,1),(1,0),(2,0),(2,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2144 big) (by decide : 2≤3)),⟨(cornerNode100_2145 big),⟨(liftBudget (cornerNode100_2147 big) (by decide : 2≤3)),⟨(cornerNode100_2150 big),⟨(cornerNode100_2151 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_2153 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (2,4) (1,2) := by
  exact checkMove (k:=4) big (3,5) (2,4) (1,2) (3,4) (2,4) [(0,1),(0,3),(1,1)]
    (by decide) (by decide) ⟨(cornerNode100_2141 big),⟨(cornerNode100_2143 big),⟨(cornerNode100_2152 big),True.intro⟩⟩⟩
theorem cornerNode100_2154 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (2,4) (1,1) := by
  exact checkMove (k:=5) big (4,6) (2,4) (1,1) (3,5) (2,4) [(0,0),(0,1),(1,0),(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_2138 big),⟨(cornerNode100_2139 big),⟨(cornerNode100_2140 big),⟨(cornerNode100_2153 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2155 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (4,4) (1,2) := by
  exact checkMove (k:=6) big (4,6) (4,4) (1,2) (4,6) (2,4) [(0,1),(0,3),(1,1)]
    (by decide) (by decide) ⟨(cornerNode100_2135 big),⟨(cornerNode100_2137 big),⟨(cornerNode100_2154 big),True.intro⟩⟩⟩
theorem cornerNode100_2156 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (1,4) (1,0) := by
  exact checkMove (k:=0) big (1,2) (1,4) (1,0) (1,2) (5,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2157 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (1,4) (0,0) := by
  exact checkMove (k:=1) big (2,3) (1,4) (0,0) (1,2) (1,4) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_2156 big),True.intro⟩
theorem cornerNode100_2158 {n : ℕ} (big : 17<n) : Win n 1 (2,3) (1,4) (0,2) := by
  exact checkMove (k:=0) big (2,3) (1,4) (0,2) (2,3) (1,2) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2159 {n : ℕ} (big : 17<n) : Win n 3 (2,4) (1,4) (0,1) := by
  exact checkMove (k:=2) big (2,4) (1,4) (0,1) (2,3) (1,4) [(0,0),(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_2157 big),⟨(liftBudget (cornerNode100_2158 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_2160 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (1,4) (0,0) := by
  exact checkMove (k:=3) big (3,5) (1,4) (0,0) (2,4) (1,4) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_2159 big),True.intro⟩
theorem cornerNode100_2161 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (1,4) (0,2) := by
  exact checkMove (k:=3) big (3,5) (1,4) (0,2) (2,4) (1,4) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_2159 big),True.intro⟩
theorem cornerNode100_2162 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (1,4) (0,1) := by
  exact checkMove (k:=4) big (4,6) (1,4) (0,1) (3,5) (1,4) [(0,0),(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_2160 big),⟨(cornerNode100_2161 big),True.intro⟩⟩
theorem cornerNode100_2163 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (3,4) (0,2) := by
  exact checkMove (k:=5) big (4,6) (3,4) (0,2) (4,6) (1,4) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_2162 big),True.intro⟩
theorem cornerNode100_2164 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (1,4) (0,0) := by
  exact checkMove (k:=0) big (2,2) (1,4) (0,0) (2,2) (1,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2165 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (1,4) (0,2) := by
  exact checkMove (k:=0) big (2,2) (1,4) (0,2) (2,2) (0,4) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2166 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (1,4) (0,1) := by
  exact checkMove (k:=1) big (2,3) (1,4) (0,1) (2,2) (1,4) [(0,0),(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_2164 big),⟨(cornerNode100_2165 big),True.intro⟩⟩
theorem cornerNode100_2167 {n : ℕ} (big : 17<n) : Win n 3 (2,4) (1,4) (0,0) := by
  exact checkMove (k:=2) big (2,4) (1,4) (0,0) (2,3) (1,4) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_2166 big),True.intro⟩
theorem cornerNode100_2168 {n : ℕ} (big : 17<n) : Win n 2 (2,4) (1,4) (0,2) := by
  exact checkMove (k:=1) big (2,4) (1,4) (0,2) (2,4) (1,0) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_835 big),True.intro⟩
theorem cornerNode100_2169 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (1,4) (0,1) := by
  exact checkMove (k:=3) big (3,5) (1,4) (0,1) (2,4) (1,4) [(0,0),(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_2167 big),⟨(liftBudget (cornerNode100_2168 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_2170 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (3,4) (0,2) := by
  exact checkMove (k:=4) big (3,5) (3,4) (0,2) (3,5) (1,4) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_2169 big),True.intro⟩
theorem cornerNode100_2171 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (3,4) (1,3) := by
  exact checkMove (k:=3) big (3,5) (3,4) (1,3) (3,5) (3,2) [(0,3),(0,4)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_297 big) (by decide : 2≤3)),⟨(cornerNode100_299 big),True.intro⟩⟩
theorem cornerNode100_2172 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (3,4) (0,3) := by
  exact checkMove (k:=5) big (4,6) (3,4) (0,3) (3,5) (3,4) [(0,2),(1,3)]
    (by decide) (by decide) ⟨(cornerNode100_2170 big),⟨(liftBudget (cornerNode100_2171 big) (by decide : 4≤5)),True.intro⟩⟩
theorem cornerNode100_2173 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (3,0) (0,1) := by
  exact checkMove (k:=3) big (3,5) (3,0) (0,1) (2,4) (3,0) [(0,2),(1,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_836 big) (by decide : 2≤3)),⟨(cornerNode100_837 big),True.intro⟩⟩
theorem cornerNode100_2174 {n : ℕ} (big : 17<n) : Win n 3 (3,5) (1,0) (0,3) := by
  exact checkMove (k:=2) big (3,5) (1,0) (0,3) (3,5) (1,1) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_274 big),True.intro⟩
theorem cornerNode100_2175 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (3,0) (0,2) := by
  exact checkMove (k:=3) big (3,5) (3,0) (0,2) (3,5) (1,0) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_2174 big),True.intro⟩
theorem cornerNode100_2176 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (3,0) (2,2) := by
  exact checkMove (k:=3) big (3,5) (3,0) (2,2) (2,4) (3,0) [(1,1)]
    (by decide) (by decide) ⟨(cornerNode100_837 big),True.intro⟩
theorem cornerNode100_2177 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (3,4) (1,1) := by
  exact checkMove (k:=4) big (3,5) (3,4) (1,1) (3,5) (3,0) [(0,1),(0,2),(2,2)]
    (by decide) (by decide) ⟨(cornerNode100_2173 big),⟨(cornerNode100_2175 big),⟨(cornerNode100_2176 big),True.intro⟩⟩⟩
theorem cornerNode100_2178 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (3,4) (1,0) := by
  exact checkMove (k:=3) big (2,4) (3,4) (1,0) (2,4) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_264 big),True.intro⟩
theorem cornerNode100_2179 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (3,4) (1,1) := by
  exact checkMove (k:=3) big (2,4) (3,4) (1,1) (2,4) (3,1) [(0,0),(0,2),(1,0),(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_264 big),⟨(liftBudget (cornerNode100_79 big) (by decide : 2≤3)),⟨(cornerNode100_285 big),⟨(cornerNode100_980 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2180 {n : ℕ} (big : 17<n) : Win n 3 (2,4) (0,1) (3,0) := by
  exact checkMove (k:=2) big (2,4) (0,1) (3,0) (3,3) (0,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1220 big),⟨(cornerNode100_1223 big),True.intro⟩⟩
theorem cornerNode100_2181 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (3,4) (2,0) := by
  exact checkMove (k:=3) big (2,4) (3,4) (2,0) (2,4) (0,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_2180 big),True.intro⟩
theorem cornerNode100_2182 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (3,4) (2,2) := by
  exact checkMove (k:=3) big (2,4) (3,4) (2,2) (2,4) (3,0) [(1,1)]
    (by decide) (by decide) ⟨(cornerNode100_837 big),True.intro⟩
theorem cornerNode100_2183 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (3,4) (2,1) := by
  exact checkMove (k:=4) big (3,5) (3,4) (2,1) (2,4) (3,4) [(1,0),(1,1),(2,0),(2,2)]
    (by decide) (by decide) ⟨(cornerNode100_2178 big),⟨(cornerNode100_2179 big),⟨(cornerNode100_2181 big),⟨(cornerNode100_2182 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2184 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (3,4) (2,2) := by
  exact checkMove (k:=5) big (4,6) (3,4) (2,2) (3,5) (3,4) [(1,1),(1,3),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_2177 big),⟨(liftBudget (cornerNode100_2171 big) (by decide : 4≤5)),⟨(cornerNode100_2183 big),True.intro⟩⟩⟩
theorem cornerNode100_2185 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (4,4) (1,3) := by
  exact checkMove (k:=6) big (4,6) (4,4) (1,3) (4,6) (3,4) [(0,2),(0,3),(2,2)]
    (by decide) (by decide) ⟨(cornerNode100_2163 big),⟨(cornerNode100_2172 big),⟨(cornerNode100_2184 big),True.intro⟩⟩⟩
theorem cornerNode100_2186 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (4,4) (2,3) := by
  exact checkMove (k:=4) big (3,5) (4,4) (2,3) (3,5) (4,2) [(1,3),(1,4)]
    (by decide) (by decide) ⟨(cornerNode100_300 big),⟨(liftBudget (cornerNode100_304 big) (by decide : 3≤4)),True.intro⟩⟩
theorem cornerNode100_2187 {n : ℕ} (big : 17<n) : Win n 2 (1,3) (4,1) (0,0) := by
  exact checkMove (k:=1) big (1,3) (4,1) (0,0) (0,2) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1591 big),True.intro⟩
theorem cornerNode100_2188 {n : ℕ} (big : 17<n) : Win n 3 (2,4) (4,1) (1,0) := by
  exact checkMove (k:=2) big (2,4) (4,1) (1,0) (1,3) (4,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_2187 big),⟨(cornerNode100_1674 big),True.intro⟩⟩
theorem cornerNode100_2189 {n : ℕ} (big : 17<n) : Win n 5 (2,4) (4,4) (2,0) := by
  exact checkMove (k:=4) big (2,4) (4,4) (2,0) (2,4) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2188 big) (by decide : 3≤4)),True.intro⟩
theorem cornerNode100_2190 {n : ℕ} (big : 17<n) : Win n 3 (2,4) (6,1) (3,0) := by
  exact checkMove (k:=2) big (2,4) (6,1) (3,0) (1,3) (6,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1654 big),⟨(cornerNode100_1656 big),True.intro⟩⟩
theorem cornerNode100_2191 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (1,1) (4,0) := by
  exact checkMove (k:=3) big (2,4) (1,1) (4,0) (2,4) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_2190 big),True.intro⟩
theorem cornerNode100_2192 {n : ℕ} (big : 17<n) : Win n 5 (2,4) (4,4) (3,0) := by
  exact checkMove (k:=4) big (2,4) (4,4) (3,0) (2,4) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2191 big),True.intro⟩
theorem cornerNode100_2193 {n : ℕ} (big : 17<n) : Win n 5 (2,4) (4,4) (3,2) := by
  exact checkMove (k:=4) big (2,4) (4,4) (3,2) (2,4) (4,0) [(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_855 big),True.intro⟩
theorem cornerNode100_2194 {n : ℕ} (big : 17<n) : Win n 6 (3,5) (4,4) (3,1) := by
  exact checkMove (k:=5) big (3,5) (4,4) (3,1) (2,4) (4,4) [(2,0),(2,1),(3,0),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_2189 big),⟨(cornerNode100_2129 big),⟨(cornerNode100_2192 big),⟨(cornerNode100_2193 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2195 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (4,4) (3,2) := by
  exact checkMove (k:=6) big (4,6) (4,4) (3,2) (3,5) (4,4) [(2,1),(2,3),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_2127 big),⟨(liftBudget (cornerNode100_2186 big) (by decide : 5≤6)),⟨(cornerNode100_2194 big),True.intro⟩⟩⟩
theorem cornerNode100_2196 {n : ℕ} (big : 17<n) : Win n 8 (5,7) (4,4) (2,3) := by
  exact checkMove (k:=7) big (5,7) (4,4) (2,3) (4,6) (4,4) [(1,2),(1,3),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_2155 big),⟨(cornerNode100_2185 big),⟨(cornerNode100_2195 big),True.intro⟩⟩⟩
theorem cornerNode100_2197 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (4,1) (1,0) := by
  exact checkMove (k:=5) big (4,6) (4,1) (1,0) (4,6) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_266 big),True.intro⟩
theorem cornerNode100_2198 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (4,4) (2,0) := by
  exact checkMove (k:=6) big (4,6) (4,4) (2,0) (4,6) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_2197 big),True.intro⟩
theorem cornerNode100_2199 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (4,4) (3,0) := by
  exact checkMove (k:=5) big (4,6) (4,4) (3,0) (4,6) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_931 big),True.intro⟩
theorem cornerNode100_2200 {n : ℕ} (big : 17<n) : Win n 8 (5,7) (4,4) (3,1) := by
  exact checkMove (k:=7) big (5,7) (4,4) (3,1) (4,6) (4,4) [(2,0),(2,1),(3,0),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_2198 big),⟨(cornerNode100_2123 big),⟨(liftBudget (cornerNode100_2199 big) (by decide : 6≤7)),⟨(cornerNode100_2195 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2201 {n : ℕ} (big : 17<n) : Win n 9 (5,7) (2,6) (3,2) := by
  exact checkMove (k:=8) big (5,7) (2,6) (3,2) (5,7) (4,4) [(2,1),(2,3),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_2110 big),⟨(cornerNode100_2196 big),⟨(cornerNode100_2200 big),True.intro⟩⟩⟩
theorem cornerNode100_2202 {n : ℕ} (big : 17<n) : Win n 8 (4,6) (2,6) (3,2) := by
  exact checkMove (k:=7) big (4,6) (2,6) (3,2) (4,6) (4,4) [(2,1),(2,3),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_2123 big),⟨(liftBudget (cornerNode100_2124 big) (by decide : 6≤7)),⟨(cornerNode100_2132 big),True.intro⟩⟩⟩
theorem cornerNode100_2203 {n : ℕ} (big : 17<n) : Win n 1 (2,4) (4,3) (0,5) := by
  exact checkMove (k:=0) big (2,4) (4,3) (0,5) (2,4) (0,7) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2204 {n : ℕ} (big : 17<n) : Win n 2 (3,5) (4,3) (0,4) := by
  exact checkMove (k:=1) big (3,5) (4,3) (0,4) (2,4) (4,3) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_2203 big),True.intro⟩
theorem cornerNode100_2205 {n : ℕ} (big : 17<n) : Win n 3 (3,5) (4,3) (0,5) := by
  exact checkMove (k:=2) big (3,5) (4,3) (0,5) (3,5) (1,3) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_968 big),True.intro⟩
theorem cornerNode100_2206 {n : ℕ} (big : 17<n) : Win n 3 (3,5) (4,7) (0,5) := by
  simpa [Prod.swap] using (p1057 big)
theorem cornerNode100_2207 {n : ℕ} (big : 17<n) : Win n 2 (3,5) (4,7) (0,6) := by
  simpa [Prod.swap] using (p1059 big)
theorem cornerNode100_2208 {n : ℕ} (big : 17<n) : Win n 3 (3,5) (4,7) (1,5) := by
  exact checkMove (k:=2) big (3,5) (4,7) (1,5) (3,5) (1,7) [(0,4),(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_1080 big),⟨(cornerNode100_1085 big),True.intro⟩⟩
theorem cornerNode100_2209 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (0,3) (1,6) := by
  exact checkMove (k:=3) big (3,5) (0,3) (1,6) (3,5) (4,7) [(0,5),(0,6),(1,5)]
    (by decide) (by decide) ⟨(cornerNode100_2206 big),⟨(liftBudget (cornerNode100_2207 big) (by decide : 2≤3)),⟨(cornerNode100_2208 big),True.intro⟩⟩⟩
theorem cornerNode100_2210 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (4,3) (1,5) := by
  exact checkMove (k:=4) big (3,5) (4,3) (1,5) (3,5) (0,3) [(1,6)]
    (by decide) (by decide) ⟨(cornerNode100_2209 big),True.intro⟩
theorem cornerNode100_2211 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (4,3) (1,4) := by
  exact checkMove (k:=5) big (4,6) (4,3) (1,4) (3,5) (4,3) [(0,4),(0,5),(1,5)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2204 big) (by decide : 2≤5)),⟨(liftBudget (cornerNode100_2205 big) (by decide : 3≤5)),⟨(cornerNode100_2210 big),True.intro⟩⟩⟩
theorem cornerNode100_2212 {n : ℕ} (big : 17<n) : Win n 3 (3,5) (2,3) (1,5) := by
  exact checkMove (k:=2) big (3,5) (2,3) (1,5) (3,5) (1,3) [(0,5),(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_988 big),⟨(cornerNode100_968 big),True.intro⟩⟩
theorem cornerNode100_2213 {n : ℕ} (big : 17<n) : Win n 4 (4,6) (2,3) (0,4) := by
  exact checkMove (k:=3) big (4,6) (2,3) (0,4) (3,5) (2,3) [(1,5)]
    (by decide) (by decide) ⟨(cornerNode100_2212 big),True.intro⟩
theorem cornerNode100_2216 {n : ℕ} (big : 17<n) : Win n 2 (3,7) (1,4) (0,8) := by
  simpa [Prod.swap] using (swapWin (p1151 big))
theorem cornerNode100_2217 {n : ℕ} (big : 17<n) : Win n 3 (4,6) (1,4) (0,7) := by
  exact checkMove (k:=2) big (4,6) (1,4) (0,7) (3,7) (1,4) [(0,6),(0,8)]
    (by decide) (by decide) ⟨(cornerNode100_1968 big),⟨(cornerNode100_2216 big),True.intro⟩⟩
theorem cornerNode100_2218 {n : ℕ} (big : 17<n) : Win n 4 (4,6) (2,3) (0,6) := by
  exact checkMove (k:=3) big (4,6) (2,3) (0,6) (4,6) (1,4) [(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_2217 big),True.intro⟩
theorem cornerNode100_2219 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (2,8) (1,6) := by
  exact checkMove (k:=2) big (3,6) (2,8) (1,6) (3,6) (1,8) [(0,5),(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1189 big),⟨(cornerNode100_1194 big),True.intro⟩⟩
theorem cornerNode100_2220 {n : ℕ} (big : 17<n) : Win n 4 (3,6) (2,3) (0,7) := by
  exact checkMove (k:=3) big (3,6) (2,3) (0,7) (3,6) (2,8) [(1,6)]
    (by decide) (by decide) ⟨(cornerNode100_2219 big),True.intro⟩
theorem cornerNode100_2221 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (2,3) (1,5) := by
  exact checkMove (k:=2) big (3,6) (2,3) (1,5) (3,6) (1,3) [(0,5),(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_991 big),⟨(cornerNode100_992 big),True.intro⟩⟩
theorem cornerNode100_2224 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (2,9) (0,6) := by
  simpa [Prod.swap] using (p1636 big)
theorem cornerNode100_2227 {n : ℕ} (big : 17<n) : Win n 2 (3,6) (1,10) (0,7) := by
  simpa [Prod.swap] using (p1464 big)
theorem cornerNode100_2228 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (2,9) (0,8) := by
  exact checkMove (k:=2) big (3,6) (2,9) (0,8) (3,6) (1,10) [(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_2227 big),True.intro⟩
theorem cornerNode100_2229 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (2,9) (1,6) := by
  exact checkMove (k:=2) big (3,6) (2,9) (1,6) (3,6) (1,8) [(0,5),(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1189 big),⟨(cornerNode100_1194 big),True.intro⟩⟩
theorem cornerNode100_2230 {n : ℕ} (big : 17<n) : Win n 4 (3,6) (2,3) (1,7) := by
  exact checkMove (k:=3) big (3,6) (2,3) (1,7) (3,6) (2,9) [(0,6),(0,8),(1,6)]
    (by decide) (by decide) ⟨(cornerNode100_2224 big),⟨(cornerNode100_2228 big),⟨(cornerNode100_2229 big),True.intro⟩⟩⟩
theorem cornerNode100_2231 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (2,3) (1,6) := by
  exact checkMove (k:=4) big (4,6) (2,3) (1,6) (3,6) (2,3) [(0,6),(0,7),(1,5),(1,7)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1119 big) (by decide : 3≤4)),⟨(cornerNode100_2220 big),⟨(liftBudget (cornerNode100_2221 big) (by decide : 3≤4)),⟨(cornerNode100_2230 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2232 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (4,3) (1,5) := by
  exact checkMove (k:=5) big (4,6) (4,3) (1,5) (4,6) (2,3) [(0,4),(0,6),(1,6)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2213 big) (by decide : 4≤5)),⟨(liftBudget (cornerNode100_2218 big) (by decide : 4≤5)),⟨(cornerNode100_2231 big),True.intro⟩⟩⟩
theorem cornerNode100_2233 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (5,3) (2,4) := by
  exact checkMove (k:=6) big (4,6) (5,3) (2,4) (4,6) (4,3) [(1,4),(1,5)]
    (by decide) (by decide) ⟨(cornerNode100_2211 big),⟨(cornerNode100_2232 big),True.intro⟩⟩
theorem cornerNode100_2234 {n : ℕ} (big : 17<n) : Win n 4 (4,6) (2,3) (1,5) := by
  exact checkMove (k:=3) big (4,6) (2,3) (1,5) (3,6) (2,3) [(0,4),(0,6),(1,6)]
    (by decide) (by decide) ⟨(cornerNode100_1116 big),⟨(cornerNode100_1119 big),⟨(cornerNode100_1120 big),True.intro⟩⟩⟩
theorem cornerNode100_2235 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (5,3) (2,5) := by
  exact checkMove (k:=5) big (4,6) (5,3) (2,5) (4,6) (2,3) [(1,5),(1,6)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2234 big) (by decide : 4≤5)),⟨(cornerNode100_2231 big),True.intro⟩⟩
theorem cornerNode100_2236 {n : ℕ} (big : 17<n) : Win n 8 (4,6) (2,6) (3,4) := by
  exact checkMove (k:=7) big (4,6) (2,6) (3,4) (4,6) (5,3) [(2,4),(2,5)]
    (by decide) (by decide) ⟨(cornerNode100_2233 big),⟨(liftBudget (cornerNode100_2235 big) (by decide : 6≤7)),True.intro⟩⟩
theorem cornerNode100_2237 {n : ℕ} (big : 17<n) : Win n 8 (4,6) (2,6) (4,2) := by
  exact checkMove (k:=7) big (4,6) (2,6) (4,2) (4,5) (2,6) [(3,1),(3,2),(3,3),(4,1),(4,3),(5,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_1856 big),⟨(cornerNode100_1893 big),⟨(cornerNode100_1901 big),⟨(cornerNode100_1919 big),⟨(cornerNode100_1923 big),⟨(cornerNode100_1942 big),⟨(cornerNode100_1950 big),True.intro⟩⟩⟩⟩⟩⟩⟩
theorem cornerNode100_2238 {n : ℕ} (big : 17<n) : Win n 8 (4,6) (2,6) (4,3) := by
  exact checkMove (k:=7) big (4,6) (2,6) (4,3) (4,5) (2,6) [(3,2),(3,3),(4,2),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_1893 big),⟨(cornerNode100_1901 big),⟨(cornerNode100_1961 big),⟨(cornerNode100_1950 big),True.intro⟩⟩⟩⟩

#print axioms cornerNode100_2238
end OMA.S_oeis_a225551.SolUpper100
