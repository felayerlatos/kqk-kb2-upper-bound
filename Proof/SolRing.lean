module
public import SolRing05

@[expose] public section
namespace OMA.S_oeis_a225551.SolHandoff
open KnightRun OffsetBands RingCert
open EdgeBridge (After)
private theorem r0 {n : ℕ} (big : 17<n) :
    After n 11 (4,4) (11,6) (9,5) :=
  checkAfter (k:=11) big (4,4) (11,6) (9,5) [(8,4),(8,5),(10,4)] (by rfl) ⟨(liftBudget (p197 big) (by decide : 9≤11)),⟨(p384 big),⟨(p536 big),True.intro⟩⟩⟩
private theorem r1 {n : ℕ} (big : 17<n) :
    After n 12 (4,4) (12,6) (10,5) :=
  checkAfter (k:=12) big (4,4) (12,6) (10,5) [(9,4),(9,5),(11,4)] (by rfl) ⟨(liftBudget (p537 big) (by decide : 10≤12)),⟨(p538 big),⟨(p680 big),True.intro⟩⟩⟩
private theorem r2 {n : ℕ} (big : 17<n) :
    After n 13 (4,4) (13,6) (11,5) :=
  checkAfter (k:=13) big (4,4) (13,6) (11,5) [(10,4),(10,5),(12,4)] (by rfl) ⟨(liftBudget (p681 big) (by decide : 11≤13)),⟨(p682 big),⟨(p880 big),True.intro⟩⟩⟩
private theorem r3 {n : ℕ} (big : 17<n) :
    After n 11 (4,4) (9,7) (7,6) :=
  checkAfter (k:=11) big (4,4) (9,7) (7,6) [(6,5),(6,6),(8,5)] (by rfl) ⟨(liftBudget (p882 big) (by decide : 9≤11)),⟨(p1065 big),⟨(p1066 big),True.intro⟩⟩⟩
private theorem r4 {n : ℕ} (big : 17<n) :
    After n 12 (4,4) (10,7) (8,6) :=
  checkAfter (k:=12) big (4,4) (10,7) (8,6) [(7,5),(7,6),(9,5)] (by rfl) ⟨(liftBudget (p1071 big) (by decide : 10≤12)),⟨(p1173 big),⟨(p1174 big),True.intro⟩⟩⟩
private theorem r5 {n : ℕ} (big : 17<n) :
    After n 13 (4,4) (11,7) (9,6) :=
  checkAfter (k:=13) big (4,4) (11,7) (9,6) [(8,5),(8,6),(10,5)] (by rfl) ⟨(liftBudget (p1175 big) (by decide : 11≤13)),⟨(p1176 big),⟨(p1177 big),True.intro⟩⟩⟩
private theorem r6 {n : ℕ} (big : 17<n) :
    After n 11 (4,4) (7,8) (5,7) :=
  checkAfter (k:=11) big (4,4) (7,8) (5,7) [(4,6),(4,7),(6,6)] (by rfl) ⟨(liftBudget (p1178 big) (by decide : 9≤11)),⟨(liftBudget (p1266 big) (by decide : 10≤11)),⟨(p1374 big),True.intro⟩⟩⟩
private theorem r7 {n : ℕ} (big : 17<n) :
    After n 12 (4,4) (8,8) (6,7) :=
  checkAfter (k:=12) big (4,4) (8,8) (6,7) [(5,6),(5,7),(7,6)] (by rfl) ⟨(liftBudget (p1377 big) (by decide : 10≤12)),⟨(liftBudget (p1566 big) (by decide : 11≤12)),⟨(p1662 big),True.intro⟩⟩⟩
private theorem r8 {n : ℕ} (big : 17<n) :
    After n 13 (4,4) (9,8) (7,7) :=
  checkAfter (k:=13) big (4,4) (9,8) (7,7) [(6,6),(6,7),(8,6)] (by rfl) ⟨(liftBudget (p1663 big) (by decide : 11≤13)),⟨(p1664 big),⟨(p1665 big),True.intro⟩⟩⟩
private theorem r9 {n : ℕ} (big : 17<n) :
    After n 11 (4,4) (5,9) (3,8) :=
  checkAfter (k:=11) big (4,4) (5,9) (3,8) [(2,7),(2,8),(4,7)] (by rfl) ⟨(liftBudget (p1666 big) (by decide : 6≤11)),⟨(liftBudget (p1775 big) (by decide : 10≤11)),⟨(liftBudget (p1777 big) (by decide : 7≤11)),True.intro⟩⟩⟩
private theorem r10 {n : ℕ} (big : 17<n) :
    After n 12 (4,4) (6,9) (4,8) :=
  checkAfter (k:=12) big (4,4) (6,9) (4,8) [(3,7),(3,8),(5,7)] (by rfl) ⟨(liftBudget (p1792 big) (by decide : 8≤12)),⟨(liftBudget (p1893 big) (by decide : 11≤12)),⟨(liftBudget (p1894 big) (by decide : 9≤12)),True.intro⟩⟩⟩
private theorem r11 {n : ℕ} (big : 17<n) :
    After n 13 (4,4) (7,9) (5,8) :=
  checkAfter (k:=13) big (4,4) (7,9) (5,8) [(4,7),(4,8),(6,7)] (by rfl) ⟨(liftBudget (p1895 big) (by decide : 9≤13)),⟨(liftBudget (p1946 big) (by decide : 12≤13)),⟨(liftBudget (p1947 big) (by decide : 11≤13)),True.intro⟩⟩⟩
private theorem r12 {n : ℕ} (big : 17<n) :
    After n 11 (4,4) (3,10) (1,9) :=
  checkAfter (k:=11) big (4,4) (3,10) (1,9) [(0,8),(0,9),(2,8)] (by rfl) ⟨(liftBudget (p1862 big) (by decide : 4≤11)),⟨(liftBudget (p1861 big) (by decide : 6≤11)),⟨(liftBudget (p1858 big) (by decide : 6≤11)),True.intro⟩⟩⟩
private theorem r13 {n : ℕ} (big : 17<n) :
    After n 12 (4,4) (4,10) (2,9) :=
  checkAfter (k:=12) big (4,4) (4,10) (2,9) [(1,8),(1,9),(3,8)] (by rfl) ⟨(liftBudget (p1948 big) (by decide : 6≤12)),⟨(liftBudget (p1955 big) (by decide : 9≤12)),⟨(liftBudget (p1956 big) (by decide : 7≤12)),True.intro⟩⟩⟩
private theorem r14 {n : ℕ} (big : 17<n) :
    After n 13 (4,4) (5,10) (3,9) :=
  checkAfter (k:=13) big (4,4) (5,10) (3,9) [(2,8),(2,9),(4,8)] (by rfl) ⟨(liftBudget (p1957 big) (by decide : 7≤13)),⟨(liftBudget (p2022 big) (by decide : 12≤13)),⟨(liftBudget (p2026 big) (by decide : 8≤13)),True.intro⟩⟩⟩
private theorem r15 {n : ℕ} (big : 17<n) :
    After n 13 (4,4) (3,11) (1,10) :=
  checkAfter (k:=13) big (4,4) (3,11) (1,10) [(0,9),(0,10),(2,9)] (by rfl) ⟨(liftBudget (p1745 big) (by decide : 5≤13)),⟨(liftBudget (p1744 big) (by decide : 6≤13)),⟨(liftBudget (p1742 big) (by decide : 6≤13)),True.intro⟩⟩⟩

/-- Guarded true southwest corner, reached only at one of three exact weights. -/
theorem cornerRing {n : ℕ} {u v : ℤ} (big : 17 < n)
    (inside : 3 ≤ u ∧ 6 ≤ v ∧ 23 ≤ u+2*v ∧ u+2*v ≤ 25) :
    After n (u+2*v-12).toNat (4,4) (u,v) (u-2,v-1) := by
  have row : v=6 ∨ v=7 ∨ v=8 ∨ v=9 ∨ v=10 ∨ v=11 := by omega
  rcases row with rfl|rfl|rfl|rfl|rfl|rfl
  · have col : u=11 ∨ u=12 ∨ u=13 := by omega
    rcases col with rfl|rfl|rfl
    · exact r0 big
    · exact r1 big
    · exact r2 big
  · have col : u=9 ∨ u=10 ∨ u=11 := by omega
    rcases col with rfl|rfl|rfl
    · exact r3 big
    · exact r4 big
    · exact r5 big
  · have col : u=7 ∨ u=8 ∨ u=9 := by omega
    rcases col with rfl|rfl|rfl
    · exact r6 big
    · exact r7 big
    · exact r8 big
  · have col : u=5 ∨ u=6 ∨ u=7 := by omega
    rcases col with rfl|rfl|rfl
    · exact r9 big
    · exact r10 big
    · exact r11 big
  · have col : u=3 ∨ u=4 ∨ u=5 := by omega
    rcases col with rfl|rfl|rfl
    · exact r12 big
    · exact r13 big
    · exact r14 big
  · have col : u=3 := by omega
    rcases col with rfl
    · exact r15 big

#print axioms cornerRing
end OMA.S_oeis_a225551.SolHandoff
