module
public import L38Pair
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower38
open KnightRun Shared SolLower1
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

abbrev orig38 (L : ℤ) : Pt := (L+1,L+1)
abbrev outer38 (L : ℤ) : Pt := (L+2,L+2)
abbrev partner38 (L : ℤ) : Pt := (L+2,L+3)
abbrev shift38 (L : ℤ) (p : Pt) : Pt := (L+p.1,L+p.2)

local macro "geo" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,Apart,DefenseLine,Cap38,Prod.ext_iff,abs_le] at * <;> omega))
local macro "num" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,Apart,DefenseLine,Cap38,Prod.ext_iff,abs_le] <;> decide))

theorem ka2Legal38 {n : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 4≤L) :
    WMove n (0,0) (1,0) (orig38 L) (0,1) (1,0) :=
  Or.inl ⟨rfl,by geo,by num,by num,by geo,by geo⟩

theorem qc1Legal38 {n : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 4≤L) :
    WMove n (0,0) (1,0) (orig38 L) (0,0) (2,0) := by
  refine Or.inr ⟨rfl,by geo,by num,by geo,(1,0),by decide,1,by decide,by decide,?_⟩
  intro j lo hi
  omega

private theorem diagonalAttack38 {c v y : ℤ} (queen : 1≤c) (pos : 1≤y) :
    Attacked (0,v) (c,0) (c+y,y) := by
  refine ⟨(1,1),by decide,y.toNat,by omega,?_,?_⟩
  · simp
    omega
  · intro j lo hi block
    have x := congrArg Prod.fst block
    dsimp at x
    omega

/-- All actual first replies, for both root deviations. The only
queen rays that can hit the three-by-three window are positive
diagonals, with no White King on the open segment. -/
theorem rootMenu38 {n : ℕ} {L c v : ℤ} {F : Pt}
    (board : (n:ℤ)=2*L+1) (big : 4≤L) (cB : 1≤c ∧ c≤2) (vB : 0≤v ∧ v≤1) :
    BMove n (0,v) (c,0) (orig38 L) F ↔
      (L≤F.1 ∧ F.1≤L+2) ∧ (L≤F.2 ∧ F.2≤L+2) ∧ F≠orig38 L ∧ F.1-F.2≠c := by
  constructor
  · intro m
    have a := m.2.1
    have sq : (L≤F.1 ∧ F.1≤L+2) ∧ (L≤F.2 ∧ F.2≤L+2) := by geo
    refine ⟨sq.1,sq.2,Ne.symm a.1,?_⟩
    intro ray
    have no : F≠(c,0) := by geo
    have notAttack := m.2.2.2.2.resolve_left no
    have form : F=(c+F.2,F.2) := by geo
    have yes := diagonalAttack38 (v:=v) cB.1 (y:=F.2) (by omega)
    apply notAttack
    rw [form]
    exact yes 
  · rintro ⟨xx,yy,ne,off⟩
    exact ⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩

def ka2Seats38 : List Pt := [(0,0),(0,1),(0,2),(1,2),(2,0),(2,2)]
def qc1Seats38 : List Pt := [(0,0),(0,1),(0,2),(1,0),(1,2),(2,1),(2,2)]

theorem ka2Menu38 {n : ℕ} {L : ℤ} {F : Pt} (board : (n:ℤ)=2*L+1) (big : 4≤L) :
    BMove n (0,1) (1,0) (orig38 L) F ↔ ∃ p∈ka2Seats38, F=shift38 L p := by
  rw [rootMenu38 board big (c:=1) (v:=1) (by decide) (by decide)]
  constructor
  · intro all
    have shapes : (F.1=L+0 ∧ F.2=L+0) ∨ (F.1=L+0 ∧ F.2=L+1) ∨ (F.1=L+0 ∧ F.2=L+2) ∨ (F.1=L+1 ∧ F.2=L+2) ∨ (F.1=L+2 ∧ F.2=L+0) ∨ (F.1=L+2 ∧ F.2=L+2) := by
      simp [Prod.ext_iff] at all
      omega
    rcases shapes with ⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩
    · exact ⟨(0,0),by decide,by exact Prod.ext hx hy⟩
    · exact ⟨(0,1),by decide,by exact Prod.ext hx hy⟩
    · exact ⟨(0,2),by decide,by exact Prod.ext hx hy⟩
    · exact ⟨(1,2),by decide,by exact Prod.ext hx hy⟩
    · exact ⟨(2,0),by decide,by exact Prod.ext hx hy⟩
    · exact ⟨(2,2),by decide,by exact Prod.ext hx hy⟩
  · rintro ⟨p,mem,rfl⟩
    simp [ka2Seats38] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> geo

theorem qc1Menu38 {n : ℕ} {L : ℤ} {F : Pt} (board : (n:ℤ)=2*L+1) (big : 4≤L) :
    BMove n (0,0) (2,0) (orig38 L) F ↔ ∃ p∈qc1Seats38, F=shift38 L p := by
  rw [rootMenu38 board big (c:=2) (v:=0) (by decide) (by decide)]
  constructor
  · intro all
    have shapes : (F.1=L+0 ∧ F.2=L+0) ∨ (F.1=L+0 ∧ F.2=L+1) ∨ (F.1=L+0 ∧ F.2=L+2) ∨ (F.1=L+1 ∧ F.2=L+0) ∨ (F.1=L+1 ∧ F.2=L+2) ∨ (F.1=L+2 ∧ F.2=L+1) ∨ (F.1=L+2 ∧ F.2=L+2) := by
      simp [Prod.ext_iff] at all
      omega
    rcases shapes with ⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩
    · exact ⟨(0,0),by decide,by exact Prod.ext hx hy⟩
    · exact ⟨(0,1),by decide,by exact Prod.ext hx hy⟩
    · exact ⟨(0,2),by decide,by exact Prod.ext hx hy⟩
    · exact ⟨(1,0),by decide,by exact Prod.ext hx hy⟩
    · exact ⟨(1,2),by decide,by exact Prod.ext hx hy⟩
    · exact ⟨(2,1),by decide,by exact Prod.ext hx hy⟩
    · exact ⟨(2,2),by decide,by exact Prod.ext hx hy⟩
  · rintro ⟨p,mem,rfl⟩
    simp [qc1Seats38] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> geo

theorem outerReply38 {n : ℕ} {L c v : ℤ}
    (board : (n:ℤ)=2*L+1) (big : 4≤L) (cB : 1≤c ∧ c≤2) (vB : 0≤v ∧ v≤1) :
    BMove n (0,v) (c,0) (orig38 L) (outer38 L) := by
  apply (rootMenu38 board big cB vB).2
  geo

theorem outerPair38 {n : ℕ} {L c : ℤ} (board : (n:ℤ)=2*L+1) (big : 4≤L) (band : 1≤c ∧ c≤2) :
    Pair38 n (2*L+4) (L+3) (c,0) (outer38 L) := by
  exact ⟨partner38 L,by geo,by geo,by geo,by geo,by geo,by geo,by geo,by geo⟩

/-- Initial coordinate-score versus symmetric cap. This is a ceiling
for the pair accounting, not a DTM upper bound. -/
theorem pairScoreCeiling38 {b u : Pt} {L d c : ℤ} (capRoot : b.1≤L+2 ∧ b.2≤L+2)
    (bSum : 2*L+d≤b.1+b.2) (uSum : 2*L+d≤u.1+u.2)
    (adj : KAdj b u) (bCap : Cap38 (L+c) b) (uCap : Cap38 (L+c) u) :
    2*d-c≤5 := by
  have ne : ¬(b.1=u.1 ∧ b.2=u.2) := fun eq => adj.1 (Prod.ext eq.1 eq.2)
  unfold Cap38 at bCap uCap
  by_cases atFour : d=4 <;> omega

theorem farAtCorner38 {n k : ℕ} {L v c : ℤ}
    (inside : InteriorAt38 n) (wall : HighWallAt38 n)
    (board : (n:ℤ)=2*L+1) (big : 4≤L) (cB : 1≤c ∧ c≤2) (vB : 0≤v ∧ v≤1)
    (win : Win n k (0,v) (c,0) (outer38 L)) :
    ∃ e : PairExit38 n L 3 (0,v) (c,0) (outer38 L) k,
      (High38 n e.b ∧ 3*L-6-v≤(k:ℤ)) ∨
      (¬pairMode38 L e.w e.b ∧ 5*L-8-2*v+(e.z:ℤ)≤2*(k:ℤ)) := by
  have init : Pair38 n (2*L+4) (L+3+((0:ℕ):ℤ)) (c,0) (outer38 L) := by
    simpa using outerPair38 board big cB
  have ex : Nonempty (PairExit38 n L 3 (0,v) (c,0) (outer38 L) k) := by
    simpa only [Nat.zero_add] using followPair38 board big RootLine38.nil
      (by geo) (by geo) (by geo) init win
  obtain ⟨e⟩ := ex
  have hd := rootLineCaps38 e.path
  have time := e.time
  have wc : e.w.1≤v+(e.j:ℤ) ∧ e.w.2≤v+(e.j:ℤ) := by
    dsimp at hd
    omega
  refine ⟨e,?_⟩
  rcases e.stop with high|near
  · have cs := highCredit38 wall board big wc high e.onB e.pair e.tail
    exact Or.inl ⟨high,by omega⟩
  · have cs := contactCredit38 inside board big (by omega) wc near e.onB e.onQ e.gap e.pair e.tail
    exact Or.inr ⟨near,by omega⟩

theorem qc1SameLine38 {n k : ℕ} {L : ℤ}
    (inside : InteriorAt38 n) (wall : HighWallAt38 n) (board : (n:ℤ)=2*L+1) (big : 4≤L)
    (win : Win n k (0,0) (2,0) (outer38 L)) :
    ∃ e : PairExit38 n L 3 (0,0) (2,0) (outer38 L) k,
      (High38 n e.b ∧ 3*L-5≤((1+k:ℕ):ℤ)) ∨
      (¬pairMode38 L e.w e.b ∧ 5*L-6+(e.z:ℤ)≤2*((1+k:ℕ):ℤ)) := by
  obtain ⟨e,h|h⟩ := farAtCorner38 inside wall board big (by decide) (by decide) win
  · exact ⟨e,Or.inl ⟨h.1,by omega⟩⟩
  · exact ⟨e,Or.inr ⟨h.1,by omega⟩⟩

/-- A direct full-continuation bound for the actual first move Qc1. -/
theorem qc1Choice38 {n k T : ℕ} {L : ℤ}
    (inside : InteriorAt38 n) (wall : HighWallAt38 n)
    (board : (n:ℤ)=2*L+1) (big : 4≤L) (paid : 1+k≤T)
    (rem : ∀ F, BMove n (0,0) (2,0) (orig38 L) F → F≠(2,0) ∧ Win n k (0,0) (2,0) F) :
    5*L-6≤2*(T:ℤ) := by
  have rep := outerReply38 (c:=2) (v:=0) board big (by decide) (by decide)
  obtain ⟨e,h|h⟩ := qc1SameLine38 inside wall board big (rem _ rep).2
  · have l := h.2
    omega
  · have l := h.2
    omega

/-- Same reserve is available after Ka2, but its White King has
a one-step existing lead in the north coordinate. -/
theorem ka2Choice38 {n k T : ℕ} {L : ℤ}
    (inside : InteriorAt38 n) (wall : HighWallAt38 n)
    (board : (n:ℤ)=2*L+1) (big : 4≤L) (paid : 1+k≤T)
    (rem : ∀ F, BMove n (0,1) (1,0) (orig38 L) F → F≠(1,0) ∧ Win n k (0,1) (1,0) F) :
    5*L-8≤2*(T:ℤ) := by
  have rep := outerReply38 (c:=1) (v:=1) board big (by decide) (by decide)
  obtain ⟨e,h|h⟩ := farAtCorner38 inside wall board big (by decide) (by decide) (rem _ rep).2
  · have l := h.2
    omega
  · have l := h.2
    omega

#print axioms ka2Legal38
#print axioms qc1Legal38
#print axioms rootMenu38
#print axioms ka2Menu38
#print axioms qc1Menu38
#print axioms pairScoreCeiling38
#print axioms qc1Choice38
#print axioms ka2Choice38
end OMA.S_oeis_a225551.SolLower38
