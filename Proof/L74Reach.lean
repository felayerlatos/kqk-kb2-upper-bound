import L74Root

namespace OMA.S_oeis_a225551.SolLower74
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71
open private legalOff57 from L57Vane
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

abbrev atL74 (l : ℕ) (p : P45) : P45 := add45 ((l:ℤ),(l:ℤ)) p
abbrev qFirst74 (l : ℕ) := atL74 l (3,2)
abbrev qOld74 (l : ℕ) := atL74 l (2,2)
abbrev qSeed74 (l : ℕ) := atL74 l (2,0)
abbrev wCold74 (l : ℕ) := atL74 l (2,-3)
abbrev bCold74 (l : ℕ) := atL74 l (3,0)
abbrev bPrev74 (l : ℕ) := atL74 l (3,-1)
abbrev bAvoid74 (l : ℕ) := atL74 l (4,-1)

def climbW74 (j : ℕ) : P45 := ((j:ℤ), ((j-5:ℕ):ℤ))
def phase74 (l j : ℕ) : P45 := if j%2=(l+2)%2 then (3,0) else (3,-1)

local macro "replay74" : tactic =>
  `(tactic| (simp [atL74,climbW74,below74,Cap38,DefenseLine,OnBoard,orig38,add45,sub45,
    KAdj,Apart,abs_le,Prod.ext_iff,close57,sideDist42,hot74,frame74,uf71] at * <;> omega))

theorem nFirst74 {l : ℕ} (big : 9≤l) :
    WMove (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (0,0) (qFirst74 l) := by
  refine Or.inr ⟨rfl,by replay74,by replay74,by replay74,(1,1),by decide,l+2,by omega,by replay74,?_⟩
  intro j _ _ h
  rcases h with h|h <;> replay74

theorem nFirstRep74 {l : ℕ} (big : 9≤l) :
    BMove (2*l+1) (0,0) (qFirst74 l) (orig38 (l:ℤ)) (qSeed74 l) ∧ qSeed74 l≠qFirst74 l := by
  exact legalOff57 (by replay74) (by replay74) (by replay74) (by replay74)

theorem nReset74 {l : ℕ} (big : 9≤l) :
    WMove (2*l+1) (0,0) (qFirst74 l) (qSeed74 l) (0,0) (qOld74 l) := by
  refine Or.inr ⟨rfl,by replay74,by replay74,by replay74,(-1,0),by decide,1,by decide,by replay74,?_⟩
  intro j lo hi _
  omega

theorem nResetRep74 {l : ℕ} (big : 9≤l) (p : P45) (ok : p=(3,0) ∨ p=(3,-1)) :
    BMove (2*l+1) (0,0) (qOld74 l) (qSeed74 l) (atL74 l p) ∧ atL74 l p≠qOld74 l := by
  rcases ok with rfl|rfl <;> exact legalOff57 (by replay74) (by replay74) (by replay74) (by replay74)

theorem namedPair74 {l : ℕ} (big : 9≤l) (p : P45) (ok : p=(3,0) ∨ p=(3,-1)) :
    Pair38 (2*l+1) (2*(l:ℤ)+2) ((l:ℤ)+3) (qOld74 l) (atL74 l p) := by
  rcases ok with rfl|rfl
  · exact ⟨atL74 l (3,-1),by replay74,by replay74,by replay74,by replay74,by replay74,by replay74,by replay74,by replay74⟩
  · exact ⟨atL74 l (3,0),by replay74,by replay74,by replay74,by replay74,by replay74,by replay74,by replay74,by replay74⟩

private theorem phaseMenu74 (l j : ℕ) :
    (phase74 l j=(3,0) ∧ phase74 l (j+1)=(3,-1)) ∨
    (phase74 l j=(3,-1) ∧ phase74 l (j+1)=(3,0)) := by
  by_cases h : j%2=(l+2)%2
  · have nxt : (j+1)%2≠(l+2)%2 := by omega
    exact Or.inl ⟨if_pos h,if_neg nxt⟩
  · have nxt : (j+1)%2=(l+2)%2 := by omega
    exact Or.inr ⟨if_neg h,if_pos nxt⟩

private theorem phaseIn74 (l j : ℕ) : phase74 l j=(3,0) ∨ phase74 l j=(3,-1) := by
  rcases phaseMenu74 l j with e|e
  · exact Or.inl e.1
  · exact Or.inr e.1

theorem namedClimbWalk74 {l j : ℕ} (big : 9≤l) (room : j+1≤l+2) {p : P45}
    (ok : p=(3,0) ∨ p=(3,-1)) :
    WMove (2*l+1) (climbW74 j) (qOld74 l) (atL74 l p) (climbW74 (j+1)) (qOld74 l) := by
  rcases ok with rfl|rfl <;> exact Or.inl ⟨rfl,by replay74,by replay74,by replay74,by replay74,by replay74⟩

theorem namedClimb74 {l j : ℕ} (big : 9≤l) (room : j≤l+1) :
    LowLine74 (2*l+1) l 2 (0,0) (qFirst74 l) (qSeed74 l) j 1
      (climbW74 j) (qOld74 l) (atL74 l (phase74 l j)) := by
  induction j with
  | zero =>
    change LowLine74 (2*l+1) l 2 (0,0) (qFirst74 l) (qSeed74 l) 0 1
      (0,0) (qOld74 l) (atL74 l (phase74 l 0))
    have r := nResetRep74 big _ (phaseIn74 l 0)
    exact (LowLine74.nil (by replay74)).queen (nReset74 big) (by replay74) r.1 r.2
  | succ j ih =>
    have mv := namedClimbWalk74 big (by omega : j+1≤l+2) (phaseIn74 l j)
    have low : below74 l 2 (climbW74 (j+1)) := by replay74
    have r :
        BMove (2*l+1) (climbW74 (j+1)) (qOld74 l) (atL74 l (phase74 l j)) (atL74 l (phase74 l (j+1))) ∧
        atL74 l (phase74 l (j+1))≠qOld74 l := by
      rcases phaseMenu74 l j with ⟨a,b⟩|⟨a,b⟩ <;>
        rw [a,b] <;> exact legalOff57 (by replay74) (by replay74) (by replay74) (by replay74)
    exact (ih (by omega)).king mv r.1 r.2 low

theorem namedPre74 {l : ℕ} (big : 9≤l) :
    LowLine74 (2*l+1) l 2 (0,0) (qFirst74 l) (qSeed74 l) (l+1) 1 (atL74 l (1,-4)) (qOld74 l) (bPrev74 l) := by
  have h := namedClimb74 (l:=l) (j:=l+1) big le_rfl
  have w : climbW74 (l+1)=atL74 l (1,-4) := by replay74
  have p : phase74 l (l+1)=(3,-1) := by
    have modNe : (l+1)%2≠(l+2)%2 := by omega
    exact if_neg modNe
  rwa [w,p] at h

theorem namedLastK74 {l : ℕ} (big : 9≤l) :
    WMove (2*l+1) (atL74 l (1,-4)) (qOld74 l) (bPrev74 l) (wCold74 l) (qOld74 l) := by
  exact Or.inl ⟨rfl,by replay74,by replay74,by replay74,by replay74,by replay74⟩

/-- A shortest root trace to this NAMED cold state, with two
actual Queen moves and L+2 actual King moves. The quiet
certificate tracks every intermediate King coordinate. -/
theorem namedColdRoot74 {l : ℕ} (big : 9≤l) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l+2) 2 (wCold74 l) (qOld74 l) (bCold74 l) ∧
    ¬modeWide38 l 2 (wCold74 l) (bCold74 l) := by
  have pre := forgetLow74 (namedPre74 big)
  have r : BMove (2*l+1) (wCold74 l) (qOld74 l) (bPrev74 l) (bCold74 l) ∧ bCold74 l≠qOld74 l :=
    legalOff57 (by replay74) (by replay74) (by replay74) (by replay74)
  have v := pre.king (namedLastK74 big) r.1 r.2
  have init := nFirstRep74 big
  have q1 : RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) 0 1 (0,0) (qFirst74 l) (qSeed74 l) :=
    .queen .nil (nFirst74 big) (by replay74) init.1 init.2
  exact ⟨by simpa using joinTrace70 q1 v, by unfold modeWide38 Far38; replay74⟩

theorem namedRootMinimum74 {l j : ℕ}
    (line : RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) j 2 (wCold74 l) (qOld74 l) (bCold74 l)) :
    l+4≤j+2 := by
  have cap := (rootLineCaps38 line).1
  replay74

def avoidShelf74 : List P45 := [(3,-2),(4,-2),(3,-1),(4,-1)]

theorem namedAlternate74 {l k : ℕ} (big : 9≤l) :
    BMove (2*l+1) (wCold74 l) (qOld74 l) (bPrev74 l) (bAvoid74 l) ∧ bAvoid74 l≠qOld74 l ∧
    Keep45 (2*l+1) (floors45 (2*l+1) (hot74 l 3)) (qOld74 l) k (wCold74 l) (bAvoid74 l) := by
  have r : BMove (2*l+1) (wCold74 l) (qOld74 l) (bPrev74 l) (bAvoid74 l) ∧ bAvoid74 l≠qOld74 l :=
    legalOff57 (by replay74) (by replay74) (by replay74) (by replay74)
  have shape := reserveCertified69 (by decide : reserveCheck69 (2,2) avoidShelf74=true)
  have cover (p : P45) (hp : p∈avoidShelf74) :
      floors45 (2*l+1) (hot74 l 3) (atL74 l p) := by
    simp [avoidShelf74] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> replay74
  exact ⟨r.1,r.2,keepTranslated71 (by intro s; replay74) shape cover (by decide)⟩

#print axioms namedClimb74
#print axioms namedColdRoot74
#print axioms namedRootMinimum74
#print axioms namedAlternate74
end OMA.S_oeis_a225551.SolLower74
