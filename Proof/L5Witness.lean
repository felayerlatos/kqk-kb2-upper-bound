module
public import L5Return
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower5
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
local macro "geo" : tactic =>
  `(tactic| (simp [tr,OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine,Edge,Apart] <;> omega))

theorem translatedSpread (s x y u v : ℤ) : spread (tr s x y) (tr s u v)=max |u-x| |v-y| := by
  simp only [spread,tr,Prod.fst,Prod.snd]
  rw [show s+u-(s+x)=u-x by omega, show s+v-(s+y)=v-y by omega]

/-- A direct departure cannot meet a fatal return on the very next king
    turn. At [4,6] the previous [5,5] must have left [3,6], not [2,6]. -/
theorem directSecondNotPit {n : ℕ} {s i : ℤ} {U W : P4} (dep : DirectExit s i U)
    (m : WMove n U (checkQ s) (tr s (seatX i) 6) W (checkQ s)) :
    ¬Pit s W (tr s (seatX i) 6) := by
  have adj := (sameQueenKing m).1
  rintro ⟨eq,where_⟩
  have atTwo : seatX i=2 := by simp [tr,Prod.ext_iff] at eq; omega
  have atThree : i=3 := by unfold seatX at atTwo; split at atTwo <;> omega
  subst i
  rcases dep with rfl|rfl|rfl|⟨bad,_⟩
  all_goals try omega
  all_goals rcases where_ with rfl|rfl <;> simp [KAdj,abs_le,tr] at adj

theorem secondFromDirectKeeps {n : ℕ} {s i : ℤ} {U W : P4}
    (sn : (n:ℤ)=2*s+9) (s0 : 0≤s) (dep : DirectExit s i U)
    (m : WMove n U (checkQ s) (tr s (seatX i) 6) W (checkQ s)) :
    ∃ f, BMove n W (checkQ s) (tr s (seatX i) 6) f ∧ Edge n (s+2) f ∧ RowChoice s W f := by
  rcases rowPairChoice sn s0 (seatInPair s i) (kingApart m) with ⟨f,r,c⟩|pit
  · refine ⟨f,r,?_,c⟩
    cases c with
    | pair p => exact (outsideGuardDepth sn (Or.inl (pairFromRow p))).1
    | west _ _ _ e => rw [e]; geo
    | mask _ e => rw [e]; geo
  · exact (directSecondNotPit dep m pit).elim

/-- This is the exact losing rank-six choice already specified in lower4.
    The first return is the third white turn and loses one real layer. -/
theorem firstReturnLeaks (s : ℕ) :
    let q := checkQ s
    let b0 := tr s 2 6
    let w1 := tr s 4 5
    let b1 := tr s 2 5
    let w2 := tr s 5 6
    let b2 := tr s 2 6
    let w3 := tr s 4 7
    Start (2*s+9) (center s) q b0 ∧
    WMove (2*s+9) (center s) q b0 w1 q ∧ NoHigh w1 b0 ∧
    BMove (2*s+9) w1 q b0 b1 ∧ Quiet s 1 w1 b1 ∧
    WMove (2*s+9) w1 q b1 w2 q ∧ ¬NoHigh w2 b1 ∧
    BMove (2*s+9) w2 q b1 b2 ∧ Edge (2*s+9) ((s:ℤ)+2) b2 ∧
    WMove (2*s+9) w2 q b2 w3 q ∧ NoHigh w3 b2 ∧
    pathDebt (center s) w1 1=0 ∧ pathDebt (center s) w2 2=0 ∧ pathDebt (center s) w3 3=0 ∧
      (∀ f, BMove (2*s+9) w3 q b2 f ↔ PitsAnswer s f) ∧
      (∀ f, BMove (2*s+9) w3 q b2 f → Edge (2*s+9) ((s:ℤ)+1) f ∧ ¬Edge (2*s+9) ((s:ℤ)+2) f) := by
  dsimp only
  refine ⟨⟨by geo,by geo,by geo,by geo,by geo,by geo,by geo,centre_not_attacked (by geo)⟩,
    Or.inl ⟨rfl,by geo,by geo,by geo,by geo,by geo⟩,?_,
    ⟨by geo,by geo,by geo,by geo,Or.inr (maskRay (by decide) (by decide))⟩,.northFour,
    Or.inl ⟨rfl,by geo,by geo,by geo,by geo,by geo⟩,?_,
    ⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩,by geo,
    Or.inl ⟨rfl,by geo,by geo,by geo,by geo,by geo⟩,?_,?_,?_,?_,?_,?_⟩
  · unfold NoHigh; rw [translatedSpread]; decide
  · unfold NoHigh; rw [translatedSpread]; decide
  · unfold NoHigh; rw [translatedSpread]; decide
  · rw [pathDebt,translatedSpread]; decide
  · rw [pathDebt,translatedSpread]; decide
  · rw [pathDebt,translatedSpread]; decide
  · intro f
    exact pitAllReplies (by omega) (by omega) ⟨rfl,Or.inr rfl⟩
  · intro f r
    exact pitDepth (by omega) (by omega) ⟨rfl,Or.inr rfl⟩ r

/-- At that earlier switch out of a masked rank, [2,4] already fits
    the original refuge, on *every* high white king landing. -/
theorem maskedHighShelter {n : ℕ} {s i : ℤ} {W : P4} (sn : (n:ℤ)=2*s+9) (s0 : 0≤s)
    (lo : 2≤i) (hi : i≤3) (out : ¬NoHigh W (tr s i 5)) :
    BMove n W (checkQ s) (tr s i 5) (tr s 2 4) ∧ Refuge s (tr s 2 4) := by
  have sep : Apart W (tr s 2 4) := by
    simp [NoHigh,spread,max_le_iff,abs_le,Apart,tr] at out ⊢
    omega
  exact ⟨replyOffRay (by geo) (by geo) sep (by geo),by unfold Refuge;geo⟩


private theorem quietTwoOnRow {s : ℤ} {j : ℕ} {w b : P4} (h : Quiet s j w b)
    (jj : j=2) (rank : b.2=s+6) : w=tr s 2 4 := by
  cases h <;> try omega
  · rfl
  · unfold Refuge at *; omega

/-- One shortest excursion preserves depth but its actual continuation
    is not an old Quiet entry. Rank-sitting alone forgets critical info. -/
theorem newNorthReturn (s : ℕ) :
    let A := center s
    let q := checkQ s
    let w1 := tr s 5 5
    let w2 := tr s 5 6
    let b0 := tr s 2 6
    let b1 := tr s 3 6
    let b2 := tr s 2 6
    WMove (2*s+9) A q b0 w1 q ∧ ¬NoHigh w1 b0 ∧
    BMove (2*s+9) w1 q b0 b1 ∧
    WMove (2*s+9) w1 q b1 w2 q ∧ NoHigh w2 b1 ∧
    BMove (2*s+9) w2 q b1 b2 ∧ Edge (2*s+9) ((s:ℤ)+2) b2 ∧
    pathDebt A w1 1=0 ∧ pathDebt A w2 2=0 ∧ ¬Quiet s 2 w2 b2 := by
  dsimp only
  refine ⟨Or.inl ⟨rfl,by geo,by geo,by geo,by geo,by geo⟩,?_,
    ⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩,
    Or.inl ⟨rfl,by geo,by geo,by geo,by geo,by geo⟩,?_,
    ⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩,by geo,?_,?_,?_⟩
  · unfold NoHigh; rw [translatedSpread]; decide
  · unfold NoHigh; rw [translatedSpread]; decide
  · rw [pathDebt,translatedSpread]; decide
  · rw [pathDebt,translatedSpread]; decide
  · intro h
    have e := quietTwoOnRow h rfl rfl
    simp [tr,Prod.ext_iff] at e

#print axioms newNorthReturn
#print axioms directSecondNotPit
#print axioms secondFromDirectKeeps
#print axioms firstReturnLeaks
#print axioms maskedHighShelter
end OMA.S_oeis_a225551.SolLower5
