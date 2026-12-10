module
public import L4Exit
public import L2Reach
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower4
open KnightRun Shared SolLower1 SolLower2 SolLower3
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
local macro "geo" : tactic =>
  `(tactic| (simp [tr,OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine,Edge,Apart] <;> omega))

abbrev P4 := SolLower3.Pos

def rayW (s j : ℕ) : P4 := ((s:ℤ)+4,(s:ℤ)+4-j)

theorem rayCenter (s : ℕ) : rayW s 0=center s := by simp [rayW,tr]

theorem rayRadius (s j : ℕ) : spread (center s) (rayW s j)=j := by
  unfold spread
  dsimp [tr,rayW]
  have r : (s:ℤ)+4-j-(s+4)=-(j:ℤ) := by omega
  rw [r,abs_neg,abs_of_nonneg (by omega : 0≤(j:ℤ))]
  simp

theorem rayGap {s j : ℕ} {b : P4} (r : RowSix s b) :
    spread (rayW s j) b=(j:ℤ)+2 := by
  have y : b.2-(rayW s j).2=(j:ℤ)+2 := by unfold RowSix at r; simp [rayW]; omega
  unfold spread
  rw [y,abs_of_nonneg (by omega : 0≤(j:ℤ)+2)]
  apply max_eq_right
  rw [abs_le]
  dsimp [rayW]
  unfold RowSix at r
  omega

private theorem rayMove {s j : ℕ} {b : P4} (r : RowSix s b) (fit : j<s+4) :
    WMove (2*s+9) (rayW s j) (checkQ s) b (rayW s (j+1)) (checkQ s) ∧
      ¬NoHigh (rayW s (j+1)) b := by
  have g := rayGap (j:=j+1) r
  refine ⟨Or.inl ⟨rfl,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [OnBoard,rayW]; omega
  · simp [rayW,KAdj,abs_le,Prod.ext_iff]
  · simp [rayW,tr,Prod.ext_iff]
  · unfold RowSix at r
    simp [rayW,Prod.ext_iff]; omega
  · unfold RowSix at r
    simp [rayW,KAdj,abs_le]; omega
  · unfold NoHigh
    omega

/-- Certified entire straight ray from any of the three original return
    roots. Black replies by the same deterministic rank-six rule. -/
inductive RayTrail (s : ℕ) (i : ℤ) : ℕ → P4 → Prop
  | nil : RayTrail s i 0 (tr s i 6)
  | step {j b} :
      RayTrail s i j b →
      WMove (2*s+9) (rayW s j) (checkQ s) b (rayW s (j+1)) (checkQ s) →
      ¬NoHigh (rayW s (j+1)) b →
      BMove (2*s+9) (rayW s (j+1)) (checkQ s) b (tr s (seatX (b.1-s)) 6) →
      RayTrail s i (j+1) (tr s (seatX (b.1-s)) 6)

theorem straightRay {s j : ℕ} {i : ℤ} (lo : 2≤i) (hi : i≤4) (fit : j≤s+4) :
    ∃ f, RayTrail s i j f ∧ RowSix s f ∧ pathDebt (center s) (rayW s j) j=0 := by
  have debt (r : ℕ) : pathDebt (center s) (rayW s r) r=0 := by rw [pathDebt,rayRadius]; omega
  induction j with
  | zero => exact ⟨_,.nil,by unfold RowSix; geo,debt 0⟩
  | succ j ih =>
    obtain ⟨b,line,row,_⟩ := ih (by omega)
    obtain ⟨mv,out⟩ := rayMove row (by omega : j<s+4)
    obtain ⟨bm,nx⟩ := rowSixNext (n:=2*s+9) (by omega) (by omega) row out
    exact ⟨_,.step line mv out bm,nx,debt (j+1)⟩

theorem returnFromCheck {s : ℕ} {i : ℤ} (lo : 2≤i) (hi : i≤4) :
    ∃ C, BMove (2*s+9) (Wc s) (checkQ s) (Bc s) C ∧
      WMove (2*s+9) (Wc s) (checkQ s) C (center s) (checkQ s) ∧
      BMove (2*s+9) (center s) (checkQ s) C (tr s i 6) := by
  have ineq : i=2 ∨ i=3 ∨ i=4 := by omega
  rcases ineq with rfl|rfl|rfl
  · refine ⟨tr s 3 6,(checkMask (by omega) (by omega)).2 (Or.inl rfl),Or.inl ?_,?_⟩
    · geo
    · exact ⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩
  · refine ⟨tr s 4 6,(checkMask (by omega) (by omega)).2 (Or.inr rfl),Or.inl ?_,?_⟩
    · geo
    · exact ⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩
  · refine ⟨tr s 3 6,(checkMask (by omega) (by omega)).2 (Or.inl rfl),Or.inl ?_,?_⟩
    · geo
    · exact ⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩

/-- Once the actual king has walked a steps straight away from the fixed
    rank, a return need not retrace them. Even with any change of target
    axis, the true Chebyshev ledger at the next low move has debt at least a. -/
theorem rayReturnCost {s a l : ℕ} {b W : P4}
    (row : RowSix s b) (moves : spread (rayW s a) W≤l) (low : NoHigh W b) :
    a≤l ∧ (a:ℤ)≤pathDebt (center s) W (a+l) := by
  have v := (max_le_iff.mp low).2
  have ny := (abs_le.mp v).2
  unfold RowSix at row
  have ⟨x,y⟩ := max_le_iff.mp moves
  have hx := abs_le.mp x
  have hy := abs_le.mp y
  simp only [rayW,Prod.fst,Prod.snd] at hx hy
  have cap : spread (center s) W≤l := by
    unfold spread
    rw [max_le_iff,abs_le,abs_le]
    dsimp [tr]
    omega
  unfold pathDebt
  omega

/-- The outside continuation is against exactly the same rank-six replies;
    it stops before the first queen turn or king turn into the low band. -/
inductive RowPrefix (s : ℕ) (A B0 : P4) : ℕ → P4 → P4 → Prop
  | nil : RowPrefix s A B0 0 A B0
  | step {l w b W} :
      RowPrefix s A B0 l w b → WMove (2*s+9) w (checkQ s) b W (checkQ s) →
      ¬NoHigh W b → BMove (2*s+9) W (checkQ s) b (tr s (seatX (b.1-s)) 6) →
      RowPrefix s A B0 (l+1) W (tr s (seatX (b.1-s)) 6)

theorem rowPrefixTravel {s l : ℕ} {A B0 w b : P4} (r : RowPrefix s A B0 l w b) :
    spread A w≤l := by
  induction r with
  | nil => simp [spread]
  | step _ m _ _ ih =>
    have cap := spreadStep (A:=A) (sameQueenKing m).1
    omega

structure RayCut (s a budget : ℕ) (B0 : P4) where
  l : ℕ
  w : P4
  b : P4
  W : P4
  Q : P4
  trail : RowPrefix s (rayW s a) B0 l w b
  holds : RowSix s b
  white : WMove (2*s+9) w (checkQ s) b W Q
  time : l+1≤budget
  stop : (W=w ∧ Q≠checkQ s) ∨
    (Q=checkQ s ∧ NoHigh W b ∧ a≤l+1 ∧ (a:ℤ)≤pathDebt (center s) W (a+(l+1)))

private theorem chooseRayCut {s a l k : ℕ} {B0 w b : P4}
    (prefix_ : RowPrefix s (rayW s a) B0 l w b) (row : RowSix s b)
    (win : Win (2*s+9) k w (checkQ s) b) : Nonempty (RayCut s a (l+k) B0) := by
  induction k generalizing l w b with
  | zero => exact win.elim
  | succ k ih =>
    obtain ⟨W,Q,m,_,all⟩ := win
    have orig := m
    rcases m with ⟨eq,_,adj,_⟩ | ⟨eq,_⟩
    · subst Q
      by_cases low : NoHigh W b
      · have hs := spreadStep (A:=rayW s a) adj
        have old := rowPrefixTravel prefix_
        have bound : spread (rayW s a) W≤l+1 := by omega
        obtain ⟨time,pay⟩ := rayReturnCost row bound low
        exact ⟨⟨l,w,b,W,checkQ s,prefix_,row,orig,by omega,Or.inr ⟨rfl,low,time,pay⟩⟩⟩
      · obtain ⟨bm,nx⟩ := rowSixNext (n:=2*s+9) (by omega) (by omega) row low
        have result := ih (.step prefix_ orig low bm) nx (all _ bm).2
        rwa [show l+1+k=l+(k+1) by omega] at result
    · subst W
      have ne : Q≠checkQ s := by
        rintro rfl
        exact (sameQueenKing orig).1.1 rfl
      exact ⟨⟨l,w,b,w,Q,prefix_,row,orig,by omega,Or.inl ⟨rfl,ne⟩⟩⟩

theorem rayWinningCut {s a k : ℕ} {B0 : P4} (row : RowSix s B0)
    (win : Win (2*s+9) k (rayW s a) (checkQ s) B0) :
    Nonempty (RayCut s a k B0) := by
  simpa using chooseRayCut (.nil : RowPrefix s (rayW s a) B0 0 (rayW s a) B0) row win


/-- The return-debt lemma is directional, not a tax on every first exit.
    This two-step diagonal goes back to the old westTwo state with zero debt. -/
theorem diagonalFreeReturn {s : ℕ} {i : ℤ} (lo : 2≤i) (hi : i≤4) :
    let b1 := tr s (seatX i) 6
    let b2 := tr s (seatX (seatX i)) 6
    WMove (2*s+9) (center s) (checkQ s) (tr s i 6) (tr s 3 3) (checkQ s) ∧
      ¬NoHigh (tr s 3 3) (tr s i 6) ∧
      BMove (2*s+9) (tr s 3 3) (checkQ s) (tr s i 6) b1 ∧
      WMove (2*s+9) (tr s 3 3) (checkQ s) b1 (tr s 2 4) (checkQ s) ∧
      NoHigh (tr s 2 4) b1 ∧
      BMove (2*s+9) (tr s 2 4) (checkQ s) b1 b2 ∧
      Quiet s 2 (tr s 2 4) b2 ∧ pathDebt (center s) (tr s 2 4) 2=0 := by
  dsimp only
  have atRow : RowSix s (tr s i 6) := by unfold RowSix; geo
  have first := (directExit (n:=2*s+9) (s:=s) (by omega) (by omega) lo hi).2 ⟨rfl,Or.inl rfl⟩
  have bm := (rowSixNext (n:=2*s+9) (by omega) (by omega) atRow first.2).1
  have a : 2≤seatX i ∧ seatX i≤3 := by unfold seatX; split <;> omega
  have b : 2≤seatX (seatX i) ∧ seatX (seatX i)≤3 := by unfold seatX; split <;> omega
  refine ⟨first.1,first.2,?_,Or.inl ⟨rfl,by geo,by geo,by geo,by geo,by geo⟩,?_,?_,
    .westTwo b.1 b.2,?_⟩
  · simpa [tr] using bm
  · simp [NoHigh,spread,max_le_iff,abs_le,tr]
    omega
  · refine ⟨by geo,?_,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩
    unfold seatX at a b ⊢
    split <;> split <;> geo
  · simp [pathDebt,spread,tr,show (s:ℤ)+2-(s+4) = -2 by omega]
    decide

#print axioms diagonalFreeReturn
#print axioms returnFromCheck
#print axioms straightRay
#print axioms rayReturnCost
#print axioms rayWinningCut
end OMA.S_oeis_a225551.SolLower4
