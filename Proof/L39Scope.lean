import L39Value
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Fin

namespace OMA.S_oeis_a225551.SolLower39
open KnightRun Shared SolLower1 SolLower38

abbrev fixedBlack39 (n : ℕ) : Pt := (((n/2:ℕ):ℤ)+1,((n/2:ℕ):ℤ)+1)

theorem rootLegal39 (n : ℕ) (size : 9≤n) (odd : n%2=1) :
    Start n (0,0) (1,0) (fixedBlack39 n) := by
  refine ⟨by simp [OnBoard];omega,by simp [OnBoard];omega,by simp [OnBoard];omega,
    by decide,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,
    by simp [KAdj,abs_le];omega,centre_not_attacked (by simp [DefenseLine];omega)⟩

theorem rootInteger39 {n k : ℕ} (size : 9≤n) (odd : n%2=1)
    (win : Win n k (0,0) (1,0) (fixedBlack39 n)) :
    (5*n-20)/4≤k := by
  have h := rootBudget39 size odd win
  omega

/-- In integer White moves the new root bound is one more than
the old root bound and three or four more than the existing
whole-board odd bound, if the same witness could be registered. -/
theorem compareBounds39 (n : ℕ) (size : 9≤n) (odd : n%2=1) :
    (5*n-20)/4=(5*n-24)/4+1 ∧
    (5*n-20)/4=(5*n-34)/4+(if n%4=1 then 4 else 3) := by
  by_cases p : n%4=1
  · simp only [p,if_true]
    omega
  · simp only [p,if_false]
    omega

private abbrev Coord39 (n : ℕ) := Fin n × Fin n
private def liftCoord39 {n : ℕ} (p : Coord39 n) : Pt := (p.1.val,p.2.val)

private theorem encode39 {n : ℕ} {p : Pt} (on : OnBoard n p) :
    ∃ u : Coord39 n, liftCoord39 u=p := by
  obtain ⟨x,y⟩ := p
  unfold OnBoard at on
  dsimp at on
  exact ⟨(⟨x.toNat,by omega⟩,⟨y.toNat,by omega⟩),by simp [liftCoord39,Prod.ext_iff];omega⟩

private noncomputable def least39 (n : ℕ) (w q b : Pt) : ℕ := by
  classical
  exact if h : ∃ k, Win n k w q b then Nat.find h else 0

private theorem isLeast39 {n : ℕ} {w q b : Pt} (h : ∃ k, Win n k w q b) :
    IsLeast {k | Win n k w q b} (least39 n w q b) := by
  classical
  rw [least39,dif_pos h]
  exact ⟨Nat.find_spec h,fun _ m => Nat.find_min' h m⟩

private def depths39 (n : ℕ) : Set ℕ :=
  {k | ∃ w q b, Start n w q b ∧ IsLeast {j | Win n j w q b} k}

private theorem boundDepth39 (n : ℕ) : BddAbove (depths39 n) := by
  classical
  let cost : Coord39 n × Coord39 n × Coord39 n → ℕ :=
    fun t => least39 n (liftCoord39 t.1) (liftCoord39 t.2.1) (liftCoord39 t.2.2)
  apply (Set.finite_range cost).bddAbove.mono
  rintro k ⟨w,q,b,st,least⟩
  obtain ⟨i,hi⟩ := encode39 st.1
  obtain ⟨j,hj⟩ := encode39 st.2.1
  obtain ⟨l,hl⟩ := encode39 st.2.2.1
  refine ⟨(i,j,l),?_⟩
  change least39 n (liftCoord39 i) (liftCoord39 j) (liftCoord39 l)=k
  rw [hi,hj,hl]
  exact (isLeast39 ⟨k,least.1⟩).unique least

/-- This states the precise missing global premise. It is not
registered as an unconditional whole-board bound. -/
theorem diameterIfRootWins39 (n : ℕ) (size : 9≤n) (odd : n%2=1)
    (wins : ∃ k, Win n k (0,0) (1,0) (fixedBlack39 n)) :
    5*(n:ℤ)-23≤4*(a n:ℤ) := by
  have st := rootLegal39 n size odd
  have least := isLeast39 wins
  have mem : least39 n (0,0) (1,0) (fixedBlack39 n) ∈ depths39 n :=
    ⟨_,_,_,st,least⟩
  have up := le_csSup (boundDepth39 n) mem
  change _ ≤ a n at up
  have low := rootBudget39 size odd least.1
  omega

#check rootBudget39
#check diameterIfRootWins39
#print axioms rootBudget39
#print axioms rootInteger39
#print axioms compareBounds39
#print axioms diameterIfRootWins39
end OMA.S_oeis_a225551.SolLower39
