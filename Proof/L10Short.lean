module
public import L10HoldQ
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower10
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

local macro "geos" : tactic =>
  `(tactic| (simp [west,north,south,Frame4.transpose,Frame4.mirror,Frame4.chain,Frame4.identity,
    coreFrame,DeepArrival.FileMirror.rot,tr,N,Free,Edge,OnBoard,DefenseLine,Apart,KAdj,abs_le,Prod.ext_iff] <;> omega))

def ShortRow (k : ℤ) : Prop := k=5 ∨ k=6 ∨ k=7

/-- The actual short-west seat pair at the early bank. -/
theorem shortMount {s : ℕ} {p : Pt} {k : ℤ}
    (rows : ShortRow k) (low : ¬DefenseLine p (0,k)) (high : ¬DefenseLine p (0,k+1)) :
    BMove (N s) (W0 s) (place s p) (B0 s) (place s (0,k+1)) ∧
      Fence s (west s) (s:ℤ) 0 (s:ℤ) 2 2 (W0 s) (place s p) (place s (0,k+1)) := by
  unfold ShortRow at rows
  refine ⟨replyOffRay (by geos) (by geos) (by geos) (liftOff high),
    ⟨by omega,by omega,⟨(west s).toFun (place s (0,k)),?_,?_,westOff high,?_,?_,?_,westOff low⟩,by geos,?_⟩⟩
  · geos
  · geos
  · geos
  · geos
  · geos
  · rw [shiftedDebt,show pathDebt (4,4) (3,6) 2=0 by decide]; omega

/-- White cannot cross at the first king move after shortening the line. -/
theorem shortFirstSwap {s : ℕ} {p U : Pt} {k : ℤ}
    (rows : ShortRow k) (low : ¬DefenseLine p (0,k))
    (m : WMove (N s) (W0 s) (place s p) (place s (0,k+1)) U (place s p)) :
    (s:ℤ)+2≤U.1 ∧ BMove (N s) U (place s p) (place s (0,k+1)) (place s (0,k)) := by
  unfold ShortRow at rows
  have adj := (sameQueenKing m).1
  have sep : (s:ℤ)+2≤U.1 := by
    simp [KAdj,abs_le,tr] at adj
    omega
  exact ⟨sep,replyOffRay (by geos) (by geos) (by geos) (liftOff low)⟩

/-- If both short seats are outside the queen lines, the only way to
    attack all three inward spots on the low side is the point one
    column in and two rows down. This is an algebraic implication,
    not a check restricted to a collection of queen positions. -/
theorem offThree {p : Pt} {k : ℤ}
    (lo : ¬DefenseLine p (0,k)) (hi : ¬DefenseLine p (0,k+1))
    (a : DefenseLine p (0,k-1)) (b : DefenseLine p (1,k-1)) (c : DefenseLine p (1,k)) :
    p=(1,k-2) := by
  simp [DefenseLine,Prod.ext_iff] at *
  by_cases hx : p.1=1
  · omega
  · omega

private theorem queenRay {s : ℕ} {p : Pt}
    (m : WMove (N s) (W0 s) (Q0 s) (B0 s) (W0 s) (place s p)) :
    DefenseLine (4,5) p := by
  rcases m with ⟨_,_,a,_⟩|⟨_,_,_,_,r⟩
  · exact (a.1 rfl).elim
  · obtain ⟨d,hd,k,_,eq,_⟩ := r
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [DefenseLine,tr,Prod.ext_iff] at eq ⊢ <;> omega

private theorem southShort {s : ℕ} {p V a : Pt} {k : ℤ}
    (rows : ShortRow k) (lo : ¬DefenseLine p (0,k)) (safe : ¬DefenseLine p a)
    (x : V.1=(s:ℤ)+1) (y : (s:ℤ)+k+2≤V.2)
    (credit : 0≤pathDebt (center s) V 4) (which : a=(0,k-1) ∨ a=(1,k-1) ∨ a=(1,k)) :
    BMove (N s) V (place s p) (place s (0,k)) (place s a) ∧
      Fence s (south s) ((s:ℤ)+k) 0 (s:ℤ) 4 2 V (place s p) (place s a) := by
  unfold ShortRow at rows
  rcases which with rfl|rfl|rfl <;> refine
    ⟨replyOffRay (by geos) (by geos) (by geos) (liftOff safe),
      ⟨by omega,by omega,⟨(south s).toFun (place s (0,k)),?_,?_,?_,?_,?_,?_,?_⟩,by geos,by omega⟩⟩ <;>
    try first | exact liftOff safe | exact liftOff lo | geos

/-- All actual second-king exits when the first move from the early
    bank chose the short pair. North (white lower) can swap directly.
    South needs one inward step, but the only algebraic spoiler is
    off the original queen ray at either attainable row. -/
theorem shortSecond {s : ℕ} {p U V : Pt} {k : ℤ}
    (rows : ShortRow k) (lo : ¬DefenseLine p (0,k)) (hi : ¬DefenseLine p (0,k+1))
    (qm : WMove (N s) (W0 s) (Q0 s) (B0 s) (W0 s) (place s p))
    (first : WMove (N s) (W0 s) (place s p) (place s (0,k+1)) U (place s p))
    (second : WMove (N s) U (place s p) (place s (0,k)) V (place s p)) :
    ∃ f, BMove (N s) V (place s p) (place s (0,k)) f ∧
      (Fence s (west s) (s:ℤ) 0 (s:ℤ) 4 2 V (place s p) f ∨
       Fence s (north s) ((s:ℤ)+8-k) 0 (s:ℤ) 4 2 V (place s p) f ∨
       Fence s (south s) ((s:ℤ)+k) 0 (s:ℤ) 4 2 V (place s p) f) := by
  have start : spread (center s) (W0 s)=2 := by
    have h := show pathDebt (center s) (W0 s) 2 = 0 by rw [shiftedDebt]; decide
    unfold pathDebt at h
    omega
  have adj0 := (sameQueenKing first).1
  have ⟨adj1,_,far⟩ := sameQueenKing second
  have dist0 := spreadStep (A:=center s) adj0
  have dist1 := spreadStep (A:=center s) adj1
  have credit : 0≤pathDebt (center s) V 4 := by unfold pathDebt; omega
  have old := (shortFirstSwap rows lo first).1
  have bounds : (s:ℤ)+1≤V.1 ∧ V.2≤(s:ℤ)+8 := by
    simp [KAdj,abs_le,tr] at adj0 adj1
    omega
  have ks := rows
  unfold ShortRow at ks
  by_cases stay : (s:ℤ)+2≤V.1
  · refine ⟨place s (0,k+1),replyOffRay (by geos) (by geos) (by geos) (liftOff hi),
      Or.inl ⟨by omega,by omega,⟨(west s).toFun (place s (0,k)),?_,?_,westOff hi,?_,?_,?_,westOff lo⟩,by geos,by omega⟩⟩
    all_goals geos
  · have x : V.1=(s:ℤ)+1 := by omega
    have y : V.2≤(s:ℤ)+k-2 ∨ (s:ℤ)+k+2≤V.2 := by
      simp [KAdj,abs_le,Prod.ext_iff,tr,x] at far
      omega
    rcases y with lower|upper
    · refine ⟨place s (0,k+1),replyOffRay (by geos) (by geos) (by geos) (liftOff hi),
        Or.inr (Or.inl ⟨by omega,by omega,⟨(north s).toFun (place s (0,k)),?_,?_,?_,?_,?_,?_,?_⟩,by geos,by omega⟩)⟩
      all_goals
        first
        | (intro line; simp [north,coreFrame,Frame4.mirror,Frame4.chain,Frame4.transpose,
              DeepArrival.FileMirror.rot,tr,N,DefenseLine] at line;
           unfold DefenseLine at lo hi; omega)
        | geos
    · have ray := queenRay qm
      have forbid : p≠(1,k-2) := by
        intro eq
        subst p
        simp [DefenseLine] at ray
        omega
      have new : ∃ a : Pt, ¬DefenseLine p a ∧ (a=(0,k-1) ∨ a=(1,k-1) ∨ a=(1,k)) := by
        by_cases A : DefenseLine p (0,k-1)
        · by_cases B : DefenseLine p (1,k-1)
          · by_cases C : DefenseLine p (1,k)
            · exact (forbid (offThree lo hi A B C)).elim
            · exact ⟨_,C,Or.inr (Or.inr rfl)⟩
          · exact ⟨_,B,Or.inr (Or.inl rfl)⟩
        · exact ⟨_,A,Or.inl rfl⟩
      obtain ⟨a,good,which⟩ := new
      obtain ⟨r,f⟩ := southShort rows lo good x upper credit which
      exact ⟨_,r,Or.inr (Or.inr f)⟩

#print axioms shortMount
#print axioms shortFirstSwap
#print axioms offThree
#print axioms shortSecond
end OMA.S_oeis_a225551.SolLower10
