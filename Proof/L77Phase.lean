import L77Kernel

namespace OMA.S_oeis_a225551.SolLower77
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower68 SolLower74 SolLower75 SolLower76
open private apart41 changed41 from L41Rebate
set_option linter.unnecessarySeqFocus false

/-- The history anchor is independent of the two active seats.
In particular an actual opening can start in the hot endpoint
or enter the pair via the first White King turn. -/
theorem followAnchored77 {l j k : ℕ} {w q b A B C : P45} (big : 9≤l) (pair0 : OneHotPair76 l q A B)
    (hist : LowLine74 (2*l+1) (l:ℤ) 1 (0,0) q C j 0 w q b)
    (seat : b=A ∨ b=B) (win : Win (2*l+1) k w q b) :
    3*(l:ℤ)-4≤((j+k:ℕ):ℤ) ∨ Nonempty (FreshCut76 l (j+k) q C) ∨
      ∃ x : SpentCut76 l (j+k) q C, 1≤x.z := by
  induction k generalizing j w b with
  | zero => exact win.elim
  | succ k ih =>
    have prior := lowAt74 hist
    obtain ⟨U,V,m,_,all⟩ := win
    rcases m with K|Q
    · have e := K.1
      subst V
      have mv : WMove (2*l+1) w q b U q := Or.inl K
      by_cases low : below74 (l:ℤ) 1 U
      · obtain ⟨f,rep,nq,seat'⟩ := oneHotStep76 pair0 prior K.2.2.1 seat
        have h := ih (hist.king mv rep nq low) seat' (all f rep).2
        have time : j+1+k=j+(k+1) := by omega
        exact time ▸ h
      · have gap := apart41 K.2.2.2.2.1 K.2.2.2.2.2
        obtain ⟨f,rep,hot⟩ := oneHotCross76 (k:=k) pair0 prior K.2.2.1 K.2.2.2.1 gap seat
        obtain ⟨nq,next⟩ := all f rep
        exact Or.inr (Or.inl ⟨⟨j+1,k,U,f,(forgetLow74 hist).king mv rep nq,
          low,by omega,hot.resolve_left nq,next⟩⟩)
    · have e := Q.1
      subst U
      have p : pairPoint74 (l:ℤ) 1 1 b := by
        rcases seat with rfl|rfl
        · exact pair0.posA
        · exact pair0.posB
      have bx : 1≤b.1 ∧ b.1+1<(2*l+1:ℕ) := by simp [pairPoint74] at p; omega
      have byy : 1≤b.2 ∧ b.2+1<(2*l+1:ℕ) := by simp [pairPoint74] at p; omega
      have cap : Cap38 ((l:ℤ)+1) b := ⟨p.1,p.2.1⟩
      have d := p.2.2
      obtain take|⟨f,rep,pair⟩ := pairReset38 Q.2.1 Q.2.2.2.1 bx byy cap d (Or.inl prior)
      · exact ((all _ take).1 rfl).elim
      · obtain ⟨nq,next⟩ := all f rep
        have path := hist.queen (Or.inr Q) (changed41 Q.2.2.2.2) rep nq
        have pp : Pair38 (2*l+1) (2*(l:ℤ)+1) ((l:ℤ)+(1+((0+1:ℕ):ℤ))) V f := by
          simpa [add_assoc] using pair
        have out := followThreshold76 (c:=1) (t:=0) (by push_cast; omega) (by omega) (by decide)
          (by simp : ((0,0):P45).1≤(0:ℤ) ∧ ((0,0):P45).2≤(0:ℤ)) path rep.1 pp next
        have time : j+(0+1)+k=j+(k+1) := by omega
        rcases out with h|⟨x,h⟩
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr (time ▸ ⟨x,by simpa using h⟩))

#print axioms followAnchored77
end OMA.S_oeis_a225551.SolLower77
