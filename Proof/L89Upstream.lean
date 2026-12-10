import L89Tie

namespace OMA.S_oeis_a225551.SolLower89
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68
  SolLower69 SolLower71 SolLower72 SolLower81 SolLower85 SolLower86 SolLower87 SolLower88
open private legalOff57 from L57Vane

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2600000

def diagHigh89 (i : ℕ) : P45 := if i%2=1 then (2,2) else (2,3)

local macro "g89u" : tactic =>
  `(tactic| (simp [diagHigh89,loc72,pt71,diagC69,orig38,add45,sub45,sideDist42,uf71,dec68,
    OnBoard,KAdj,Apart,abs_le,close57,Prod.ext_iff,DefenseLine,floors45,width45,deepB85] at * <;> omega))

theorem diagHighLine89 {l i : ℕ} (big : 9≤l) (pos : 1≤i) (before : i<l) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) i 0
      ((i:ℤ),(i:ℤ)) (1,0) (loc72 l (diagHigh89 i)) := by
  induction i with
  | zero => omega
  | succ i ih =>
    cases i with
    | zero =>
      have K : WMove (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (1,1) (1,0) :=
        Or.inl ⟨rfl,by g89u,by g89u,by g89u,by g89u,by g89u⟩
      have P : BMove (2*l+1) (1,1) (1,0) (orig38 (l:ℤ)) (loc72 l (diagHigh89 1)) ∧
          loc72 l (diagHigh89 1)≠(1,0) :=
        legalOff57 (by g89u) (by g89u) (by g89u) (by g89u)
      exact RootLine38.nil.king K P.1 P.2
    | succ j =>
      have earlier := ih (by omega) (by omega)
      have a : WMove (2*l+1) (((j+1:ℕ):ℤ),((j+1:ℕ):ℤ)) (1,0)
          (loc72 l (diagHigh89 (j+1))) (((j+1+1:ℕ):ℤ),((j+1+1:ℕ):ℤ)) (1,0) := by
        have p0 (i : ℕ) : (loc72 l (diagHigh89 i)).1=(l:ℤ)+2 := by
          unfold diagHigh89
          split <;> g89u
        refine Or.inl ⟨rfl,by g89u,by g89u,by g89u,?_,?_⟩
        · have h := p0 (j+1)
          simp [Prod.ext_iff]
          omega
        · have h := p0 (j+1)
          simp [KAdj,abs_le]
          omega
      have r : BMove (2*l+1) (((j+1+1:ℕ):ℤ),((j+1+1:ℕ):ℤ)) (1,0)
          (loc72 l (diagHigh89 (j+1))) (loc72 l (diagHigh89 (j+1+1))) ∧
          loc72 l (diagHigh89 (j+1+1))≠(1,0) := by
        by_cases parity : (j+1)%2=1
        · have nxt : (j+1+1)%2≠1 := by omega
          simp only [diagHigh89,parity,if_true,nxt,if_false]
          exact legalOff57 (by g89u) (by g89u) (by g89u) (by g89u)
        · have nxt : (j+1+1)%2=1 := by omega
          simp only [diagHigh89,parity,if_false,nxt,if_true]
          exact legalOff57 (by g89u) (by g89u) (by g89u) (by g89u)
      exact earlier.king a r.1 r.2

theorem diagRealCross89 {l : ℕ} (big : 9≤l) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) l 0
      ((l:ℤ),(l:ℤ)) (1,0) (loc72 l deepB85) := by
  have prev := diagHighLine89 (i:=l-1) big (by omega) (by omega)
  have h : ((l-1:ℕ):ℤ)=(l:ℤ)-1 := by omega
  have old (b : P45) (sel : b=(2,2) ∨ b=(2,3)) :
      WMove (2*l+1) (((l-1:ℕ):ℤ),((l-1:ℕ):ℤ)) (1,0) (loc72 l b)
        ((l:ℤ),(l:ℤ)) (1,0) ∧
      BMove (2*l+1) ((l:ℤ),(l:ℤ)) (1,0) (loc72 l b) (loc72 l deepB85) ∧ loc72 l deepB85≠(1,0) := by
    rcases sel with rfl|rfl <;>
      exact ⟨Or.inl ⟨rfl,by g89u,by g89u,by g89u,by g89u,by g89u⟩,
        legalOff57 (by g89u) (by g89u) (by g89u) (by g89u)⟩
  have sel : diagHigh89 (l-1)=(2,2) ∨ diagHigh89 (l-1)=(2,3) := by
    unfold diagHigh89
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have p := old _ sel
  have result := prev.king p.1 p.2.1 p.2.2
  rw [show l-1+1=l by omega] at result
  exact result

/-- At a centred White King the literal all-face two-layer
voucher is impossible, for ANY Black reply, not merely
the selected (1,2) seat. -/
theorem centredNoFullVoucher89 {l : ℕ} {q b : P45}
    (st : Start (2*l+1) ((l:ℤ),(l:ℤ)) q b) :
    ¬floors45 (2*l+1) (uf71 ((l:ℤ)-1)) b := by
  intro f
  have w := f .west
  have e := f .east
  have s := f .south
  have n := f .north
  have bounds : |(l:ℤ)-b.1|≤1 ∧ |(l:ℤ)-b.2|≤1 := by
    simp [sideDist42,uf71,abs_le] at w e s n ⊢
    omega
  exact st.2.2.2.2.2.2.1 ⟨st.2.2.2.2.2.1,bounds.1,bounds.2⟩

/-- An earlier legal seat redirects the real diagonal approach.
It does not, by itself, prove the remaining clock: the two fast
directions at (-1,-1) are now West/South, not all four equally. -/
theorem blockCentreEarlier89 {l : ℕ} (big : 9≤l) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l-1) 0
      (loc72 l (-1,-1)) (1,0) (loc72 l (1,1)) ∧
    ¬WMove (2*l+1) (loc72 l (-1,-1)) (1,0) (loc72 l (1,1)) ((l:ℤ),(l:ℤ)) (1,0) ∧
    floors45 (2*l+1) (uf71 ((l:ℤ)-1)) (loc72 l (1,1)) := by
  have hist := diagHighLine89 (i:=l-3) big (by omega) (by omega)
  have p0 : (((l-3:ℕ):ℤ),((l-3:ℕ):ℤ))=loc72 l (-3,-3) := by g89u
  rw [p0] at hist
  have a : WMove (2*l+1) (loc72 l (-3,-3)) (1,0) (loc72 l (diagHigh89 (l-3)))
      (loc72 l (-2,-2)) (1,0) := by
    unfold diagHigh89
    split <;> exact Or.inl ⟨rfl,by g89u,by g89u,by g89u,by g89u,by g89u⟩
  have r : BMove (2*l+1) (loc72 l (-2,-2)) (1,0) (loc72 l (diagHigh89 (l-3))) (loc72 l (1,2)) ∧
      loc72 l (1,2)≠(1,0) := by
    unfold diagHigh89
    split <;> exact legalOff57 (by g89u) (by g89u) (by g89u) (by g89u)
  have b : WMove (2*l+1) (loc72 l (-2,-2)) (1,0) (loc72 l (1,2))
      (loc72 l (-1,-1)) (1,0) :=
    Or.inl ⟨rfl,by g89u,by g89u,by g89u,by g89u,by g89u⟩
  have next : BMove (2*l+1) (loc72 l (-1,-1)) (1,0) (loc72 l (1,2)) (loc72 l (1,1)) ∧
      loc72 l (1,1)≠(1,0) := legalOff57 (by g89u) (by g89u) (by g89u) (by g89u)
  have path := (hist.king a r.1 r.2).king b next.1 next.2
  rw [show l-3+1+1=l-1 by omega] at path
  refine ⟨path,?_,?_⟩
  · rintro (k|q)
    · apply k.2.2.2.2.2
      g89u
    · have eq := q.1
      g89u
  · intro s
    cases s <;> g89u

#print axioms diagRealCross89
#print axioms centredNoFullVoucher89
#print axioms blockCentreEarlier89
end OMA.S_oeis_a225551.SolLower89
