import KingFirst
namespace OMA.S_oeis_a225551.EastSwitch
open KnightRun
set_option linter.unnecessarySeqFocus false

private theorem shape {n : ℕ} {u i h b f g : ℤ} (room : 1 ≤ u ∧ u+2<n)
    (pos : 2 ≤ h ∧ 0 ≤ b ∧ b ≤ u) :
    BMove n (i,h) (u+2,1) (b,0) (f,g) ↔
      g=0 ∧ 0 ≤ f ∧ f ≤ u ∧ (f=b-1 ∨ f=b+1) := by
  rw [Rail.rail_replies n i (u+2) b f g (Or.inl (by omega)) (by omega) pos.1]
  unfold Rail.Escape Rail.Far
  omega

private theorem live {n : ℕ} {u i h b : ℤ} (room : 1 ≤ u ∧ u+2<n)
    (pos : 2 ≤ h ∧ 0 ≤ b ∧ b ≤ u) : ∃ z, BMove n (i,h) (u+2,1) (b,0) z := by
  by_cases low : b=0
  · exact ⟨(1,0),(shape room pos).2 (by omega)⟩
  · exact ⟨(b-1,0),(shape room pos).2 (by omega)⟩

private theorem headReady {n k : ℕ} {i h b u : ℤ} (ready : h=2 ∧ i-1 ≤ b ∧ b ≤ i+1)
    (board : 0 ≤ b ∧ b<n ∧ 2 < n) (cap : b ≤ u) :
    Win n (k+1) (i,h) (u+2,1) (b,0) := by
  obtain ⟨rfl,close⟩:=ready
  have mv : WMove n (i,2) (u+2,1) (b,0) (i,2) (b,1) := by
    right;refine ⟨rfl,by simp [OnBoard];omega,by simp,by simp,(-1,0),by decide,
      (u+2-b).toNat,by omega,by simp [Prod.ext_iff] <;> omega,?_⟩
    intro j _ _;simp
  have m:=Rail.head_no_reply n i b (by simp [abs_le];omega)
  exact ⟨_,_,mv,Or.inl m.1,fun z hz => (m.2 z hz).elim⟩

/-- A king turn reduces the height and tracks the actual rail occupant at once.
Only the endpoint on its current side is charged until horizontal contact. -/
theorem joint {n : ℕ} {u : ℤ} (room : 1 ≤ u ∧ u+2<n)
    (k : ℕ) (i h b : ℤ) (board : 0 ≤ i ∧ i<n ∧ 2 ≤ h ∧ h<n ∧ 0 ≤ b ∧ b ≤ u)
    (time : h-2 ≤ k ∧ (b+1 < i → i-1 ≤ k) ∧ (i+1 < b → u-1-i ≤ k)) :
    Win n (k+1) (i,h) (u+2,1) (b,0) := by
  induction k generalizing i h b with
  | zero =>
    have ready : h=2 ∧ i-1 ≤ b ∧ b ≤ i+1 := by omega
    exact headReady ready (by omega) (by omega)
  | succ k ih =>
    by_cases ready : h=2 ∧ i-1 ≤ b ∧ b ≤ i+1
    · exact headReady ready (by omega) (by omega)
    let I:=min (i+1) (max (i-1) b)
    let H:=max 2 (h-1)
    have bd : 0 ≤ I ∧ I<n ∧ 2 ≤ H ∧ H<n ∧ H-2 ≤ k := by dsimp [I,H];omega
    have mv : WMove n (i,h) (u+2,1) (b,0) (I,H) (u+2,1) := by
      left;refine ⟨rfl,by simp [OnBoard];omega,?_,by simp [Prod.ext_iff] <;> omega,
        by simp [Prod.ext_iff] <;> omega,by simp [KAdj,abs_le,Prod.ext_iff];omega⟩
      simp [KAdj,abs_le,Prod.ext_iff,I,H];omega
    refine ⟨_,_,mv,Or.inr (live room (by omega)),?_⟩
    rintro ⟨f,g⟩ bm
    obtain ⟨rfl,lo,hi,step⟩:=(shape room (by omega)).1 bm
    refine ⟨by simp,?_⟩
    have tm : H-2 ≤ k ∧ (f+1<I → I-1 ≤ k) ∧ (I+1<f → u-1-I ≤ k) := by
      dsimp [I,H];omega
    exact ih I H f (by omega) tm

/-- Includes the sealing queen move and the final mate. Coordinates are measured
along the physical edge and inward from it respectively. -/
theorem landing {n : ℕ} {i h r b : ℤ} (room : 3 ≤ r ∧ r+1<n)
    (king : 0 ≤ i ∧ i<n ∧ 3 ≤ h ∧ h<n) (range : 0 ≤ b ∧ b ≤ r-1)
    (balance : i-1 ≤ h-2 ∧ r-2-i ≤ h-2) :
    Win n h.toNat (i,h) (r,2) (b,0) := by
  let k:=(h-2).toNat
  rw [show h.toNat=(k+1)+1 by dsimp [k];omega]
  have mv : WMove n (i,h) (r,2) (b,0) (i,h) (r+1,1) := by
    right;exact ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff] <;> omega,by simp,
      (1,-1),by decide,1,by decide,by simp,by intro l _ _;omega⟩
  have eqn : (r-1)+2=r+1 := by omega
  have spec:=fun f g => @shape n (r-1) i h b f g (by omega) (by omega)
  have alive:=@live n (r-1) i h b (by omega) (by omega)
  rw [eqn] at alive
  refine ⟨_,_,mv,Or.inr alive,?_⟩
  rintro ⟨f,g⟩ bm
  simp only [eqn] at spec
  obtain ⟨rfl,lo,hi,_⟩:=(spec f g).1 bm
  refine ⟨by simp,?_⟩
  rw [← eqn]
  exact joint (u:=r-1) (by omega) k i h f (by omega) (by dsimp [k];omega)

#print axioms landing
end OMA.S_oeis_a225551.EastSwitch