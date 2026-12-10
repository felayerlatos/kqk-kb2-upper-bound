import CenterLink
namespace OMA.S_oeis_a225551.EastSwitch
open KnightRun Shared Delayed
set_option linter.unnecessarySeqFocus false

/-- Actual king and queen moves reaching all three possible first responses
after J paired advances. This is separate from the all-replies reduction. -/
theorem pairHistory {n : ℕ} (J : ℕ) (a x r : ℤ) (w old z : Sq)
    (space : 0 ≤ a ∧ a+2 ≤ x ∧ x+2*J+2<n ∧ 3 ≤ r ∧ r<n)
    (first : WMove n w old (x+1,r-2) (a,a) (x,r)) (endpt : Rays (x+2*J) r z) :
    Line n (2*J+1) w old (x+1,r-2) (a+J,a+J) (x+2*J,r) z := by
  induction J generalizing a x w old with
  | zero =>
    simpa using Line.step first ((rays (n:=n) (a:=a) (x:=x) (r:=r) (by omega) z).2 (by simpa using endpt)) (.nil _ _ _)
  | succ J ih =>
    have one := (rays (n:=n) (a:=a) (x:=x) (r:=r) (by omega) _).2 (Or.inl rfl)
    have king : WMove n (a,a) (x,r) (x+2,r-1) (a+1,a+1) (x,r) := by
      left;exact ⟨rfl,by simp [OnBoard];omega,by simp [KAdj,Prod.ext_iff],
        by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,by simp [KAdj,Prod.ext_iff,abs_le];omega⟩
    have two := (nextShape (n:=n) (i:=a+1) (x:=x) (r:=r) (by omega) _).2 (Or.inr (Or.inl rfl))
    have queen : WMove n (a+1,a+1) (x,r) ((x+2)+1,r-2) (a+1,a+1) (x+2,r) := by
      right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff],
        (1,0),by decide,2,by decide,by simp,?_⟩
      intro j _ _;simp [Prod.ext_iff];omega
    have tail:=ih (a+1) (x+2) (a+1,a+1) (x,r) (by omega) queen
      (by rwa [show x+2+2*J=x+2*(J+1:ℕ) by omega])
    have eqn : x+2+1=x+3 := by omega
    rw [eqn] at tail
    have h:=Line.step first one (Line.step king two tail)
    convert h using 1 <;> (try simp [Prod.ext_iff]) <;> omega

/-- Conditional on following copies to the east edge. s counts south-only
queen restores. Every east-going restore advances the queen file once. -/
theorem edgeClock {n : ℕ} {t e a : ℤ} (face : Face n t e) (size : 5 ≤ t)
    (J s : ℕ) :
    let T : ℤ:=((2*n-3-n/2:ℕ):ℤ)
    let used := a+2+2*J+((n:ℤ)-3-(t+2*J))+s
    let height := (n:ℤ)-1-(a+J)
    T-used-height=(J:ℤ)-s-e ∧ (used+height ≤ T ↔ (s:ℤ)+e ≤ J) := by
  unfold Face at face
  dsimp only
  omega

/-- In a separate seal / king approach / queen head-mate sequence, every
king move changes inward distance by at most one. -/
theorem approachLength (h : ℤ) (path : List ℤ) (unit : ∀ z ∈ path, z ≤ 1)
    (arrive : h-2 ≤ path.sum) : h ≤ (path.length:ℤ)+2 := by
  have stepCount : path.sum ≤ (path.length:ℤ) := by
    clear arrive
    induction path with
    | nil => simp
    | cons z rest ih =>
      have hz:=unit z (by simp)
      have hr:=ih (by intro u hu;exact unit u (by simp [hu]))
      simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      omega
  omega

#print axioms pairHistory
#print axioms edgeClock
#print axioms approachLength
end OMA.S_oeis_a225551.EastSwitch