import EastSwitch
namespace OMA.S_oeis_a225551.EastSwitch
open KnightRun Shared
open EdgeBridge (After)
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1400000

/-- The two deviations at each of the two actual black turns. k is post-remount. -/
def Side (n k : ℕ) (a x r : ℤ) : Prop :=
  (∀ z : Sq, (z=(x+2,r-3) ∨ z=(x+1,r-3)) → Win n (k+2) (a,a) (x,r) z) ∧
  (∀ z : Sq, (z=(x+1,r-2) ∨ z=(x+3,r-1)) → Win n (k+1) (a+1,a+1) (x,r) z)

theorem pairStep {n k : ℕ} {a x r : ℤ}
    (room : 0 ≤ a ∧ a+2 ≤ x ∧ x+4<n ∧ 3 ≤ r ∧ r<n) (side : Side n k a x r)
    (more : After n k (a+1,a+1) (x+2,r) (x+3,r-2)) :
    After n (k+2) (a,a) (x,r) (x+1,r-2) := by
  have s:=rays (n:=n) (a:=a) (x:=x) (r:=r) (by omega)
  refine ⟨Or.inr ⟨_,(s _).2 (Or.inl rfl)⟩,?_⟩
  intro z hz
  rcases (s _).1 hz with eq|other
  · subst z
    have mv : WMove n (a,a) (x,r) (x+2,r-1) (a+1,a+1) (x,r) := by
      left;exact ⟨rfl,by simp [OnBoard];omega,by simp [KAdj,Prod.ext_iff],
        by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,by simp [KAdj,Prod.ext_iff,abs_le];omega⟩
    have q:=nextShape (n:=n) (i:=a+1) (x:=x) (r:=r) (by omega)
    refine ⟨by simp [Prod.ext_iff],_,_,mv,Or.inr ⟨_,(q _).2 (Or.inl rfl)⟩,?_⟩
    intro f hf
    rcases (q _).1 hf with ret|hit|off
    · exact ⟨by simp [ret,Prod.ext_iff],side.2 _ (Or.inl ret)⟩
    · subst f
      have wm : WMove n (a+1,a+1) (x,r) (x+3,r-2) (a+1,a+1) (x+2,r) := by
        right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff],(1,0),by decide,
          2,by decide,by simp,?_⟩
        intro j _ _;simp [Prod.ext_iff];omega
      exact ⟨by simp [Prod.ext_iff],_,_,wm,more⟩
    · exact ⟨by simp [off,Prod.ext_iff],side.2 _ (Or.inr off)⟩
  · exact ⟨by rcases other with h|h <;> simp [h,Prod.ext_iff],side.1 _ other⟩

/-- e=0 for the odd board and 1 for the even board sharing t. -/
def Face (n : ℕ) (t e : ℤ) : Prop :=
  ((n:ℤ)=2*t-1 ∧ e=0) ∨ ((n:ℤ)=2*t ∧ e=1)

def Bank (t e a : ℤ) (j : ℕ) := (3*t-6+e-a-2*j).toNat

private theorem pump {n : ℕ} {t e a : ℤ} (J : ℕ) (face : Face n t e)
    (space : 2 ≤ a ∧ a+2 ≤ t ∧ t+2*J+2<n ∧ 2*(a+J)+2 ≤ n ∧ e ≤ J)
    (side : ∀ j : ℕ, j<J → Side n (Bank t e a (j+1)) (a+j) (t+2*j) (t+1))
    (stop : Stop n (a+J) (t+2*J) (t+1) ((J:ℤ)-e))
    (d j : ℕ) (index : d+j=J) :
    After n (Bank t e a j) (a+j,a+j) (t+2*j,t+1) (t+2*j+1,t+1-2) := by
  unfold Face at face
  induction d generalizing j with
  | zero =>
    have idj : j=J := by omega
    subst j
    have h:=eastRun (n:=n) (a:=a+J) (x:=t+2*J) (r:=t+1) (g:=(J:ℤ)-e) (by omega) stop
    rwa [show ((n:ℤ)-3-(t+2*J)+((n:ℤ)-1-(a+J))+((J:ℤ)-e)).toNat=Bank t e a J by unfold Bank;omega] at h
  | succ d ih =>
    have h:=ih (j+1) (by omega)
    have more : After n (Bank t e a (j+1)) (a+j+1,a+j+1) (t+2*j+2,t+1) (t+2*j+3,t+1-2) := by
      convert h using 1 <;> (try simp [Prod.ext_iff]) <;> omega
    have step:=pairStep (n:=n) (a:=a+j) (x:=t+2*j) (r:=t+1) (by omega) (side j (by omega)) more
    rwa [show Bank t e a (j+1)+2=Bank t e a j by unfold Bank;omega] at step

/-- Opening clock: the king has advanced to (a,a), and the first planting
of the east cut is white turn a+2. Includes that queen move. -/
theorem switch {n : ℕ} {t e a : ℤ} (J : ℕ) (face : Face n t e)
    (space : 2 ≤ a ∧ a+2 ≤ t ∧ t+2*J+2<n ∧ 2*(a+J)+2 ≤ n ∧ e ≤ J)
    (side : ∀ j : ℕ, j<J → Side n (Bank t e a (j+1)) (a+j) (t+2*j) (t+1))
    (stop : Stop n (a+J) (t+2*J) (t+1) ((J:ℤ)-e)) :
    Win n (2*n-3-n/2-(a+1).toNat) (a,a) (t+2,t+1) (t+1,t-1) := by
  have h:=pump J face space side stop J 0 (by omega)
  simp only [Nat.cast_zero,mul_zero,add_zero] at h
  unfold Face at face
  rw [show 2*n-3-n/2-(a+1).toNat=Bank t e a 0+1 by unfold Bank;omega]
  have wm : WMove n (a,a) (t+2,t+1) (t+1,t-1) (a,a) (t,t+1) := by
    right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff],
      (-1,0),by decide,2,by decide,by simp,?_⟩
    intro j _ _;simp [Prod.ext_iff];omega
  refine ⟨_,_,wm,?_⟩
  rwa [show t+1-2=t-1 by omega] at h

/-- From the actual tight branch. Both other responses to Kc3 remain explicit. -/
theorem tight {n : ℕ} {t e : ℤ} (J : ℕ) (face : Face n t e)
    (space : 5 ≤ t ∧ t+2*J+2<n ∧ 2*(2+(J:ℤ))+2 ≤ n ∧ e ≤ J)
    (side : ∀ j : ℕ, j<J → Side n (Bank t e 2 (j+1)) (2+j) (t+2*j) (t+1))
    (stop : Stop n (2+J) (t+2*J) (t+1) ((J:ℤ)-e))
    (other : ∀ z : Sq, (z=(t-1,t) ∨ z=(t-1,t-1)) →
      Win n (2*n-3-n/2-3) (2,2) (t+2,t+1) z) :
    Win n (2*n-3-n/2-2) (1,1) (t+2,t+1) (t,t) := by
  have h:=switch (a:=2) J face (by omega) side stop
  unfold Face at face
  rw [show 2*n-3-n/2-2=(2*n-3-n/2-3)+1 by omega,show (t,t)=(t+2-2,t+1-1) by simp]
  apply TurnSupport.support (by omega)
  intro z hz
  rcases hz with h₁|h₁|h₁
  · exact other _ (Or.inl (by rw [h₁];simp [Prod.ext_iff];omega))
  · exact other _ (Or.inr (by rw [h₁];simp [Prod.ext_iff];omega))
  · rw [h₁]
    convert h using 1 <;> (try norm_num [Prod.ext_iff]) <;> omega

#print axioms pairStep
#print axioms switch
#print axioms tight
end OMA.S_oeis_a225551.EastSwitch