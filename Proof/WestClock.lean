import OpenRoof
namespace OMA.S_oeis_a225551.WestClock
open KnightRun Shared EvenWindow SouthTurn
open EdgeBridge (After)
set_option linter.unnecessarySeqFocus false

/-- Working below v=6 uses the true floor. Pure west and southeast
spend one unit; southwest spends one while reducing the bound by three. -/
theorem descent {n : ℕ} (big : 11<n) (k : ℕ) (u v : ℤ)
    (space : 3≤u ∧ 5≤v ∧ v+2<n ∧ u+v≤(n:ℤ)+2)
    (clock : 2*v+u-10≤(k:ℤ)) : After n k (2,2) (u,v) (u-2,v-1) := by
  induction k generalizing u v with
  | zero => omega
  | succ k ih =>
    by_cases low : v=5
    · subst v
      have p:=roof big u 5 (by omega) (Or.inl rfl)
      exact ⟨p.1,fun z m => ⟨(p.2 z m).1,liftBudget (p.2 z m).2 (by omega)⟩⟩
    have spec:=replies (n:=n) (u:=u) (v:=v) (by omega)
    refine ⟨Or.inr ⟨_,(spec _).2 (Or.inl rfl)⟩,?_⟩
    rintro ⟨f,g⟩ bm
    have ray:=(spec _).1 bm
    have shape:=ray
    simp [SouthTurn.Replies,Prod.ext_iff] at shape
    refine ⟨by simp [Prod.ext_iff];omega,?_⟩
    by_cases wall : f=0
    · have eq : u=3 := by omega
      subst u;subst f
      exact liftBudget (westWin (n:=n) (v:=v) (g:=g) (by omega) (by omega)) (by omega)
    have mv:=remount (n:=n) (by omega) ray (by omega)
    refine ⟨_,_,mv,?_⟩
    change After n k (2,2) (f+2,g+1) (f,g)
    have nxt:=ih (f+2) (g+1) (by omega) (by omega)
    simpa only [add_sub_cancel_right] using nxt

theorem bothBands {n : ℕ} (t : ℤ) (face : (n:ℤ)=2*t) (sz : 6≤t) : Bands n t := by
  intro C d lo mode hi
  let u:ℤ:=(n:ℤ)-1-C
  let v:=C+4-2*d
  have coords : u=(n:ℤ)-1-C ∧ v=C+4-2*d := ⟨rfl,rfl⟩
  have ray : SouthTurn.Replies u v (u-3,v-1) := Or.inr (Or.inr rfl)
  have mv:=remount (n:=n) (by omega) ray (by omega)
  rw [show u-3+2=u-1 by omega,show v-1+1=v by omega] at mv
  have tail : After n ((n:ℤ)-4+C-2*d).toNat (2,2) (u-1,v) (u-3,v-1) := by
    by_cases high : 5≤v
    · have h:=descent (n:=n) (by omega) ((n:ℤ)-4+C-2*d).toNat (u-1) v (by omega) (by omega)
      rwa [show u-1-2=u-3 by omega] at h
    · have h:=roof (n:=n) (by omega) (u-1) v (by omega) (by omega)
      rw [show u-1-2=u-3 by omega] at h
      convert h using 1 <;> omega
  have p : Win n (((n:ℤ)-4+C-2*d).toNat+1) (2,2) (u,v) (u-3,v-1) := ⟨_,_,mv,tail⟩
  convert p using 1 <;> (try simp [Prod.ext_iff]) <;> omega

theorem evenFourth {n : ℕ} (t : ℤ) (face : (n:ℤ)=2*t) (sz : 5≤t) :
    Win n (2*n-3-n/2-3) (2,2) (t+2,t+1) (t+1,t-1) :=
  reducedFourth t face sz (bothBands t face)

/-- At the tight second-turn node only the two stated siblings remain. -/
theorem twoRemaining {n : ℕ} (t : ℤ) (face : (n:ℤ)=2*t) (sz : 5≤t)
    (other : ∀ z : Sq, (z=(t-1,t) ∨ z=(t-1,t-1)) →
      Win n (2*n-3-n/2-3) (2,2) (t+2,t+1) z) :
    Win n (2*n-3-n/2-2) (1,1) (t+2,t+1) (t,t) := by
  have h:=evenFourth t face sz
  rw [show 2*n-3-n/2-2=(2*n-3-n/2-3)+1 by omega,show (t,t)=(t+2-2,t+1-1) by simp]
  apply TurnSupport.support (by omega)
  intro z hz
  rcases hz with p|p|p
  · exact other _ (Or.inl (by rw [p];simp [Prod.ext_iff];omega))
  · exact other _ (Or.inr (by rw [p];simp [Prod.ext_iff];omega))
  · rw [p]
    convert h using 1 <;> (try norm_num [Prod.ext_iff]) <;> omega

#print axioms twoRemaining
#print axioms descent
#print axioms bothBands
#print axioms evenFourth
end OMA.S_oeis_a225551.WestClock
