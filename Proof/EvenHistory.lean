import EvenWindow
namespace OMA.S_oeis_a225551.EvenWindow
open KnightRun Shared EastSwitch SouthTurn Delayed
open EdgeBridge (After)
open private diagonal from SouthHistory
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1200000

/-- From either actual third-move exit, the even board reaches the window
one copy before the old rim. Every possible reply at the window is paid. -/
theorem windowHistory {n : ℕ} (t : ℤ) (face : (n:ℤ)=2*t) (size : 5≤t) :
    let j:=(t-5).toNat
    Line n (j+1) (2,2) (t+2,t+1) (t+1,t-1) (2,2) ((n:ℤ)-2,5) ((n:ℤ)-3,3) ∧
    After n (2*n-3-n/2-(4+j)) (2,2) ((n:ℤ)-2,5) ((n:ℤ)-4,4) := by
  dsimp only
  have leg : WMove n (2,2) (t+2,t+1) ((t+3)-2,t-1) (2,2) (t+3,t) := by
    right;exact ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,
      (1,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro j _ _;omega⟩
  have path:=diagonal (t-5).toNat (t+3) t _ _ (by omega) leg
  constructor
  · convert path using 1 <;> simp [Prod.ext_iff] <;> omega
  · have h:=gate (n:=n) (by omega) 5 (Or.inr rfl)
    convert h using 1 <;> simp [price] <;> omega

/-- The only remaining callbacks under the alternative fourth move.
The first pure west occurs before the gate and before two SW copies. -/
def WestOnly (n : ℕ) (t : ℤ) : Prop := ∀ j d : ℕ, d≤j → d≤1 →
  let u:=t+3+j-2*d
  let v:=t-j
  u<(n:ℤ)-2 → Win n (2*n-3-n/2-(4+j)) (2,2) (u,v) (u-3,v-1)

private theorem tree {n : ℕ} {t : ℤ} (face : (n:ℤ)=2*t) (sz : 5≤t)
    (bn : 11<n) (west : WestOnly n t) (k j d : ℕ) (u v : ℤ)
    (path : d≤j ∧ d≤1 ∧ u=t+3+j-2*d ∧ v=t-j ∧ u≤(n:ℤ)-2)
    (time : (k:ℤ)=3*t-7-j) : After n k (2,2) (u,v) (u-2,v-1) := by
  induction k generalizing j d u v with
  | zero => omega
  | succ k ih =>
    by_cases rim : u=(n:ℤ)-2
    · subst u
      have rv : v=3 ∨ v=5 := by omega
      have h:=gate (n:=n) (by omega) v rv
      have cost : ((n:ℤ)-3+price v).toNat=k+1 := by unfold price;split_ifs <;> omega
      rwa [cost,show (n:ℤ)-4=(n:ℤ)-2-2 by omega] at h
    have spec:=SouthTurn.replies (n:=n) (u:=u) (v:=v) (by omega)
    refine ⟨Or.inr ⟨_,(spec _).2 (Or.inl rfl)⟩,?_⟩
    intro z bm
    have update (j' d' : ℕ) (f g : ℤ) (hit : SouthTurn.Replies u v (f,g))
        (diag : j'=j+1 ∧ d'≤j' ∧ d'≤2 ∧ f+2=t+3+j'-2*d' ∧ g+1=t-j' ∧ f+2≤(n:ℤ)-2) :
        Win n (k+1) (2,2) (u,v) (f,g) := by
      have wm:=remount (n:=n) (by omega) hit (by omega)
      refine ⟨_,_,wm,?_⟩
      change After n k (2,2) (f+2,g+1) (f,g)
      by_cases enough : d'=2
      · have h:=fundedTree (n:=n) (t:=t) (eps:=1) (u:=f+2) (v:=g+1) (j:=j') (d:=d') (s:=0)
          bn (Or.inr ⟨face,rfl⟩) sz (by omega) diag.2.2.2.2.1 (by omega) (by omega)
        rw [show 2*n-3-n/2-(4+j'+0)=k by omega] at h
        simpa only [add_sub_cancel_right] using h
      have h:=ih j' d' (f+2) (g+1) (by omega) (by omega)
      simpa only [add_sub_cancel_right] using h
    rcases (spec z).1 bm with a|b|c
    · subst z;exact ⟨by simp [Prod.ext_iff],update (j+1) (d+1) _ _ (Or.inl rfl) (by omega)⟩
    · subst z;exact ⟨by simp [Prod.ext_iff],update (j+1) d _ _ (Or.inr (Or.inl rfl)) (by omega)⟩
    · subst z
      have h:=west j d path.1 path.2.1
      dsimp only at h
      rw [← path.2.2.1,← path.2.2.2.1] at h
      have rr:=h (by omega)
      rw [show 2*n-3-n/2-(4+j)=k+1 by omega] at rr
      exact ⟨by simp [Prod.ext_iff],rr⟩

theorem fourth {n : ℕ} (t : ℤ) (face : (n:ℤ)=2*t) (sz : 5≤t) (west : WestOnly n t) :
    Win n (2*n-3-n/2-3) (2,2) (t+2,t+1) (t+1,t-1) := by
  have h : After n (2*n-3-n/2-4) (2,2) (t+3,t) (t+3-2,t-1) := by
    by_cases small : n=10
    · subst n
      have e : t=5 := by omega
      subst t
      exact gate (n:=10) (Or.inl rfl) 5 (Or.inr rfl)
    · exact tree face sz (by omega) west _ 0 0 (t+3) t (by simp;omega) (by omega)
  have result:=opening (n:=n) (t:=t) (by omega) (fun z hz =>
    (h.2 z ((SouthTurn.replies (n:=n) (u:=t+3) (v:=t) (by omega) z).2 hz)).2)
  rwa [show 2*n-3-n/2-4+1=2*n-3-n/2-3 by omega] at result

#print axioms windowHistory
#print axioms fourth
end OMA.S_oeis_a225551.EvenWindow