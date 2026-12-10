import SharedCopy
namespace OMA.S_oeis_a225551.Shared
open KnightRun
open EdgeBridge (After)
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1800000

/-- White-to-move callbacks in physical (not swapped) coordinates. -/
def Early (n : ℕ) (t δ : ℤ) : Prop := ∀ s d : ℕ, (s:ℤ)+2*d<δ →
  let c:=t+1-d
  let r:=t+1-s-d
  Win n (3*t-δ-1-s-d).toNat (0,0) (r,c) (r-1,c-2)

private theorem firstRun {n : ℕ} {t δ : ℤ} (size : 9<n ∧ 5 ≤ t)
    (face : ((n:ℤ)=2*t ∧ δ=4) ∨ ((n:ℤ)+1=2*t ∧ δ=5))
    (finish : Early n t δ) (k s d : ℕ) (c r : ℤ)
    (geom : c=t+1-d ∧ r=t+1-s-d ∧ 3 ≤ r)
    (bill : (k:ℤ)=3*t-δ-1-s-d) :
    After n k (0,0) (c,r) (c-1,r-2) := by
  induction k generalizing s d c r with
  | zero => omega
  | succ k ih =>
    by_cases credit : δ ≤ 2*(d:ℤ)
    · exact cornerCopy size.1 (Or.inl rfl) (k+1) c r (by omega) (by omega) (by omega)
    have spec := fun x y => @shape n 0 c r x y (Or.inl rfl) (by omega)
    have live := (spec (c-1) (r-3)).2 ⟨by simp [OnBoard];omega,by omega,by unfold Step;omega⟩
    refine ⟨Or.inr ⟨_,live⟩,?_⟩
    rintro ⟨x,y⟩ mv
    obtain ⟨_,far,step⟩ := (spec x y).1 mv
    unfold Step at step
    refine ⟨by simp [Prod.ext_iff];omega,?_⟩
    rcases step with ⟨rfl,rfl⟩|⟨side,rfl⟩
    · by_cases paid : δ ≤ (s:ℤ)+2*d
      · have go : WMove n (0,0) (r,c) (r-1,c-2) (1,1) (r,c) := by
          left;refine ⟨rfl,by simp [OnBoard];omega,by norm_num [KAdj,Prod.ext_iff],
            by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,by simp [KAdj,Prod.ext_iff,abs_le];omega⟩
        have h : Win n (k+1) (0,0) (r,c) (r-1,c-2) := by
          refine ⟨_,_,go,?_⟩
          exact cornerCopy size.1 (Or.inr rfl) k r c (by omega) (by omega) (by omega)
        exact swapWin h
      · have h:=finish s d (by omega)
        dsimp only at h
        rw [show t+1-d=c by omega,show t+1-s-d=r by omega,show (3*t-δ-1-s-d).toNat=k+1 by omega] at h
        exact swapWin h
    · by_cases floor : r=3
      · subst r
        have p:=edgeTail (n:=n) (a:=0) (u:=c) (h:=3) (b:=x) size.1 (Or.inl rfl) (by omega) (by omega)
        simp only [sub_zero] at p
        convert liftBudget p (show (c+1).toNat ≤ k+1 by omega) using 1 <;> simp
      have wm : WMove n (0,0) (c,r) (x,r-3) (0,0) (x+1,r-1) := by
        right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff],?_⟩
        rcases side with rfl|rfl
        · exact ⟨(0,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro l _ _;omega⟩
        · exact ⟨(-1,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro l _ _;omega⟩
      refine ⟨_,_,wm,?_⟩
      change After n k (0,0) (x+1,r-1) (x,r-3)
      rcases side with hx|hx
      · have p:=ih (s+1) d (x+1) (r-1) (by omega) (by omega)
        convert p using 1 <;> simp [Prod.ext_iff] <;> omega
      · have p:=ih s (d+1) (x+1) (r-1) (by omega) (by omega)
        convert p using 1 <;> simp [Prod.ext_iff] <;> omega

/-- The named shared black reply. The original opening queen move is already spent. -/
theorem shared {n : ℕ} (size : 10 ≤ n)
    (finish : Early n (((n+1)/2 : ℕ):ℤ) (4+(n%2:ℕ))) :
    let t : ℤ:=((n+1)/2 : ℕ)
    Win n (2*n-3-n/2-1) (0,0) (t+2,t+1) (t-1,t) := by
  dsimp only
  let t : ℤ:=((n+1)/2 : ℕ)
  let δ : ℤ:=4+((n%2:ℕ):ℤ)
  have face : ((n:ℤ)=2*t ∧ δ=4) ∨ ((n:ℤ)+1=2*t ∧ δ=5) := by dsimp [t,δ];omega
  have ht : 5 ≤ t := by dsimp [t];omega
  let k:=2*n-3-n/2-2
  have wm : WMove n (0,0) (t+1,t+2) (t,t-1) (0,0) (t+1,t+1) := by
    right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff],
      (0,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro l _ _;omega⟩
  have h : Win n (k+1) (0,0) (t+1,t+2) (t,t-1) := by
    refine ⟨_,_,wm,?_⟩
    change After n k (0,0) (t+1,t+1) (t,t-1)
    convert firstRun (t:=t) (δ:=δ) (by omega) face finish k 0 0 (t+1) (t+1) (by omega) (by dsimp [k];omega) using 1 <;> simp [Prod.ext_iff] <;> omega
  rw [show 2*n-3-n/2-1=k+1 by dsimp [k];omega]
  exact swapWin h

#print axioms shared
end OMA.S_oeis_a225551.Shared