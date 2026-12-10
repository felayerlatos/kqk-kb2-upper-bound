import SharedWitness
namespace OMA.S_oeis_a225551.TurnSupport
open KnightRun Shared
open EdgeBridge (After)
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1600000

/-- Real replies after Kc3 on a transposed knight offset, in physical coordinates. -/
def Out (u v : ℤ) (z : Sq) : Prop :=
  z=(u-3,v-1) ∨ z=(u-3,v-2) ∨ z=(u-1,v-2)

theorem supportShape {n : ℕ} {u v : ℤ} (space : 3 ≤ u ∧ 6 ≤ v ∧ u<n ∧ v<n) (z : Sq) :
    BMove n (2,2) (u,v) (u-2,v-1) z ↔ Out u v z := by
  rcases z with ⟨f,g⟩
  constructor
  · rintro ⟨on,adj,_,_,safe⟩
    simp [KAdj,Prod.ext_iff,abs_le] at adj
    have ne : (f,g)≠(u,v) := by simp [Prod.ext_iff];omega
    have miss : ¬DefenseLine (u,v) (f,g) := fun h =>
      (safe.resolve_left ne) (centre_attack_leftBelow h ne (Or.inr (by dsimp;omega)))
    simp [DefenseLine] at miss
    simp [Out,Prod.ext_iff];omega
  · rintro (h|h|h) <;> simp [Prod.ext_iff] at h <;>
      exact ⟨by simp [OnBoard];omega,by simp [KAdj,abs_le,Prod.ext_iff];omega,
        by simp [Prod.ext_iff];omega,by simp [KAdj,abs_le,Prod.ext_iff];omega,
        Or.inr (centre_not_attacked (by simp [DefenseLine];omega))⟩

theorem support {n k : ℕ} {u v : ℤ} (space : 3 ≤ u ∧ 6 ≤ v ∧ u<n ∧ v<n)
    (cont : ∀ z, Out u v z → Win n k (2,2) (u,v) z) :
    Win n (k+1) (1,1) (u,v) (u-2,v-1) := by
  have move : WMove n (1,1) (u,v) (u-2,v-1) (2,2) (u,v) := by
    left;exact ⟨rfl,by simp [OnBoard];omega,by norm_num [KAdj,Prod.ext_iff],
      by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,by simp [KAdj,abs_le,Prod.ext_iff];omega⟩
  refine ⟨_,_,move,Or.inr ⟨_,(supportShape space _).2 (Or.inl rfl)⟩,?_⟩
  intro z h
  have o:=(supportShape space _).1 h
  exact ⟨by rcases o with h|h|h <;> simp [h,Prod.ext_iff],cont _ o⟩

/-- All early first turns use the same callback. s,p count the straight steps
of the first and second phase; d,j count their southwest steps. -/
def Residual (n : ℕ) (t δ : ℤ) : Prop := ∀ s d p j : ℕ,
  (s:ℤ)+2*d+2*j<δ → (p:ℤ)+2*d+2*j<δ+2 →
  let u:=t+1-s-d-j
  let v:=t+1-d-p-j
  ∀ z, Out u v z → Win n (3*t-δ-3-s-d-p-j).toNat (2,2) (u,v) z

private theorem phase {n : ℕ} {t δ : ℤ} (big : 16 ≤ t)
    (face : ((n:ℤ)=2*t ∧ δ=4) ∨ ((n:ℤ)+1=2*t ∧ δ=5))
    (finish : Residual n t δ) (s d : ℕ) (early : (s:ℤ)+2*d<δ)
    (k p j : ℕ) (u v : ℤ)
    (walls : u=t+1-s-d-j ∧ v=t+1-d-p-j ∧ 3 ≤ v ∧ (s:ℤ)+2*d+2*j ≤ δ+1)
    (bill : (k:ℤ)=3*t-δ-2-s-d-p-j) :
    After n k (1,1) (u,v) (u-1,v-2) := by
  induction k generalizing p j u v with
  | zero =>
    have nv : (0:ℤ) ≤ j := by positivity
    omega
  | succ k ih =>
    by_cases paid : δ ≤ (s:ℤ)+2*d+2*j
    · exact cornerCopy (by omega) (Or.inr rfl) (k+1) u v (by omega) (by omega) (by omega)
    have spec:= fun f g => @shape n 1 u v f g (Or.inr rfl) (by omega)
    have live:=(spec (u-1) (v-3)).2 ⟨by simp [OnBoard];omega,by omega,by unfold Step;omega⟩
    refine ⟨Or.inr ⟨_,live⟩,?_⟩
    rintro ⟨f,g⟩ bm
    obtain ⟨_,_,opt⟩:=(spec f g).1 bm
    unfold Step at opt
    refine ⟨by simp [Prod.ext_iff];omega,?_⟩
    rcases opt with ⟨rfl,rfl⟩|⟨side,rfl⟩
    · by_cases back : δ+2 ≤ (p:ℤ)+2*d+2*j
      · have wm : WMove n (1,1) (v,u) (v-1,u-2) (0,0) (v,u) := by
          left;exact ⟨rfl,by simp [OnBoard];omega,by norm_num [KAdj,Prod.ext_iff],
            by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,by simp [KAdj,abs_le,Prod.ext_iff];omega⟩
        have h : Win n (k+1) (1,1) (v,u) (v-1,u-2) := by
          refine ⟨_,_,wm,?_⟩
          exact cornerCopy (by omega) (Or.inl rfl) k v u (by omega) (by omega) (by omega)
        exact swapWin h
      · apply support (by omega)
        have h:=finish s d p j (by omega) (by omega)
        dsimp only at h
        rwa [show t+1-s-d-j=u by omega,show t+1-d-p-j=v by omega,
          show (3*t-δ-3-s-d-p-j).toNat=k by omega] at h
    · by_cases floor : v=3
      · subst v
        have h:=edgeTail (n:=n) (a:=1) (u:=u) (h:=3) (b:=f) (by omega) (Or.inr rfl) (by omega) (by omega)
        exact liftBudget h (by simp;omega)
      have wm : WMove n (1,1) (u,v) (f,v-3) (1,1) (f+1,v-1) := by
        right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff],?_⟩
        rcases side with rfl|rfl
        · exact ⟨(0,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro l _ _;omega⟩
        · exact ⟨(-1,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro l _ _;omega⟩
      refine ⟨_,_,wm,?_⟩
      change After n k (1,1) (f+1,v-1) (f,v-3)
      rcases side with hx|hx
      · convert ih (p+1) j (f+1) (v-1) (by omega) (by omega) using 1 <;> simp [Prod.ext_iff] <;> omega
      · convert ih p (j+1) (f+1) (v-1) (by omega) (by omega) using 1 <;> simp [Prod.ext_iff] <;> omega

theorem reduceEarly {n : ℕ} {t δ : ℤ} (big : 16 ≤ t)
    (face : ((n:ℤ)=2*t ∧ δ=4) ∨ ((n:ℤ)+1=2*t ∧ δ=5))
    (finish : Residual n t δ) : Early n t δ := by
  intro s d early
  dsimp only
  let u:=t+1-s-d
  let v:=t+1-d
  let k:=(3*t-δ-2-s-d).toNat
  rw [show (3*t-δ-1-s-d).toNat=k+1 by dsimp [k];omega]
  have wm : WMove n (0,0) (u,v) (u-1,v-2) (1,1) (u,v) := by
    left; refine ⟨rfl,by simp [OnBoard];omega,by norm_num [KAdj,Prod.ext_iff],
      by simp [Prod.ext_iff,u,v];omega,by simp [Prod.ext_iff,u,v];omega,by simp [KAdj,abs_le,Prod.ext_iff,u,v];omega⟩
  refine ⟨_,_,wm,?_⟩
  exact phase big face finish s d early k 0 0 u v (by dsimp [u,v];omega) (by dsimp [k];omega)

/-- Taking the diagonal count to be zero is the exact worst budget at fixed walls.
A=s+d+j and B=p+d+j; increasing d+j refunds one white turn. -/
def Grid (n : ℕ) (t δ : ℤ) : Prop := ∀ A B : ℕ, (A:ℤ)<δ → (B:ℤ)<δ+2 →
  ∀ z, Out (t+1-A) (t+1-B) z →
    Win n (3*t-δ-3-A-B).toNat (2,2) (t+1-A,t+1-B) z

theorem grid_iff {n : ℕ} {t δ : ℤ} : Grid n t δ ↔ Residual n t δ := by
  constructor
  · intro H s d p j h₁ h₂
    dsimp only
    intro z hz
    have h:=H (s+d+j) (p+d+j) (by omega) (by omega) z
    rw [show t+1-((s+d+j:ℕ):ℤ)=t+1-s-d-j by omega,
        show t+1-((p+d+j:ℕ):ℤ)=t+1-d-p-j by omega] at h
    exact liftBudget (h hz) (by omega)
  · intro H A B h₁ h₂
    simpa using H A 0 B 0 (by omega) (by omega)

theorem sharedGrid {n : ℕ} (large : 31 ≤ n)
    (H : Grid n (((n+1)/2 : ℕ):ℤ) (4+(n%2:ℕ))) :
    let t : ℤ:=((n+1)/2 : ℕ)
    Win n (2*n-3-n/2-1) (0,0) (t+2,t+1) (t-1,t) := by
  apply shared (by omega)
  exact reduceEarly (by omega) (by omega) (grid_iff.mp H)

theorem immediateTest {n : ℕ} {t δ : ℤ} (size : 5 ≤ t ∧ t+2<n)
    (face : ((n:ℤ)=2*t ∧ δ=4) ∨ ((n:ℤ)+1=2*t ∧ δ=5))
    (finish : ∀ z, Out t (t+2) z → Win n (3*t-δ-4).toNat (2,2) (t,t+2) z) :
    Win n (2*n-3-n/2-4) (1,1) (t,t+2) (t-2,t+1) := by
  have h:=support (k:=(3*t-δ-4).toNat) (u:=t) (v:=t+2) (by omega) finish
  rw [show 2*n-3-n/2-4=(3*t-δ-4).toNat+1 by omega,show t+1=t+2-1 by omega]
  exact h

#print axioms grid_iff
#print axioms sharedGrid
#print axioms immediateTest
#print axioms support
#print axioms reduceEarly
end OMA.S_oeis_a225551.TurnSupport