import JointRail
namespace OMA.S_oeis_a225551.EastSwitch
open KnightRun Shared DeepArrival
open EdgeBridge (After)
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1400000

def Rays (x r : ℤ) (z : Sq) := z=(x+2,r-1) ∨ z=(x+2,r-3) ∨ z=(x+1,r-3)
def Next (x r : ℤ) (z : Sq) := z=(x+1,r-2) ∨ z=(x+3,r-2) ∨ z=(x+3,r-1)

theorem rays {n : ℕ} {a x r : ℤ} (space : 0 ≤ a ∧ a+1 ≤ x ∧ x+2<n ∧ 3 ≤ r ∧ r<n) (z : Sq) :
    BMove n (a,a) (x,r) (x+1,r-2) z ↔ Rays x r z := by
  rcases z with ⟨f,g⟩
  constructor
  · rintro ⟨_,adj,_,_,safe⟩
    simp [KAdj,Prod.ext_iff,abs_le] at adj
    have ne : (f,g)≠(x,r) := by simp [Prod.ext_iff];omega
    have miss : ¬DefenseLine (x,r) (f,g) := fun h =>
      (safe.resolve_left ne) (centre_attack_leftBelow h ne (Or.inl (by dsimp;omega)))
    simp [DefenseLine] at miss
    simp [Rays,Prod.ext_iff];omega
  · rintro (h|h|h) <;> simp [Prod.ext_iff] at h <;>
      exact ⟨by simp [OnBoard];omega,by simp [KAdj,abs_le,Prod.ext_iff];omega,
        by simp [Prod.ext_iff];omega,by simp [KAdj,abs_le,Prod.ext_iff];omega,
        Or.inr (centre_not_attacked (by simp [DefenseLine];omega))⟩

theorem nextShape {n : ℕ} {i x r : ℤ} (room : 0 ≤ i ∧ i+1 ≤ x ∧ x+3<n ∧ 3 ≤ r ∧ r<n) (z : Sq) :
    BMove n (i,i) (x,r) (x+2,r-1) z ↔ Next x r z := by
  rcases z with ⟨f,g⟩
  constructor
  · rintro ⟨_,adj,_,_,safe⟩
    simp [KAdj,Prod.ext_iff,abs_le] at adj
    have ne : (f,g)≠(x,r) := by simp [Prod.ext_iff];omega
    have miss : ¬DefenseLine (x,r) (f,g) := fun h =>
      (safe.resolve_left ne) (centre_attack_leftBelow h ne (Or.inl (by dsimp;omega)))
    simp [DefenseLine] at miss
    simp [Next,Prod.ext_iff];omega
  · rintro (h|h|h) <;> simp [Prod.ext_iff] at h <;>
      exact ⟨by simp [OnBoard];omega,by simp [KAdj,abs_le,Prod.ext_iff];omega,
        by simp [Prod.ext_iff];omega,by simp [KAdj,abs_le,Prod.ext_iff];omega,
        Or.inr (centre_not_attacked (by simp [DefenseLine];omega))⟩

theorem eastLanding {n : ℕ} {a r b : ℤ} (king : 2 ≤ a ∧ 2*a+2 ≤ n)
    (wall : 3 ≤ r ∧ r+1<n) (black : 0 ≤ b ∧ b ≤ r-1) :
    Win n ((n:ℤ)-1-a).toNat (a,a) ((n:ℤ)-3,r) ((n:ℤ)-1,b) := by
  have h:=landing (n:=n) (i:=a) (h:=(n:ℤ)-1-a) wall (by omega) black (by omega)
  have p:=FileMirror.rotateWin (swapWin h)
  change Win n _ ((n:ℤ)-1-((n:ℤ)-1-a),a) ((n:ℤ)-1-2,r) ((n:ℤ)-1-0,b) at p
  rwa [show (n:ℤ)-1-((n:ℤ)-1-a)=a by omega,show (n:ℤ)-1-2=(n:ℤ)-3 by omega,sub_zero] at p

/-- First south-only response for which no unused credit remains. The elapsed
east steps and southeast steps fix both walls exactly. -/
def Stop (n : ℕ) (a X R G : ℤ) : Prop := ∀ e d : ℕ, d ≤ e → X+e+2<n →
  let x:=X+e
  let r:=R+e-2*d-G
  Win n ((n:ℤ)-3-x+((n:ℤ)-1-a)).toNat (a,a) (x,r) (x+1,r-3)

private theorem follow {n : ℕ} {a X R G : ℤ} (geom : 2 ≤ a ∧ 2*a+2 ≤ n ∧ a+1 ≤ X ∧ X+2<n
      ∧ 0 ≤ G ∧ (n:ℤ)-1-X+G+2 ≤ R ∧ R ≤ X+1)
    (stop : Stop n a X R G) (k e d s : ℕ) (x r : ℤ)
    (trace : d ≤ e ∧ (s:ℤ) ≤ G ∧ x=X+e ∧ x+2<n ∧ r=R+e-2*d-s)
    (time : (k:ℤ)=(n:ℤ)-3-x+((n:ℤ)-1-a)+G-s) :
    After n k (a,a) (x,r) (x+1,r-2) := by
  induction k generalizing e d s x r with
  | zero => omega
  | succ k ih =>
    have spec := rays (n:=n) (a:=a) (x:=x) (r:=r) (by omega)
    refine ⟨Or.inr ⟨_,(spec _).2 (Or.inl rfl)⟩,?_⟩
    rintro ⟨f,g⟩ bm
    have z:=(spec _).1 bm
    simp [Rays,Prod.ext_iff] at z
    refine ⟨by simp [Prod.ext_iff];omega,?_⟩
    by_cases unpaid : f=x+1 ∧ (s:ℤ)=G
    · have h:=stop e d trace.1 (by omega)
      dsimp only at h
      rwa [show X+e=x by omega,show R+e-2*d-G=r by omega,
        show ((n:ℤ)-3-x+((n:ℤ)-1-a)).toNat=k+1 by omega,show x+1=f by omega,show r-3=g by omega] at h
    by_cases rim : f=(n:ℤ)-1
    · have ex : x=(n:ℤ)-3 := by omega
      rw [rim,ex]
      exact liftBudget (eastLanding (by omega) (by omega) (by omega)) (by omega)
    have wm : WMove n (a,a) (x,r) (f,g) (a,a) (f-1,g+2) := by
      right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff],?_⟩
      rcases z with ⟨hf,hg⟩|⟨hf,hg⟩|⟨hf,hg⟩
      · exact ⟨(1,1),by decide,1,by decide,by simp_all [Prod.ext_iff] <;> omega,by intro j _ _;omega⟩
      · exact ⟨(1,-1),by decide,1,by decide,by simp_all [Prod.ext_iff] <;> omega,by intro j _ _;omega⟩
      · exact ⟨(0,-1),by decide,1,by decide,by simp_all [Prod.ext_iff] <;> omega,by intro j _ _;omega⟩
    refine ⟨_,_,wm,?_⟩
    change After n k (a,a) (f-1,g+2) (f,g)
    rcases z with ⟨hf,hg⟩|⟨hf,hg⟩|⟨hf,hg⟩
    · convert ih (e+1) d s (f-1) (g+2) (by omega) (by omega) using 1 <;> simp
    · convert ih (e+1) (d+1) s (f-1) (g+2) (by omega) (by omega) using 1 <;> simp
    · convert ih e d (s+1) (f-1) (g+2) (by omega) (by omega) using 1 <;> simp

theorem eastRun {n : ℕ} {a x r g : ℤ} (geom : 2 ≤ a ∧ 2*a+2 ≤ n ∧ a+1 ≤ x ∧ x+2<n
      ∧ 0 ≤ g ∧ (n:ℤ)-1-x+g+2 ≤ r ∧ r ≤ x+1) (stop : Stop n a x r g) :
    After n ((n:ℤ)-3-x+((n:ℤ)-1-a)+g).toNat (a,a) (x,r) (x+1,r-2) := by
  exact follow geom stop _ 0 0 0 x r (by simp;omega) (by omega)

#print axioms eastLanding
#print axioms eastRun
end OMA.S_oeis_a225551.EastSwitch