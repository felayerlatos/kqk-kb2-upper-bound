import SharedWitness
open OMA.S_oeis_a225551.Shared
namespace OMA.S_oeis_a225551.CenterEntry

/-- On the far side of BK as seen from a1. One mutual exit and five others
across the two original placements. Coordinates are not quotient positions. -/
def FarReply (t e : ℤ) (b : ℤ × ℤ) : Prop :=
  b=(t-1,t) ∨
  (e=0 ∧ (b=(t-1,t-1) ∨ b=(t+1,t-1))) ∨
  (e=1 ∧ (b=(t-1,t+2) ∨ b=(t,t) ∨ b=(t,t+2)))

theorem farReplies {n : ℕ} {t e : ℤ} (low : 4 ≤ t) (high : t+2 < n)
    (off : e=0 ∨ e=1) (b : ℤ × ℤ) :
    BMove n (0,0) (t+2,t+1) (t,t+e) b ↔ FarReply t e b := by
  rcases b with ⟨x,y⟩
  constructor
  · rintro ⟨_,st,_,_,safe⟩
    simp [KAdj,Prod.ext_iff,abs_le] at st
    have ne : (x,y) ≠ (t+2,t+1) := by simp [Prod.ext_iff];omega
    have un : ¬ DefenseLine (t+2,t+1) (x,y) := fun h =>
      (safe.resolve_left ne) (centre_attack_leftBelow h ne (Or.inl (by dsimp;omega)))
    simp [DefenseLine] at un
    simp [FarReply,Prod.ext_iff]
    omega
  · intro z
    have chk : OnBoard n (x,y) ∧ KAdj (t,t+e) (x,y) ∧ (x,y)≠((0:ℤ),0) ∧
        ¬KAdj (x,y) (0,0) ∧ ¬DefenseLine (t+2,t+1) (x,y) := by
      simp [FarReply,Prod.ext_iff] at z
      simp [OnBoard,KAdj,Prod.ext_iff,abs_le,DefenseLine];omega
    exact ⟨chk.1,chk.2.1,chk.2.2.1,chk.2.2.2.1,Or.inr (centre_not_attacked chk.2.2.2.2)⟩

/-- All six residuals have the original target minus the first queen move.
This is a conditional reduction for the exact archived extremal families. -/
theorem farCut {n : ℕ} (hn : 9 ≤ n) (e : ℤ) (off : e=0 ∨ e=1) :
    let t : ℤ := ((n+1)/2 : ℕ)
    let T := 2*n-3-n/2
    Start n (0,0) (1,0) (t,t+e) ∧
    ((∀ b, FarReply t e b → Win n (T-1) (0,0) (t+2,t+1) b) →
      Win n T (0,0) (1,0) (t,t+e)) := by
  dsimp only
  generalize ht : ((n+1)/2 : ℕ)=c
  let t : ℤ := (c:ℤ)
  change Start n (0,0) (1,0) (t,t+e) ∧ _
  have low : 4 ≤ t := by dsimp [t];omega
  have high : t+2 < (n:ℤ) := by dsimp [t];omega
  constructor
  · exact ⟨by simp [OnBoard];omega,by simp [OnBoard];omega,by simp [OnBoard];omega,
      by decide,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,
      by simp [KAdj,Prod.ext_iff,abs_le];omega,centre_not_attacked (by simp [DefenseLine];omega)⟩
  intro tail
  let k:=2*n-3-n/2-1
  have eqT : 2*n-3-n/2=k+1 := by dsimp [k];omega
  rw [eqT]
  have mv : WMove n (0,0) (1,0) (t,t+e) (0,0) (t+2,t+1) := by
    right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp,
      (1,1),by decide,c+1,by omega,by simp [t,Prod.ext_iff];omega,?_⟩
    intro j _ _;simp [Prod.ext_iff];omega
  have spec := farReplies low high off
  refine ⟨_,_,mv,Or.inr ⟨(t-1,t),(spec _).2 (Or.inl rfl)⟩,?_⟩
  intro z legal
  have h := (spec z).1 legal
  exact ⟨by rcases z with ⟨x,y⟩;simp [FarReply,Prod.ext_iff] at h;simp [Prod.ext_iff];omega,tail z h⟩

#print axioms farReplies
#print axioms farCut
end OMA.S_oeis_a225551.CenterEntry