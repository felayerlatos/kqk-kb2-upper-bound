import U96Top

namespace OMA.S_oeis_a225551.SolUpper102
open KnightRun SolLower45 SolUpper94 SolUpper96
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

/-- Reserves relative to height on the real board, not on a translated
artificial board. Positive and negative reserves are charged separately. -/
def bridgeFit102 (n k : ℕ) (z : P45) (h l r p : ℤ) : Prop :=
  14≤(n:ℤ) ∧ h≤z.2 ∧ l≤z.1-z.2 ∧ r≤(n:ℤ)-1-z.1-z.2 ∧
    2*z.2+p≤(k:ℤ) ∧ (k:ℤ)+16≤2*(n:ℤ)

def bridgeOffset102 (h l r : ℤ) (u : P45) : Prop :=
  -(h+l)≤u.1 ∧ u.1≤h+r ∧ -h≤u.2 ∧ u.2≤h+l+r

instance (h l r : ℤ) (u : P45) : Decidable (bridgeOffset102 h l r u) := by
  unfold bridgeOffset102
  infer_instance

theorem boardBridge102 {n k : ℕ} {z u : P45} {h l r p : ℤ}
    (fit : bridgeFit102 n k z h l r p) (b : bridgeOffset102 h l r u) : OnBoard n (add45 z u) := by
  simp [bridgeFit102,bridgeOffset102,OnBoard,add45] at *
  omega

theorem nextBridgeFit102 {n k : ℕ} {z f : P45} {h l r p : ℤ}
    (proof : bridgeFit102 n (k+1) z h l r p) :
    bridgeFit102 n k (add45 z f) (h+f.2) (l+f.1-f.2) (r-f.1-f.2) (p-1-2*f.2) := by
  simp [bridgeFit102,add45] at *
  omega

theorem laneBridge102 {n k : ℕ} {z : P45} {h l r p : ℤ} {a : Route96}
    (fit : bridgeFit102 n k z h l r p) (path : a∈topBook96.toList)
    (high : 5≤h) (left : a.west≤l) (right : a.east≤r) (clock : a.g.p≤p) :
    Win n k (add45 z a.g.w) (add45 z a.g.q) z := by
  rcases fit with ⟨size,hh,lo,hi,pay,ceiling⟩
  exact topWin96 size path (by omega) ⟨by omega,by omega⟩ (by omega) ceiling

/-- A bridge step never clips the Black menu to an abstract local window. -/
theorem stepBridge102 {n k : ℕ} {z w q u v f₀ : P45}
    (move : move94 ⟨w,q,0,u,v⟩=true)
    (U : OnBoard n (add45 z u)) (V : OnBoard n (add45 z v))
    (alive : f₀∈replies94 u v) (on : OnBoard n (add45 z f₀))
    (tail : ∀ f∈replies94 u v, f≠v ∧ Win n k (add45 z u) (add45 z v) (add45 z f)) :
    Win n (k+1) (add45 z w) (add45 z q) z := by
  have white : WMove n (add45 z w) (add45 z q) z (add45 z u) (add45 z v) := by
    simp only [move94,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
      nearShift94 (z:=z),nearFalseShift94 (z:=z),travelShift94 (z:=z),shiftZero94] at move
    rcases move with ⟨⟨⟨eq,adj⟩,neq,no⟩,safe⟩|⟨⟨eq,nt,nb⟩,reach⟩
    · exact Or.inl ⟨by rw [eq],U,adj,fun e=>neq (shiftEq94.mp e),
        fun e=>no (shiftEq94.mp (e.trans (shiftZero94 z).symm)),safe⟩
    · exact Or.inr ⟨by rw [eq],V,fun e=>nt (shiftEq94.mp e),
        fun e=>nb (shiftEq94.mp (e.trans (shiftZero94 z).symm)),reach⟩
  refine ⟨_,_,white,Or.inr ⟨_,replyShift94.mpr ⟨on,alive⟩⟩,?_⟩
  intro dest move
  let f : P45 := (dest.1-z.1,dest.2-z.2)
  have same : add45 z f=dest := by simp [f,add45,Prod.ext_iff]
  rw [←same] at move ⊢
  obtain ⟨safe,after⟩ := tail f (replyShift94.mp move).2
  exact ⟨fun e=>safe (shiftEq94.mp e),after⟩

#print axioms nextBridgeFit102
#print axioms laneBridge102
#print axioms stepBridge102
end OMA.S_oeis_a225551.SolUpper102

