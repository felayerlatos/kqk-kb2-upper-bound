import L58Fuse

namespace OMA.S_oeis_a225551.SolLower58
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52 SolLower53 SolLower54 SolLower55 SolLower56 SolLower57
open private keepPair57 from L57Vane
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

def box58 (lo p : P45) : Prop := lo.1≤p.1 ∧ p.1≤lo.1+1 ∧ lo.2≤p.2 ∧ p.2≤lo.2+1

local macro "geo58" : tactic =>
  `(tactic| (simp [box58,close57,spans57,cell57,Vane57,sb52,loc45,work58,sideDist42,Face52,
    Eligible42,DefenseLine,KAdj,Edge,OnBoard,Prod.ext_iff,abs_le] at * <;> omega))

/-- The geometric part of a reusable 2×2 seat. This applies
to any new Queen placement leaving the square off her rays,
not just to waiting King moves or particular Queen squares. -/
theorem squareReply58 {n : ℕ} {w q b lo : P45}
    (loOn : OnBoard n lo) (hiOn : OnBoard n (lo.1+1,lo.2+1))
    (off : ∀ p, box58 lo p → ¬DefenseLine q p) (here : box58 lo b)
    (sep : ¬close57 b w) :
    ∃ f, BMove n w q b f ∧ f≠q ∧ box58 lo f := by
  let a : P45 := (2*lo.1+1-b.1,b.2)
  let c : P45 := (b.1,2*lo.2+1-b.2)
  have ma : box58 lo a := by dsimp [a];geo58
  have mc : box58 lo c := by dsimp [c];geo58
  refine keepPair57 (a:=a) (c:=c) ?_ sep
    ⟨?_,?_,off _ ma,ma⟩ ⟨?_,?_,off _ mc,mc⟩
  · dsimp [a,c];geo58
  · dsimp [a];geo58
  · dsimp [a];geo58
  · dsimp [c];geo58
  · dsimp [c];geo58

/-- A whole allowed set has a lower work margin. With the
same set and a legal reply into it, arbitrary White moves
cannot decrease that margin on any edge the play can still use. -/
theorem sameReserve58 {n k : ℕ} {w q b U Q f : P45} {C : P45 → Prop} {K : ℤ}
    (m : WMove n w q b U Q) (r : BMove n U Q b f)
    (bank : ∀ a, Face52 n (k+1) w q b a → ∀ z, C z → K≤work58 n ((k:ℤ)+1) a w z) :
    ∀ a, Face52 n k U Q f a → ∀ z, C z → K≤work58 n k a U z := by
  intro a act z hz
  have old := bank a (faceBack52 m r act) z hz
  have t := whiteSide42 a m
  unfold work58 at *
  omega

/-- One Queen turn buys a downward shift of one rank of a
whole reserve region, independently on each surviving face.
Finding one actual reachable new region for the same reply
is essential; an upper bound on a single reply does not give it. -/
theorem reframeReserve58 {n k : ℕ} {w q b Q f : P45} {C D : P45 → Prop} {K : ℤ}
    (m : WMove n w q b w Q) (r : BMove n w Q b f)
    (bank : ∀ a, Face52 n (k+1) w q b a → ∀ z, C z → K≤work58 n ((k:ℤ)+1) a w z)
    (shift : ∀ a, Face52 n k w Q f a → ∀ z, D z →
      ∃ p, C p ∧ sideDist42 n a p-1≤sideDist42 n a z) :
    ∀ a, Face52 n k w Q f a → ∀ z, D z → K≤work58 n k a w z := by
  intro a live z hz
  obtain ⟨p,hc,pt⟩ := shift a live z hz
  have h := bank a (faceBack52 m r live) p hc
  unfold work58 at *
  omega

/-- If the only paid rank leaves a Black seat one file and
two ranks below the Queen at tight work 1, no 2×2 reserve of
the same quality contains it. The alternative higher row is
on a Queen ray, while the lower row spends one too many. -/
theorem thinBox58 {n : ℕ} {k s : ℤ} {w q f lo : P45}
    (sgn : s= -1 ∨ s=1) (rel : f=(q.1+s,q.2-2))
    (tight : work58 n k .south w f=1) (here : box58 lo f)
    (free : ∀ z, box58 lo z → ¬DefenseLine q z)
    (reserve : ∀ z, box58 lo z → 1≤work58 n k .south w z) :
    False := by
  have p := reserve (f.1,lo.2) (by geo58)
  have floor : lo.2=f.2 := by geo58
  have off := free (f.1,f.2+1) (by geo58)
  apply off
  rcases sgn with rfl|rfl <;> geo58

theorem thinVane58 {n : ℕ} {k s : ℤ} {w q : P45}
    (tight : work58 n k .south w (cell57 q s 1 (-2))=1) :
    ¬(∀ z, Vane57 q s z → 1≤work58 n k .south w z) := by
  intro h
  have val := h (cell57 q s 1 (-3)) (Or.inl rfl)
  simp [work58,sideDist42,cell57] at val tight
  omega

#print axioms squareReply58
#print axioms sameReserve58
#print axioms reframeReserve58
#print axioms thinBox58
#print axioms thinVane58
end OMA.S_oeis_a225551.SolLower58
