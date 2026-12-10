import L82KingProbe
import L81PumpCore

namespace OMA.S_oeis_a225551.SolLower82
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower81

set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

local macro "g82kf" : tactic =>
  `(tactic| (simp [loc72,diagC69,add45,sub45,OnBoard,KAdj,Apart,close57,abs_le,
    Prod.ext_iff,DefenseLine,sideDist42,uf71,floors45] at * <;> omega))

/-- After the one-turn-earlier switch the first genuine Queen
move can destroy the L-2 Keep contract, even if given only one
further White King move. This is not a short-mate certificate. -/
theorem kingEarlyFee82 {l k : ℕ} (size : 9≤l) (one : 1≤k) :
    WMove (2*l+1) (loc72 l (-1,0)) (1,0) (loc72 l (1,2)) (loc72 l (-1,0)) (loc72 l (1,0)) ∧
      ¬Mount68 (2*l+1) k (uf71 ((l:ℤ)-2)) (loc72 l (-1,0)) (loc72 l (1,0)) (loc72 l (1,2)) := by
  refine ⟨?_,?_⟩
  · refine Or.inr ⟨rfl,by g82kf,by g82kf,by g82kf,(1,1),by decide,l,by omega,by g82kf,?_⟩
    intro i _ _ hit
    rcases hit with h|h <;> g82kf
  · rintro ⟨f,rep,allowed⟩
    have menu := classifyLocal69
      (by decide : replies69 (-1,0) (1,0) (1,2) [(0,2),(0,3),(2,2),(2,3)]=true) rep
    let v := sub45 (diagC69 l) f
    have eq : loc72 l v=f := addSub61 _ _
    have mem : v∈([(0,2),(0,3),(2,2),(2,3)]:List P45) := menu
    have no : f≠loc72 l (1,0) := by
      intro e
      have z : v=(1,0) := by dsimp only [v]; rw [e]; exact subAdd61 _ _
      rw [z] at mem
      exact (by decide : ((1,0):P45)∉([(0,2),(0,3),(2,2),(2,3)]:List P45)) mem
    have saved := allowed.resolve_left no
    rw [←eq] at saved
    clear rep allowed menu no eq
    have after {b U : P45} {R : List P45}
        (saved : Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-2)))
          (loc72 l (1,0)) k (loc72 l (-1,0)) (loc72 l b))
        (adj : KAdj (loc72 l (-1,0)) (loc72 l U)) (ne : loc72 l U≠loc72 l (1,0))
        (gap : Apart (loc72 l U) (loc72 l b))
        (cert : replies69 U (1,0) b R=true)
        (leaks : ∀ p∈R, ¬floors45 (2*l+1) (uf71 ((l:ℤ)-2)) (loc72 l p)) : False := by
      cases k with
      | zero => omega
      | succ k =>
        obtain ⟨g,r,answer⟩ := keepKing45 saved adj ne gap
        have mem := classifyLocal69 cert r
        have nc : g≠loc72 l (1,0) := by
          intro h
          apply rayMenuKeepsQueen81 cert mem
          rw [h]
          exact subAdd61 _ _
        have survives := keepAt45 (answer.resolve_left nc)
        apply leaks _ mem
        simpa only [loc72,addSub61] using survives
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h <;> rw [h] at saved
    · refine after saved (U:=(-2,0)) (R:=[(-1,3),(0,3)]) (by g82kf) (by g82kf) (by g82kf)
        (by decide) ?_
      intro v mem ok
      have n := ok .north
      simp at mem
      rcases mem with rfl|rfl <;> g82kf
    · have far := keepAt45 saved .north
      g82kf
    · refine after saved (U:=(-2,-1)) (R:=[(2,3),(3,1),(3,3)]) (by g82kf) (by g82kf) (by g82kf)
        (by decide) ?_
      intro v mem ok
      have n := ok .north
      have e := ok .east
      simp at mem
      rcases mem with rfl|rfl|rfl <;> g82kf
    · have far := keepAt45 saved .north
      g82kf

theorem kingEarlyFeeLoseOne82 {l k : ℕ} (big : 9≤l) :
    Mount68 (2*l+1) k (uf71 ((l:ℤ)-3)) (loc72 l (-1,0)) (loc72 l (1,0)) (loc72 l (1,2)) := by
  let S : List P45 := [(-1,1),(-2,1),(-2,2),(0,2),(-1,3),(0,3)]
  have geom : Static61 (1,0) S := reserveCertified69 (by decide)
  have fits (p : P45) (hp : p∈S) : floors45 (2*l+1) (uf71 ((l:ℤ)-3)) (loc72 l p) := by
    simp [S] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> g82kf
  have r := reply71 (l:=l) (x:=(-1)) (y:=0) (a:=1) (b:=0) (c:=1) (d:=2) (e:=0) (f:=2)
    (by simp [pt71,OnBoard]; omega) (by decide) (by decide) (by decide)
  refine ⟨loc72 l (0,2),r.1,Or.inr ?_⟩
  exact keepTranslated71 (by intro s; g82kf) geom fits (by decide : ((0,2):P45)∈S)

#print axioms kingEarlyFee82
#print axioms kingEarlyFeeLoseOne82
end OMA.S_oeis_a225551.SolLower82
