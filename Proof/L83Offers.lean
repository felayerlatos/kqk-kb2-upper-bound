import L83Seats

namespace OMA.S_oeis_a225551.SolLower83
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower74 SolLower75 SolLower76 SolLower82
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1000000

local macro "g83o" : tactic =>
  `(tactic| (simp [loc72,pt71,diagC69,add45,sub45,OnBoard,KAdj,Apart,close57,abs_le,
     Prod.ext_iff,DefenseLine,sideDist42,uf71,floors45,below74,Cap38,orig38,width45] at * <;> omega))


theorem rayA83 {q : P45} (ray : DefenseLine (3,2) q) (gap : ¬close57 q (2,0)) :
    safePair82 q (1,1) (2,0) ∨
    safePair82 q (3,0) (4,-1) ∨
    safePair82 q (1,1) (2,1) ∨
    safePair82 q (2,1) (1,2) ∨
    safePair82 q (3,1) (4,0) ∨ q=(4,1) := by
  rcases q with ⟨x,y⟩
  simp [DefenseLine,close57,abs_le,safePair82,Prod.ext_iff] at ray gap ⊢
  rcases ray with r|r|r|r <;> omega


theorem rayB83 {q : P45} (ray : DefenseLine (3,2) q) (gap : ¬close57 q (1,1)) :
    safePair82 q (2,0) (1,1) ∨
    safePair82 q (0,2) (1,2) ∨
    safePair82 q (0,2) (1,1) ∨
    safePair82 q (2,1) (2,2) ∨
    safePair82 q (2,1) (1,1) := by
  rcases q with ⟨x,y⟩
  simp [DefenseLine,close57,abs_le,safePair82,Prod.ext_iff] at ray gap ⊢
  rcases ray with r|r|r|r <;> omega


theorem paidPairRel83 {l : ℕ} {w Q B f g : P45} {d c : ℤ}
    (big : 9≤l) (low : w.1+w.2+3≤2*(l:ℤ)+d)
    (hop : KAdj B f) (together : KAdj f g) (cc : c≤4)
    (_dd : 2≤d) (score : d≤f.1+f.2 ∧ d≤g.1+g.2)
    (top : Cap38 c f ∧ Cap38 c g)
    (bottom : -1≤f.1 ∧ -1≤f.2 ∧ -1≤g.1 ∧ -1≤g.2)
    (pair : safePair82 (sub45 (diagC69 l) Q) f g) :
    BMove (2*l+1) w Q (loc72 l B) (loc72 l f) ∧
      Pair38 (2*l+1) (2*(l:ℤ)+d) ((l:ℤ)+c) Q (loc72 l f) := by
  have ff := top.1
  have gg := top.2
  have bon : OnBoard (2*l+1) (loc72 l f) := by
    simp [loc72,diagC69,add45,OnBoard,Cap38] at ff ⊢
    omega
  have gon : OnBoard (2*l+1) (loc72 l g) := by
    simp [loc72,diagC69,add45,OnBoard,Cap38] at gg ⊢
    omega
  have af : ¬DefenseLine Q (loc72 l f) := by
    have h := pair.1
    simp [loc72,diagC69,add45,sub45,DefenseLine] at h ⊢
    omega
  have ag : ¬DefenseLine Q (loc72 l g) := by
    have h := pair.2
    simp [loc72,diagC69,add45,sub45,DefenseLine] at h ⊢
    omega
  have nf : KAdj (loc72 l B) (loc72 l f) := by
    simp [loc72,diagC69,add45,KAdj,abs_le,Prod.ext_iff] at hop ⊢
    omega
  have ng : KAdj (loc72 l f) (loc72 l g) := by
    simp [loc72,diagC69,add45,KAdj,abs_le,Prod.ext_iff] at together ⊢
    omega
  have fs : 2*(l:ℤ)+d≤(loc72 l f).1+(loc72 l f).2 := by simp [loc72,diagC69,add45];omega
  have gs : 2*(l:ℤ)+d≤(loc72 l g).1+(loc72 l g).2 := by simp [loc72,diagC69,add45];omega
  have fc : Cap38 ((l:ℤ)+c) (loc72 l f) := by simp [Cap38,loc72,diagC69,add45] at ff ⊢;omega
  have gc : Cap38 ((l:ℤ)+c) (loc72 l g) := by simp [Cap38,loc72,diagC69,add45] at gg ⊢;omega
  have away : ¬close57 (loc72 l f) w := apartSum83 (by omega)
  have ne : (loc72 l f)≠w := by
    intro eq
    apply away
    simp [eq,close57]
  have adj : ¬KAdj (loc72 l f) w := by
    intro e
    apply away
    exact ⟨e.2.1,e.2.2⟩
  exact ⟨⟨bon,nf,ne,adj,Or.inr (centre_not_attacked af)⟩,⟨_,gon,ng,af,ag,fs,gs,fc,gc⟩⟩

def earlyAnswer83 (l : ℕ) (w Q b : P45) : Prop :=
  BMove (2*l+1) w Q b Q ∨
  ∃ (d c : ℤ) (f : P45), (2≤d ∧ d≤4) ∧ (1≤c ∧ c≤4) ∧ 2≤2*d-c ∧
    BMove (2*l+1) w Q b f ∧ Pair38 (2*l+1) (2*(l:ℤ)+d) ((l:ℤ)+c) Q f

/-- Every actual early Queen relocation lies on one of the eight
rays, with one exceptional square from A. No board-length table. -/
theorem earlyOffer83 {l : ℕ} {w Q B : P45} (big : 9≤l) (low : w.1+w.2≤2*(l:ℤ)-3)
    (mode : B=(2,0) ∨ B=(1,1))
    (m : WMove (2*l+1) w (q83 l) (loc72 l B) w Q) :
    (B=(2,0) ∧ Q=xq83 l) ∨ earlyAnswer83 l w Q (loc72 l B) := by
  have queen := m.resolve_left (fun mv => mv.2.2.1.1 rfl)
  have ray := queenDirection82 m
  let q := sub45 (diagC69 l) Q
  have translate : loc72 l q=Q := addSub61 _ _
  have qray : DefenseLine (3,2) q := by dsimp [q]; g83o
  have qm := queen.2.2.2.1
  have diff : q≠B := fun e => qm (translate.symm.trans (congrArg (loc72 l) e))
  by_cases adjacent : KAdj B q
  · right
    left
    have h : KAdj (loc72 l B) Q := by rw [←translate]; g83o
    have sum : 2*(l:ℤ)+2=(loc72 l B).1+(loc72 l B).2 := by rcases mode with rfl|rfl <;> g83o
    have dx := h.2.1
    have dy := h.2.2
    have afar : ¬close57 Q w := apartSum83 (by simp only [abs_le] at dx dy; omega)
    exact ⟨queen.2.1,h,by g83o,by g83o,Or.inl rfl⟩
  · have gap : ¬close57 q B := by
      intro r
      apply adjacent
      exact ⟨Ne.symm diff,by simpa only [abs_sub_comm] using r.1,by simpa only [abs_sub_comm] using r.2⟩
    have send {d c : ℤ} {f g : P45} (dd : 2≤d ∧ d≤4) (cc : 1≤c ∧ c≤4) (weight : 2≤2*d-c)
        (hop : KAdj B f) (pg : KAdj f g) (sc : d≤f.1+f.2 ∧ d≤g.1+g.2)
        (cap : Cap38 c f ∧ Cap38 c g) (lo : -1≤f.1 ∧ -1≤f.2 ∧ -1≤g.1 ∧ -1≤g.2)
        (safe : safePair82 q f g) :
        (B=(2,0) ∧ Q=xq83 l) ∨ earlyAnswer83 l w Q (loc72 l B) := by
      have r := paidPairRel83 (w:=w) (Q:=Q) (d:=d) big (by have x := dd.1; omega) hop pg cc.2 dd.1 sc cap lo safe
      exact Or.inr (Or.inr ⟨_,_,_,dd,cc,weight,r.1,r.2⟩)
    rcases mode with rfl|rfl
    · rcases rayA83 qray gap with h|h|h|h|h|h
      · exact send (d:=2) (c:=2) (f:=(1,1)) (g:=(2,0))
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
      · exact send (d:=3) (c:=4) (f:=(3,0)) (g:=(4,-1))
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
      · exact send (d:=2) (c:=2) (f:=(1,1)) (g:=(2,1))
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
      · exact send (d:=2) (c:=2) (f:=(2,1)) (g:=(1,2))
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
      · exact send (d:=3) (c:=4) (f:=(3,1)) (g:=(4,0))
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
      · exact Or.inl ⟨rfl,translate.symm.trans (congrArg (loc72 l) h)⟩
    · rcases rayB83 qray gap with h|h|h|h|h
      · exact send (d:=2) (c:=2) (f:=(2,0)) (g:=(1,1))
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
      · exact send (d:=2) (c:=2) (f:=(0,2)) (g:=(1,2))
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
      · exact send (d:=2) (c:=2) (f:=(0,2)) (g:=(1,1))
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
      · exact send (d:=2) (c:=2) (f:=(2,1)) (g:=(2,2))
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
      · exact send (d:=2) (c:=2) (f:=(2,1)) (g:=(1,1))
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h

#print axioms rayA83
#print axioms rayB83
#print axioms earlyOffer83
end OMA.S_oeis_a225551.SolLower83
