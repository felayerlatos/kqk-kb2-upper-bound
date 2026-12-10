import L82B2

namespace OMA.S_oeis_a225551.SolLower82
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower74 SolLower75 SolLower76
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1500000

def axis82 (flip : Bool) (p : P45) : P45 := if flip then p.swap else p

def capQueen82 (l : ℕ) (flip : Bool) : P45 := if flip then (1,(l:ℤ)+2) else ((l:ℤ)+2,0)

def capSeat82 (l : ℕ) (flip hi : Bool) : P45 :=
  loc72 l (axis82 flip (1,if hi then 3 else 2))

local macro "g82rk" : tactic =>
  `(tactic| (simp [axis82,capSeat82,capQueen82,below74,Cap38,Edge,OnBoard,DefenseLine,
    Prod.swap,Prod.ext_iff,orig38,shift38,Apart,KAdj,abs_le,close57,sideDist42,uf71,
    hot74,frame74,width45,loc72,diagC69,add45,sub45] at * <;> omega))

def safePair82 (q f g : P45) : Prop := ¬DefenseLine q f ∧ ¬DefenseLine q g

theorem lowOffers82 {H : ℤ} {q : P45} (far : H≤ -8)
    (ray : DefenseLine (2,H) q) (gap : ¬close57 q (1,2)) :
    safePair82 q (0,3) (1,2) ∨ safePair82 q (2,1) (3,0) ∨
    safePair82 q (1,3) (1,2) ∨ safePair82 q (2,2) (1,3) := by
  rcases q with ⟨x,y⟩
  simp [DefenseLine,close57,abs_le,safePair82,Prod.ext_iff] at ray gap ⊢
  rcases ray with a|a|a|a <;> omega

theorem highOffers82 {H : ℤ} {q : P45} (far : H≤ -8)
    (ray : DefenseLine (2,H) q) (gap : ¬close57 q (1,3)) :
    safePair82 q (1,2) (1,3) ∨ safePair82 q (2,3) (3,3) ∨ safePair82 q (2,2) (3,1) ∨
    safePair82 q (0,3) (1,3) ∨ q=(2,1) := by
  rcases q with ⟨x,y⟩
  simp [DefenseLine,close57,abs_le,safePair82,Prod.ext_iff] at ray gap ⊢
  rcases ray with a|a|a <;> omega

theorem queenDirection82 {n : ℕ} {w q b Q : P45} (m : WMove n w q b w Q) :
    DefenseLine q Q := by
  rcases m with K|r
  · exact (K.2.2.1.1 rfl).elim
  · obtain ⟨_,_,_,_,d,inD,k,_,eq,_⟩ := r
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at inD
    rcases inD with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> g82rk

theorem lineShiftCap82 {l : ℕ} {flip : Bool} {Q p : P45} :
    ¬DefenseLine (axis82 flip (sub45 (diagC69 l) Q)) p →
    ¬DefenseLine Q (loc72 l (axis82 flip p)) := by
  intro h
  cases flip <;> g82rk

theorem transportCapPair82 {l : ℕ} {flip hi : Bool} {w Q a v : P45} {d c : ℤ}
    (big : 9≤l) (low : below74 (l:ℤ) 3 w)
    (score : d=3 ∧ c=3 ∨ d=4 ∧ c=4)
    (near : KAdj (1,if hi then 3 else 2) a) (hop : KAdj a v)
    (sum : d≤a.1+a.2 ∧ d≤v.1+v.2) (top : Cap38 c a ∧ Cap38 c v)
    (lo : 0≤a.1 ∧ 0≤a.2 ∧ 0≤v.1 ∧ 0≤v.2)
    (safe : safePair82 (axis82 flip (sub45 (diagC69 l) Q)) a v) :
    ∃ (d c : ℤ) (f : P45), (d=3 ∧ c=3 ∨ d=4 ∧ c=4) ∧
      BMove (2*l+1) w Q (capSeat82 l flip hi) f ∧ f≠Q ∧
      Pair38 (2*l+1) (2*(l:ℤ)+d) ((l:ℤ)+c) Q f := by
  let f := loc72 l (axis82 flip a)
  let g := loc72 l (axis82 flip v)
  have fc : ¬DefenseLine Q f := lineShiftCap82 safe.1
  have gc : ¬DefenseLine Q g := lineShiftCap82 safe.2
  have bounded : c≤4 := by omega
  have deep : 3≤d := by omega
  have aa := top.1
  have vv := top.2
  have fOn : OnBoard (2*l+1) f := by
    cases flip <;> simp [f,axis82,loc72,diagC69,add45,OnBoard,Prod.swap,Cap38] at aa ⊢ <;> omega
  have gOn : OnBoard (2*l+1) g := by
    cases flip <;> simp [g,axis82,loc72,diagC69,add45,OnBoard,Prod.swap,Cap38] at vv ⊢ <;> omega
  have adj : KAdj (capSeat82 l flip hi) f := by
    cases flip <;> cases hi <;> simp [capSeat82,f,loc72,axis82,diagC69,add45,Prod.swap,KAdj,Prod.ext_iff,abs_le] at near ⊢ <;> omega
  have adj' : KAdj f g := by
    cases flip <;> simp [f,g,loc72,axis82,diagC69,add45,Prod.swap,KAdj,Prod.ext_iff,abs_le] at hop ⊢ <;> omega
  have fs : 2*(l:ℤ)+d≤f.1+f.2 := by
    cases flip <;> simp [f,loc72,axis82,diagC69,add45,Prod.swap] <;> omega
  have gs : 2*(l:ℤ)+d≤g.1+g.2 := by
    cases flip <;> simp [g,loc72,axis82,diagC69,add45,Prod.swap] <;> omega
  have fa : Cap38 ((l:ℤ)+c) f := by
    cases flip <;> simp [f,loc72,axis82,diagC69,add45,Prod.swap,Cap38] at aa ⊢ <;> omega
  have ga : Cap38 ((l:ℤ)+c) g := by
    cases flip <;> simp [g,loc72,axis82,diagC69,add45,Prod.swap,Cap38] at vv ⊢ <;> omega
  have bb : w.1+w.2+3≤f.1+f.2 := by simp [below74] at low; omega
  have ne : f≠w := by
    intro e
    rw [e] at bb
    omega
  have sep : ¬KAdj f w := by
    intro h
    have h := h.2
    simp only [abs_le] at h
    omega
  have nq : f≠Q := by
    intro e
    apply fc
    rw [e]
    simp [DefenseLine]
  exact ⟨d,c,f,score,⟨fOn,adj,ne,sep,Or.inr (centre_not_attacked fc)⟩,nq,
    ⟨g,gOn,adj',fc,gc,fs,gs,fa,ga⟩⟩

/-- For both genuine root ray orientations, one real Black reply
either takes the Queen or preserves score 3, cap 3. Only the high
seat's near pass (2,1) needs score 4, cap 4 instead. -/
theorem cappedReset82 {l : ℕ} {w Q : P45} {flip hi : Bool} (big : 9≤l)
    (low : below74 (l:ℤ) 3 w)
    (m : WMove (2*l+1) w (capQueen82 l flip) (capSeat82 l flip hi) w Q) :
    BMove (2*l+1) w Q (capSeat82 l flip hi) Q ∨
    ∃ (d c : ℤ) (f : P45), (d=3 ∧ c=3 ∨ d=4 ∧ c=4) ∧
      BMove (2*l+1) w Q (capSeat82 l flip hi) f ∧ f≠Q ∧
      Pair38 (2*l+1) (2*(l:ℤ)+d) ((l:ℤ)+c) Q f := by
  have on : OnBoard (2*l+1) Q := by
    rcases m with K|r
    · exact (K.2.2.1.1 rfl).elim
    · exact r.2.1
  have nq : Q≠capSeat82 l flip hi := by
    rcases m with K|r
    · exact (K.2.2.1.1 rfl).elim
    · exact r.2.2.2.1
  by_cases taken : KAdj (capSeat82 l flip hi) Q
  · exact Or.inl ⟨on,taken,by cases flip <;> cases hi <;> g82rk,
      by cases flip <;> cases hi <;> g82rk,Or.inl rfl⟩
  · right
    let q := axis82 flip (sub45 (diagC69 l) Q)
    let B : P45 := (1,if hi then 3 else 2)
    have ray := queenDirection82 m
    have ray' : DefenseLine (2,if flip then 1-(l:ℤ) else -(l:ℤ)) q := by
      dsimp [q]
      cases flip <;> g82rk
    have away : ¬close57 q B := by
      dsimp [q,B]
      cases flip <;> cases hi <;> g82rk
    have far : (if flip then 1-(l:ℤ) else -(l:ℤ))≤ -8 := by cases flip <;> simp <;> omega
    cases hi with
    | false =>
      rcases lowOffers82 far ray' away with h|h|h|h
      · exact transportCapPair82 (flip:=flip) (hi:=false) (a:=(0,3)) (v:=(1,2)) (d:=3) (c:=3) big low (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
      · exact transportCapPair82 (flip:=flip) (hi:=false) (a:=(2,1)) (v:=(3,0)) (d:=3) (c:=3) big low (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
      · exact transportCapPair82 (flip:=flip) (hi:=false) (a:=(1,3)) (v:=(1,2)) (d:=3) (c:=3) big low (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
      · exact transportCapPair82 (flip:=flip) (hi:=false) (a:=(2,2)) (v:=(1,3)) (d:=3) (c:=3) big low (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
    | true =>
      rcases highOffers82 far ray' away with h|h|h|h|h
      · exact transportCapPair82 (flip:=flip) (hi:=true) (a:=(1,2)) (v:=(1,3)) (d:=3) (c:=3) big low (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
      · exact transportCapPair82 (flip:=flip) (hi:=true) (a:=(2,3)) (v:=(3,3)) (d:=3) (c:=3) big low (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
      · exact transportCapPair82 (flip:=flip) (hi:=true) (a:=(2,2)) (v:=(3,1)) (d:=3) (c:=3) big low (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
      · exact transportCapPair82 (flip:=flip) (hi:=true) (a:=(0,3)) (v:=(1,3)) (d:=3) (c:=3) big low (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
      · exact transportCapPair82 (flip:=flip) (hi:=true) (d:=4) (c:=4) (a:=(0,4)) (v:=(1,4)) big low (by decide) (by decide) (by decide)
          (by decide) (by simp [Cap38]) (by decide) (by change safePair82 q (0,4) (1,4); rw [h]; dsimp [safePair82]; decide)

#print axioms lowOffers82
#print axioms highOffers82
#print axioms cappedReset82
end OMA.S_oeis_a225551.SolLower82
