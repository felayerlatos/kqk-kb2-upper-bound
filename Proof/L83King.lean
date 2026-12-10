import L83Funds
import L83Offers

namespace OMA.S_oeis_a225551.SolLower83
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower74 SolLower75 SolLower76 SolLower82
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1300000

local macro "g83k" : tactic =>
  `(tactic| (simp [loc72,pt71,diagC69,add45,sub45,OnBoard,KAdj,Apart,close57,abs_le,
     Prod.ext_iff,DefenseLine,sideDist42,uf71,floors45,below74,Cap38,orig38,width45] at * <;> omega))

def kingSeat83 (b : P45) : Prop := b=(2,2) ∨ b=(2,3) ∨ b=(3,3)
def highPane83 : List P45 := [(1,2),(2,2),(1,3),(2,3)]

theorem kingSeatHot83 {l k : ℕ} {w b : P45} (big : 9≤l) (mem : b∈highPane83) :
    Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-3))) (1,0) k w (loc72 l b) := by
  let q : P45 := (1-(l:ℤ),-(l:ℤ))
  have h := reserveCertified69 (by decide : reserveCheck69 (-8,-9) highPane83=true)
  have shape : Static61 q highPane83 := by
    refine ⟨?_,h.2⟩
    intro x inS
    simp [highPane83] at inS
    rcases inS with rfl|rfl|rfl|rfl <;> dsimp [q] <;> g83k
  have fits (x : P45) (inS : x∈highPane83) : floors45 (2*l+1) (uf71 ((l:ℤ)-3)) (loc72 l x) := by
    simp [highPane83] at inS
    rcases inS with rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> g83k
  have r := keepTranslated71 (k:=k) (w:=w) (O:=diagC69 l) (by intro s; g83k) shape fits mem
  have eq : add45 (diagC69 l) q=(1,0) := by dsimp [q];g83k
  rwa [eq] at r

theorem kingDefReply83 {l : ℕ} {w b f : P45} (big : 9≤l)
    (pos : 1≤f.1 ∧ f.1≤3 ∧ 1≤f.2 ∧ f.2≤3 ∧ f.1+f.2≠0 ∧ f.1-f.2≠1)
    (score : 2*(l:ℤ)+4≤(loc72 l f).1+(loc72 l f).2)
    (wLow : w.1+w.2≤2*(l:ℤ)+1) (near : KAdj b f) :
    BMove (2*l+1) w (1,0) (loc72 l b) (loc72 l f) ∧ loc72 l f≠((1,0):P45) := by
  have off : ¬DefenseLine (1,0) (loc72 l f) := by g83k
  have move : KAdj (loc72 l b) (loc72 l f) := by g83k
  have away := apartSum83 (u:=w) (f:=loc72 l f) (by omega)
  exact ⟨⟨by g83k,move,by g83k,by g83k,Or.inr (centre_not_attacked off)⟩,by g83k⟩

theorem kingWait83 {l : ℕ} {w b : P45} (big : 9≤l) (member : kingSeat83 b)
    (low : w.1+w.2≤2*(l:ℤ)+1) :
    ∃ f, kingSeat83 f ∧ BMove (2*l+1) w (1,0) (loc72 l b) (loc72 l f) ∧ loc72 l f≠((1,0):P45) := by
  rcases member with rfl|rfl|rfl
  · exact ⟨(2,3),Or.inr (Or.inl rfl),kingDefReply83 big (by decide) (by g83k) low (by decide)⟩
  · exact ⟨(3,3),Or.inr (Or.inr rfl),kingDefReply83 big (by decide) (by g83k) low (by decide)⟩
  · exact ⟨(2,3),Or.inr (Or.inl rfl),kingDefReply83 big (by decide) (by g83k) low (by decide)⟩

theorem kingExit83 {l k : ℕ} {w b : P45} (big : 9≤l) (member : kingSeat83 b)
    (low : w.1+w.2≤2*(l:ℤ)+1) :
    ∃ f, BMove (2*l+1) w (1,0) (loc72 l b) (loc72 l f) ∧ loc72 l f≠((1,0):P45) ∧
      Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-3))) (1,0) k w (loc72 l f) := by
  rcases member with rfl|rfl|rfl
  · have h := kingDefReply83 (b:=(2,2)) (f:=(1,3)) big (by decide) (by g83k) low (by decide)
    exact ⟨_,h.1,h.2,kingSeatHot83 big (by decide)⟩
  · have h := kingDefReply83 (b:=(2,3)) (f:=(2,2)) big (by decide) (by g83k) low (by decide)
    exact ⟨_,h.1,h.2,kingSeatHot83 big (by decide)⟩
  · have h := kingDefReply83 (b:=(3,3)) (f:=(2,2)) big (by decide) (by g83k) low (by decide)
    exact ⟨_,h.1,h.2,kingSeatHot83 big (by decide)⟩


theorem kingRay083 {h : ℤ} {q : P45} (far : h≤ -9)
    (ray : DefenseLine (1+h,h) q) (ceil : q.1≤ -h ∧ q.2≤ -h) (gap : ¬close57 q (2,2)) :
    safePair82 q (3,1) (2,2) ∨
    safePair82 q (1,3) (2,3) ∨
    safePair82 q (3,1) (3,2) := by
  rcases q with ⟨x,y⟩
  simp [DefenseLine,close57,abs_le,safePair82,Prod.ext_iff] at ray ceil gap ⊢
  rcases ray with a|a|a|a <;> omega

theorem kingRay183 {h : ℤ} {q : P45} (far : h≤ -9)
    (ray : DefenseLine (1+h,h) q) (ceil : q.1≤ -h ∧ q.2≤ -h) (gap : ¬close57 q (2,3)) :
    safePair82 q (2,2) (3,1) ∨
    safePair82 q (1,3) (2,3) ∨
    safePair82 q (3,2) (3,1) ∨ q=(2,1) := by
  rcases q with ⟨x,y⟩
  simp [DefenseLine,close57,abs_le,safePair82,Prod.ext_iff] at ray ceil gap ⊢
  rcases ray with a|a|a|a <;> omega

theorem kingRay283 {h : ℤ} {q : P45} (far : h≤ -9)
    (ray : DefenseLine (1+h,h) q) (ceil : q.1≤ -h ∧ q.2≤ -h) (gap : ¬close57 q (3,3)) :
    safePair82 q (2,2) (3,3) ∨
    safePair82 q (2,3) (1,3) ∨
    safePair82 q (3,2) (3,1) ∨ q=(2,1) := by
  rcases q with ⟨x,y⟩
  simp [DefenseLine,close57,abs_le,safePair82,Prod.ext_iff] at ray ceil gap ⊢
  rcases ray with a|a|a|a <;> omega


theorem kingPaidOffer83 {l : ℕ} {w Q b : P45} (big : 9≤l) (member : kingSeat83 b)
    (low : w.1+w.2≤2*(l:ℤ)-1)
    (m : WMove (2*l+1) w (1,0) (loc72 l b) w Q) :
    BMove (2*l+1) w Q (loc72 l b) Q ∨
    ∃ (c : ℤ) (f : P45), (c=3 ∨ c=4) ∧ BMove (2*l+1) w Q (loc72 l b) f ∧
      Pair38 (2*l+1) (2*(l:ℤ)+4) ((l:ℤ)+c) Q f := by
  have qMove := m.resolve_left (fun mv=>mv.2.2.1.1 rfl)
  let q := sub45 (diagC69 l) Q
  have eq : loc72 l q=Q := addSub61 _ _
  have ray := queenDirection82 m
  have projected : DefenseLine (1+(-(l:ℤ)),-(l:ℤ)) q := by dsimp [q];g83k
  have ceil : q.1≤(l:ℤ) ∧ q.2≤(l:ℤ) := by have z := qMove.2.1; dsimp [q]; g83k
  have different : q≠b := fun e => qMove.2.2.2.1 (eq.symm.trans (congrArg (loc72 l) e))
  have depth : 2*(l:ℤ)+4≤(loc72 l b).1+(loc72 l b).2 := by
    rcases member with rfl|rfl|rfl <;> g83k
  by_cases near : KAdj b q
  · left
    have adj : KAdj (loc72 l b) Q := by rw [←eq];g83k
    have x := (abs_le.mp adj.2.1).2
    have y := (abs_le.mp adj.2.2).2
    have a := apartSum83 (u:=w) (f:=Q) (by omega)
    exact ⟨qMove.2.1,adj,by g83k,by g83k,Or.inl rfl⟩
  · have sep : ¬close57 q b := by
      intro r
      exact near ⟨Ne.symm different,by simpa only [abs_sub_comm] using r.1,
        by simpa only [abs_sub_comm] using r.2⟩
    have use {c : ℤ} {f g : P45} (cc : c=3 ∨ c=4) (hop : KAdj b f) (link : KAdj f g)
        (score : (4:ℤ)≤f.1+f.2 ∧ 4≤g.1+g.2) (hi : Cap38 c f ∧ Cap38 c g)
        (lo : -1≤f.1 ∧ -1≤f.2 ∧ -1≤g.1 ∧ -1≤g.2) (safe : safePair82 q f g) :
        BMove (2*l+1) w Q (loc72 l b) Q ∨
        ∃ (c : ℤ) (f : P45), (c=3 ∨ c=4) ∧ BMove (2*l+1) w Q (loc72 l b) f ∧
          Pair38 (2*l+1) (2*(l:ℤ)+4) ((l:ℤ)+c) Q f := by
      have r := paidPairRel83 (w:=w) (Q:=Q) (d:=4) big (by omega) hop link (by omega) (by decide) score hi lo safe
      exact Or.inr ⟨_,_,cc,r.1,r.2⟩
    rcases member with rfl|rfl|rfl
    · rcases kingRay083 (by omega) projected (by simpa using ceil) sep with h|h|h
      · exact use (c:=3) (f:=(3,1)) (g:=(2,2))
          (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
      · exact use (c:=3) (f:=(1,3)) (g:=(2,3))
          (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
      · exact use (c:=3) (f:=(3,1)) (g:=(3,2))
          (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
    · rcases kingRay183 (by omega) projected (by simpa using ceil) sep with h|h|h|h
      · exact use (c:=3) (f:=(2,2)) (g:=(3,1))
          (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
      · exact use (c:=3) (f:=(1,3)) (g:=(2,3))
          (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
      · exact use (c:=3) (f:=(3,2)) (g:=(3,1))
          (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
      · exact use (c:=4) (f:=(1,3)) (g:=(0,4))
          (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide)
          (by rw [h];dsimp [safePair82];decide)
    · rcases kingRay283 (by omega) projected (by simpa using ceil) sep with h|h|h|h
      · exact use (c:=3) (f:=(2,2)) (g:=(3,3))
          (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
      · exact use (c:=3) (f:=(2,3)) (g:=(1,3))
          (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
      · exact use (c:=3) (f:=(3,2)) (g:=(3,1))
          (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
      · exact use (c:=4) (f:=(3,4)) (g:=(3,3))
          (by decide) (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide)
          (by rw [h];dsimp [safePair82];decide)

/-- This common strategy is independent of which of the two
legal King openings was played. At the King crossover it uses
only a true L-3 floor. It never asks to restore L-2. -/
theorem kingGuard83 {l j k : ℕ} {w b : P45} (big : 9≤l)
    (cap : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ)) (low : w.1+w.2≤2*(l:ℤ)-1)
    (member : kingSeat83 b) (st : Start (2*l+1) w (1,0) (loc72 l b))
    (win : Win (2*l+1) k w (1,0) (loc72 l b)) :
    5*(l:ℤ)-6≤2*((j+k:ℕ):ℤ) := by
  induction k generalizing j w b with
  | zero => exact win.elim
  | succ k ih =>
    obtain ⟨U,Q,m,_,all⟩ := win
    rcases m with K|qm
    · have same := K.1
      subst Q
      have step := K.2.2.1
      have Ucap : U.1≤((j+1:ℕ):ℤ) ∧ U.2≤((j+1:ℕ):ℤ) := by g83k
      have Um : U.1+U.2≤2*(l:ℤ)+1 := by g83k
      by_cases still : U.1+U.2≤2*(l:ℤ)-1
      · obtain ⟨f,seat,rr,no⟩ := kingWait83 big member Um
        have h := ih Ucap still seat (stepStart st (Or.inl K) rr no) (all _ rr).2
        omega
      · obtain ⟨f,rr,no,hold⟩ := kingExit83 (k:=k) big member Um
        have h := endDepth83 (p:=0) (s:=0) big (by decide) (by decide) Ucap
          (by omega) hold (stepStart st (Or.inl K) rr no) (all _ rr).2
        omega
    · have same := qm.1
      subst U
      have mm : WMove (2*l+1) w (1,0) (loc72 l b) w Q := Or.inr qm
      rcases kingPaidOffer83 big member low mm with take|⟨c,f,cc,rr,pair⟩
      · exact ((all _ take).1 rfl).elim
      · have below : below74 (l:ℤ) 4 w := by g83k
        have h := gatedPaidFund83 (p:=1) (extra:=0) big (by decide) (by omega) (by decide)
          (by decide) (by omega) cap below pair (stepStart st mm rr (all f rr).1) (all _ rr).2
        omega

theorem firstKings83 {l k : ℕ} {W : P45} (big : 9≤l)
    (choice : W=(0,1) ∨ W=(1,1)) (m : WMove (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) W (1,0))
    (all : ∀ f, BMove (2*l+1) W (1,0) (orig38 (l:ℤ)) f →
      f≠(1,0) ∧ Win (2*l+1) k W (1,0) f) :
    5*(l:ℤ)-6≤2*((k+1:ℕ):ℤ) := by
  have lead : W.1≤1 ∧ W.2≤1 := by rcases choice with rfl|rfl <;> decide
  have lo : W.1+W.2≤2*(l:ℤ)-1 := by omega
  have rr := kingDefReply83 (b:=(1,1)) (f:=(2,2)) big (by decide) (by g83k) (w:=W) (by omega) (by decide)
  have rep : BMove (2*l+1) W (1,0) (orig38 (l:ℤ)) (loc72 l (2,2)) := by
    simpa [loc72,orig38,diagC69,add45] using rr.1
  have init := originalStart74 (n:=2*l+1) (L:=(l:ℤ)) (by omega) (by omega)
  have start := stepStart init m rep rr.2
  have h := kingGuard83 (j:=1) big lead lo (Or.inl rfl) start (all _ rep).2
  omega

#print axioms kingSeatHot83
#print axioms kingPaidOffer83
#print axioms kingGuard83
#print axioms firstKings83
end OMA.S_oeis_a225551.SolLower83
