import L85TouchRay
import L85NE

namespace OMA.S_oeis_a225551.SolLower85
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61
  SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower73 SolLower74 SolLower82 SolLower83 SolLower84

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2900000

local macro "g85k" : tactic =>
  `(tactic| (simp [loc72,pt71,diagC69,add45,sub45,OnBoard,KAdj,Apart,close57,abs_le,
    Prod.ext_iff,DefenseLine,sideDist42,uf71,floors45,below74,Cap38,orig38,width45,Edge,
    touchW85,touchB85,deepB85,fit85,pairPoint74] at * <;> omega))

def highSeats85 (b : P45) : Prop := b=(2,2) ∨ b=(2,3)
def oldDeep85 : List P45 := [(0,1),(0,2),(1,1),(1,2)]
def oldTouch85 : List P45 := [(1,2),(1,3),(2,2),(2,3)]

theorem oldPane85 {l : ℕ} {h : ℤ} {b : P45} {R : List P45} (big : 9≤l)
    (hr : 2≤h ∧ h≤3) (shape : Static61 (-9,-10) R)
    (fit : ∀ a∈R, fit85 h a) (mem : b∈R) :
    Warm85 l h (1,0) (loc72 l b) := by
  let q : P45 := (1-(l:ℤ),-(l:ℤ))
  have same : loc72 l q=(1,0) := by dsimp [q];g85k
  have s : Static61 q R := by
    refine ⟨?_,shape.2⟩
    intro a ha
    have x := fit a ha
    have y := shape.1 a ha
    dsimp [q]
    g85k
  intro k w
  have t := keepTranslated71 (n:=2*l+1) (k:=k) (w:=w) (O:=diagC69 l) (F:=uf71 ((l:ℤ)-h))
    (fun _ => by g85k) s (fun a m a0 => by have x := fit a m;cases a0 <;> g85k) mem
  rwa [show add45 (diagC69 l) q=loc72 l q by rfl,same] at t

theorem keepDeep85 {l : ℕ} (big : 9≤l) : Warm85 l 2 (1,0) (loc72 l deepB85) := by
  exact oldPane85 big (by decide) (reserveCertified69 (by decide : reserveCheck69 (-9,-10) oldDeep85=true))
    (by intro a h; simp [oldDeep85] at h; rcases h with rfl|rfl|rfl|rfl <;> decide) (by decide)

theorem keepTouch85 {l : ℕ} (big : 9≤l) : Warm85 l 3 (1,0) (loc72 l touchB85) := by
  exact oldPane85 big (by decide) (reserveCertified69 (by decide : reserveCheck69 (-9,-10) oldTouch85=true))
    (by intro a h; simp [oldTouch85] at h; rcases h with rfl|rfl|rfl|rfl <;> decide) (by decide)

/-- At the one crossover where the deep reply is not legal,
the next attacking King step is either a north step to the
unique (-1,2) point or pays its own tempo in the edge clock. -/
theorem touchClock85 {l j k : ℕ} (big : 9≤l) (past : l+1≤j)
    (st : Start (2*l+1) (loc72 l touchW85) (1,0) (loc72 l touchB85))
    (win : Win (2*l+1) k (loc72 l touchW85) (1,0) (loc72 l touchB85)) :
    5*(l:ℤ)-5≤2*((j+k:ℕ):ℤ) := by
  cases k with
  | zero => exact win.elim
  | succ k =>
    obtain ⟨U,Q,m,_,all⟩ := win
    rcases m with K|qm
    · have same := K.1
      subst Q
      have walk := K.2.2.1
      have farOld := K.2.2.2.2.2
      have noOld := K.2.2.2.2.1
      by_cases north : U.2=(l:ℤ)+2
      · have pt : U=loc72 l (-1,2) := by g85k
        subst U
        have step : BMove (2*l+1) (loc72 l (-1,2)) (1,0) (loc72 l touchB85) (loc72 l deepB85) := by
          have off : ¬DefenseLine (1,0) (loc72 l deepB85) := by g85k
          exact ⟨by g85k,by g85k,by g85k,by g85k,Or.inr (centre_not_attacked off)⟩
        obtain ⟨no,tail⟩ := all _ step
        have cap : (loc72 l (-1,2)).1≤((j+1:ℕ):ℤ) ∧ (loc72 l (-1,2)).2≤((j+1:ℕ):ℤ) := by g85k
        have h := endDepth83 (p:=0) (s:=0) (h:=2) big (by decide) (by decide) cap
          (by g85k) (keepDeep85 big k _) (stepStart st (Or.inl K) step no) tail
        omega
      · have gap : Apart U (loc72 l touchB85) := by g85k
        obtain ⟨f,r,hold⟩ := keepKing45 (keepTouch85 big (k+1) _) walk K.2.2.2.1 gap
        obtain ⟨no,tail⟩ := all _ r
        have edge (a : Side42) : 2*(l:ℤ)-(j:ℤ)≤sideDist42 (2*l+1) a U := by cases a <;> g85k
        have h := fixedDepth83 (h:=3) big (by decide) edge (hold.resolve_left no) (stepStart st (Or.inl K) r no) tail
        omega
    · have same := qm.1
      subst U
      have mnt := touchMount85 (k:=k) big (Or.inr qm)
      obtain ⟨f,r,hold⟩ := mnt
      obtain ⟨no,tail⟩ := all _ r
      have edge (a : Side42) : (l:ℤ)-1≤sideDist42 (2*l+1) a (loc72 l touchW85) :=
        by cases a <;> g85k
      have h := fixedDepth83 (h:=4) big (by decide) edge (hold.resolve_left no)
        (stepStart st (Or.inr qm) r no) tail
      omega

theorem kingHighCross85 {l j k : ℕ} {w U B : P45} (big : 9≤l) (sel : highSeats85 B)
    (cap : U.1≤(j:ℤ) ∧ U.2≤(j:ℤ))
    (sum : 2*(l:ℤ)≤U.1+U.2 ∧ U.1+U.2≤2*(l:ℤ)+1)
    (st : Start (2*l+1) w (1,0) (loc72 l B))
    (mv : WMove (2*l+1) w (1,0) (loc72 l B) U (1,0))
    (all : ∀ f, BMove (2*l+1) U (1,0) (loc72 l B) f → f≠(1,0) ∧ Win (2*l+1) k U (1,0) f) :
    5*(l:ℤ)-5≤2*((j+k:ℕ):ℤ) := by
  have reply {f : P45} (cand : f=deepB85 ∨ f=touchB85)
      (sep : ¬close57 (loc72 l f) U) :
      BMove (2*l+1) U (1,0) (loc72 l B) (loc72 l f) := by
    have on : OnBoard (2*l+1) (loc72 l f) := by rcases cand with rfl|rfl <;> g85k
    have off : ¬DefenseLine (1,0) (loc72 l f) := by rcases cand with rfl|rfl <;> g85k
    have move : KAdj (loc72 l B) (loc72 l f) := by
      rcases sel with rfl|rfl <;> rcases cand with rfl|rfl <;> g85k
    exact ⟨on,move,by g85k,fun h=>sep h.2,Or.inr (centre_not_attacked off)⟩
  by_cases far : ¬close57 (loc72 l deepB85) U
  · have r := reply (Or.inl rfl) far
    obtain ⟨no,tail⟩ := all _ r
    have z := endDepth83 (p:=0) (s:=0) (h:=2) big (by decide) (by decide) cap
      (by omega) (keepDeep85 big k U) (stepStart st mv r no) tail
    omega
  · have land : U=loc72 l touchW85 := by g85k
    subst U
    have r := reply (Or.inr rfl) (by g85k)
    obtain ⟨no,tail⟩ := all _ r
    exact touchClock85 big (by g85k) (stepStart st mv r no) tail

theorem highWait85 {l : ℕ} {U B : P45} (big : 9≤l) (sel : highSeats85 B)
    (low : U.1+U.2≤2*(l:ℤ)-1) :
    ∃ f, highSeats85 f ∧
      BMove (2*l+1) U (1,0) (loc72 l B) (loc72 l f) ∧ loc72 l f≠((1,0):P45) := by
  rcases sel with rfl|rfl
  · exact ⟨(2,3),Or.inr rfl,
      kingDefReply83 big (by decide) (by g85k) (by omega) (by decide)⟩
  · exact ⟨(2,2),Or.inl rfl,
      kingDefReply83 big (by decide) (by g85k) (by omega) (by decide)⟩

/-- Keep the c=3 choices of the old selector, but name the
one lower-scoring change instead of settling it at c=4. -/
theorem highOffer85 {l : ℕ} {w Q B : P45} (big : 9≤l) (sel : highSeats85 B)
    (low : w.1+w.2≤2*(l:ℤ)-1)
    (mv : WMove (2*l+1) w (1,0) (loc72 l B) w Q) :
    BMove (2*l+1) w Q (loc72 l B) Q ∨
    (B=(2,3) ∧ Q=loc72 l (2,1)) ∨
    ∃ f, BMove (2*l+1) w Q (loc72 l B) f ∧ Pair38 (2*l+1) (2*(l:ℤ)+4) ((l:ℤ)+3) Q f := by
  have qm := mv.resolve_left (fun x=>x.2.2.1.1 rfl)
  let q := sub45 (diagC69 l) Q
  have eq : loc72 l q=Q := addSub61 _ _
  have ray := queenDirection82 mv
  have line : DefenseLine (1+(-(l:ℤ)),-(l:ℤ)) q := by dsimp [q];g85k
  have ceil : q.1≤(l:ℤ) ∧ q.2≤(l:ℤ) := by have z := qm.2.1;dsimp [q];g85k
  have diff : q≠B := fun e=>qm.2.2.2.1 (eq.symm.trans (congrArg (loc72 l) e))
  by_cases adj : KAdj B q
  · left
    have sum : 2*(l:ℤ)+4≤(loc72 l B).1+(loc72 l B).2 := by rcases sel with rfl|rfl <;> g85k
    have hop : KAdj (loc72 l B) Q := by rw [←eq];g85k
    have sep : ¬close57 Q w := apartSum83 (by g85k)
    exact ⟨qm.2.1,hop,by g85k,fun a=>sep a.2,Or.inl rfl⟩
  · have far : ¬close57 q B := by
      intro h
      exact adj ⟨Ne.symm diff,by simpa only [abs_sub_comm] using h.1,by simpa only [abs_sub_comm] using h.2⟩
    have send {f g : P45} (hop : KAdj B f) (link : KAdj f g)
        (score : (4:ℤ)≤f.1+f.2 ∧ 4≤g.1+g.2) (hi : Cap38 3 f ∧ Cap38 3 g)
        (lo : -1≤f.1 ∧ -1≤f.2 ∧ -1≤g.1 ∧ -1≤g.2) (safe : safePair82 q f g) :
        ∃ f, BMove (2*l+1) w Q (loc72 l B) f ∧ Pair38 (2*l+1) (2*(l:ℤ)+4) ((l:ℤ)+3) Q f :=
      ⟨_,paidPairRel83 (w:=w) (Q:=Q) (d:=4) big (by omega) hop link (by decide) (by decide) score hi lo safe⟩
    right
    rcases sel with rfl|rfl
    · right
      rcases kingRay083 (by omega) line (by simpa using ceil) far with h|h|h
      · exact send (f:=(3,1)) (g:=(2,2))
          (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
      · exact send (f:=(1,3)) (g:=(2,3))
          (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
      · exact send (f:=(3,1)) (g:=(3,2))
          (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h
    · rcases kingRay183 (by omega) line (by simpa using ceil) far with h|h|h|h
      · exact Or.inr (send (f:=(2,2)) (g:=(3,1))
          (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h)
      · exact Or.inr (send (f:=(1,3)) (g:=(2,3))
          (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h)
      · exact Or.inr (send (f:=(3,2)) (g:=(3,1))
          (by decide) (by decide) (by decide) (by simp [Cap38]) (by decide) h)
      · exact Or.inl ⟨rfl,eq.symm.trans (congrArg (loc72 l) h)⟩

def sortedHighPane85 : List P45 := [(-1,2),(-1,3),(0,2),(0,4),(1,3),(1,4)]

theorem warmHighOffer85 {l j k : ℕ} {w : P45} (big : 10≤l)
    (low : w.1+w.2≤2*(l:ℤ)-1) (cap : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ))
    (st : Start (2*l+1) w (1,0) (loc72 l (2,3)))
    (mv : WMove (2*l+1) w (1,0) (loc72 l (2,3)) w (loc72 l (2,1)))
    (all : ∀ f, BMove (2*l+1) w (loc72 l (2,1)) (loc72 l (2,3)) f →
      f≠loc72 l (2,1) ∧ Win (2*l+1) k w (loc72 l (2,1)) f) :
    5*(l:ℤ)-5≤2*((1+j+k:ℕ):ℤ) := by
  have r := replyLocal83 (l:=l) (w:=w) (a:=(2,3)) (q:=(2,1)) (f:=(1,3))
    (by g85k) (by decide) (apartSum83 (by g85k)) (by decide)
  have warm : Warm85 l 4 (loc72 l (2,1)) (loc72 l (1,3)) := by
    intro k w
    have shape : Static61 (2,1) sortedHighPane85 := reserveCertified69 (by decide)
    have fits (x : P45) (mem : x∈sortedHighPane85) : floors45 (2*l+1) (uf71 ((l:ℤ)-4)) (loc72 l x) := by
      simp [sortedHighPane85] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> g85k
    exact keepTranslated71 (by intro s;g85k) shape fits (by decide)
  exact warmGate85 (p:=1) (d:=4) (c:=4) (h:=4) (v:=loc72 l (0,4)) big
    (by decide) (by decide) (by decide) (by decide) (by decide) cap (by g85k)
    (by g85k) (by g85k) (by g85k) (by g85k) (by g85k) (by g85k) (Or.inl warm)
    (stepStart st mv r.1 r.2) (all _ r.1).2

theorem highKingGuard85 {l j k : ℕ} {w B : P45} (big : 10≤l)
    (cap : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ)) (low : w.1+w.2≤2*(l:ℤ)-1)
    (sel : highSeats85 B) (st : Start (2*l+1) w (1,0) (loc72 l B))
    (win : Win (2*l+1) k w (1,0) (loc72 l B)) :
    5*(l:ℤ)-5≤2*((j+k:ℕ):ℤ) := by
  have big9 : 9≤l := by omega
  induction k generalizing j w B with
  | zero => exact win.elim
  | succ k ih =>
    obtain ⟨U,Q,m,_,all⟩ := win
    rcases m with K|qm
    · have same := K.1
      subst Q
      have hop := K.2.2.1
      have capU : U.1≤((j+1:ℕ):ℤ) ∧ U.2≤((j+1:ℕ):ℤ) := by g85k
      have high : U.1+U.2≤2*(l:ℤ)+1 := by g85k
      by_cases stay : U.1+U.2≤2*(l:ℤ)-1
      · obtain ⟨f,next,r,no⟩ := highWait85 big9 sel stay
        have h := ih capU stay next (stepStart st (Or.inl K) r no) (all _ r).2
        omega
      · have h := kingHighCross85 big9 sel capU ⟨by omega,high⟩ st (Or.inl K) all
        omega
    · have same := qm.1
      subst U
      have mv : WMove (2*l+1) w (1,0) (loc72 l B) w Q := Or.inr qm
      rcases highOffer85 big9 sel low mv with take|⟨rfl,rfl⟩|⟨f,r,pair⟩
      · exact ((all _ take).1 rfl).elim
      · have h := warmHighOffer85 big low cap st mv all
        omega
      · obtain ⟨no,tail⟩ := all _ r
        have lt : below74 (l:ℤ) 4 w := by g85k
        have h := paidGate85 (p:=1) big (by decide) (by decide) (by decide) (by decide)
          cap lt pair (stepStart st mv r no) tail
        omega

theorem firstKings85 {l k : ℕ} {W : P45} (big : 10≤l)
    (choice : W=(0,1) ∨ W=(1,1)) (mv : WMove (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) W (1,0))
    (all : ∀ f, BMove (2*l+1) W (1,0) (orig38 (l:ℤ)) f →
      f≠(1,0) ∧ Win (2*l+1) k W (1,0) f) :
    5*(l:ℤ)-5≤2*((k+1:ℕ):ℤ) := by
  have lead : W.1≤1 ∧ W.2≤1 := by rcases choice with rfl|rfl <;> decide
  have lo : W.1+W.2≤2*(l:ℤ)-1 := by omega
  have rr := kingDefReply83 (l:=l) (b:=(1,1)) (f:=(2,2)) (by omega)
    (by decide) (by g85k) (w:=W) (by omega) (by decide)
  have rep : BMove (2*l+1) W (1,0) (orig38 (l:ℤ)) (loc72 l (2,2)) := by
    simpa [loc72,orig38,diagC69,add45] using rr.1
  have init := originalStart74 (n:=2*l+1) (L:=(l:ℤ)) (by omega) (by omega)
  have h := highKingGuard85 (j:=1) big lead lo (Or.inl rfl)
    (stepStart init mv rep rr.2) (all _ rep).2
  omega

#print axioms kingHighCross85
#print axioms warmHighOffer85
#print axioms highKingGuard85
#print axioms firstKings85
end OMA.S_oeis_a225551.SolLower85

