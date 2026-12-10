import U98Gap
import U91Trigger

namespace OMA.S_oeis_a225551.SolUpper99
open KnightRun Shared SolLower45 SolUpper91 SolUpper94 SolUpper98
open EdgeBridge (neighbors neighbor_ok near_ok After)

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 6400000

local macro "arith99" : tactic =>
  `(tactic| (simp [board98,at98,add45,box94,OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine] at * <;> omega))

/-- The upper98 centre reply checker still applies after the first Kf6.
Even its expanded radius misses no actual move of the black king. -/
theorem menuAtFive99 {t : ℕ} {q b f : P45}
    (big : 16≤t) (qb : box94 8 q) (bb : box94 8 b) :
    BMove (board98 t) (5,5) (at98 t q) (at98 t b) (at98 t f) ↔ f∈menu98 q b := by
  constructor
  · rintro ⟨_,adj,_,_,safe⟩
    have rel : KAdj b f := by arith99
    refine List.mem_filter.mpr ⟨(neighbor_ok).mpr ((near_ok (a:=0)).mpr (by simpa [EdgeBridge.tr] using rel)),?_⟩
    apply decide_eq_true
    by_cases e : f=q
    · exact Or.inl e
    · refine Or.inr (fun line => ?_)
      have off : at98 t f≠at98 t q := fun h=>e (shiftEq94.mp h)
      have inc : DefenseLine (at98 t q) (at98 t f) := by arith99
      exact (safe.resolve_left off) (centre_attack_leftBelow inc off (Or.inl (by arith99)))
  · intro row
    obtain ⟨nb,hinge⟩ := List.mem_filter.mp row
    have adj : KAdj b f := by simpa [EdgeBridge.tr] using (near_ok (a:=0)).mp (neighbor_ok.mp nb)
    have h : f=q ∨ ¬DefenseLine q f := of_decide_eq_true hinge
    refine ⟨by arith99,by arith99,by arith99,by arith99,?_⟩
    rcases h with rfl|no
    · exact Or.inl rfl
    · exact Or.inr (centre_not_attacked (by arith99))

def northQ99 (t : ℕ) : P45 := ((t:ℤ)+2,t)

/-- True northwest quadrant of the unchanged queen. The excluded
diagonal is also what makes queen capture impossible. -/
def northBand99 (t : ℕ) (x y : ℤ) : Prop :=
  OnBoard (board98 t) (x,y) ∧ x≤(t:ℤ)+1 ∧ (t:ℤ)+1≤y ∧ x+y≠2*(t:ℤ)+2

def northReach99 (t s : ℕ) (bank x y : ℤ) : Prop :=
  northBand99 t x y ∧ (t:ℤ)+bank≤(s:ℤ)+x ∧ y≤(t:ℤ)+(s:ℤ)-3

local macro "band99" : tactic =>
  `(tactic| (simp [northReach99,northBand99,northQ99,board98,OnBoard,KAdj,abs_le,
    Prod.ext_iff,DefenseLine] at * <;> omega))

theorem northKeep99 {t : ℕ} {s x y f g : ℤ}
    (_big : 16≤t) (sk : s≤(t:ℤ)-1) (band : northBand99 t x y)
    (reply : BMove (board98 t) (s,s) (northQ99 t) (x,y) (f,g)) :
    northBand99 t f g ∧ (f,g)≠northQ99 t := by
  obtain ⟨on,adj,ne,far,safe⟩ := reply
  have off : (f,g)≠northQ99 t := by band99
  have nr : ¬DefenseLine (northQ99 t) (f,g) :=
    fun ray => (safe.resolve_left off)
      (centre_attack_leftBelow ray off (Or.inr (by band99)))
  exact ⟨by band99,off⟩

private theorem northLegal99 {t : ℕ} {s x y f g : ℤ} (sk : s≤(t:ℤ)-1)
    (band : northBand99 t f g) (adj : KAdj (x,y) (f,g)) :
    BMove (board98 t) (s,s) (northQ99 t) (x,y) (f,g) :=
  ⟨band.1,adj,by band99,by band99,Or.inr (centre_not_attacked (by band99))⟩

/-- A tangential step to either side of the excluded diagonal is
available. At the two remaining rectangle corners use an axial step. -/
theorem northLive99 {t : ℕ} {s x y : ℤ} (big : 16≤t) (sk : s≤(t:ℤ)-1)
    (band : northBand99 t x y) :
    ∃ f, BMove (board98 t) (s,s) (northQ99 t) (x,y) f := by
  by_cases left : 0<x ∧ y+1<(board98 t:ℤ)
  · exact ⟨(x-1,y+1),northLegal99 sk (by band99) (by band99)⟩
  by_cases right : x<(t:ℤ)+1 ∧ (t:ℤ)+1<y
  · exact ⟨(x+1,y-1),northLegal99 sk (by band99) (by band99)⟩
  by_cases base : x=0
  · exact ⟨(x+1,y),northLegal99 sk (by band99) (by band99)⟩
  · exact ⟨(x-1,y),northLegal99 sk (by band99) (by band99)⟩

/-- Simultaneous north-east royal advance. Black never crosses the
old queen's real rank or file. The two exact displacement bounds are
transported along the *same* sequence of replies. -/
theorem northEscortTo99 {t s d stop clock : ℕ} {bank x y : ℤ}
    (big : 16≤t) (front : 4≤s) (stop_ : stop≤t-1) (end_ : s+d=stop) (p : northReach99 t s bank x y)
    (receive : ∀ a b, northReach99 t stop bank a b →
      Win (board98 t) clock ((stop:ℤ),(stop:ℤ)) (northQ99 t) (a,b)) :
    Win (board98 t) (clock+d) ((s:ℤ),(s:ℤ)) (northQ99 t) (x,y) := by
  induction d generalizing s x y with
  | zero =>
    have eq : s=stop := by omega
    subst s
    exact receive x y p
  | succ d ih =>
    have sk : ((s+1:ℕ):ℤ)≤(t:ℤ)-1 := by omega
    have wk : WMove (board98 t) ((s:ℤ),(s:ℤ)) (northQ99 t) (x,y)
        (((s+1:ℕ):ℤ),((s+1:ℕ):ℤ)) (northQ99 t) := by
      left
      band99
    refine ⟨_,_,wk,Or.inr (northLive99 big sk p.1),?_⟩
    rintro ⟨f,g⟩ reply
    obtain ⟨bn,off⟩ := northKeep99 big sk p.1 reply
    have adj := reply.2.1
    have h : northReach99 t (s+1) bank f g := by band99
    exact ⟨off,ih (by omega) (by omega) h⟩

/-- Exact time and a necessary band for the new continuation, in the
true-north board view. The lower x bound is 4 or 5 on the two roots;
the black king has not reached the true edge. -/
def northPort99 (t : ℕ) (bank : ℤ) : Prop :=
  ∀ x y : ℤ, bank+1≤x → x≤(t:ℤ)+1 → 2≤y → y≤(t:ℤ)-3 → x-y≠4 →
    Win (board98 t) (2*t-5) (((t-1:ℕ):ℤ),((t-1:ℕ):ℤ)) ((t:ℤ)+2,(t:ℤ)-2) (x,y)

theorem northToPort99 {t : ℕ} {i : ℤ} (big : 16≤t)
    (near : i=-1 ∨ i=0) (tail : northPort99 t (i+4)) :
    Win (board98 t) (3*t-10) (4,4) (at98 t (2,0)) (at98 t (i,1)) := by
  have start : northReach99 t 4 (i+4) ((t:ℤ)+i) ((t:ℤ)+1) := by band99
  have all : ∀ x y, northReach99 t (t-1) (i+4) x y →
      Win (board98 t) (2*t-5) (((t-1:ℕ):ℤ),((t-1:ℕ):ℤ)) (northQ99 t) (x,y) := by
    intro x y h
    let d : ℤ := (2*(t:ℤ))-2-y
    have won := viewWin91 .north (tail x d
      (by band99) (by band99)
      (by dsimp [d];band99) (by dsimp [d];band99)
      (by dsimp [d];band99))
    convert won using 1 <;> simp [view91,DeepArrival.FileMirror.rot,Prod.swap,board98,northQ99,d] <;> omega
  have res := northEscortTo99 (s:=4) (d:=t-5) (stop:=t-1) (clock:=2*t-5) big (by decide) (by omega) (by omega) start all
  have time : 2*t-5+(t-5)=3*t-10 := by omega
  simpa [time,at98,add45,northQ99] using res

#print axioms menuAtFive99
#print axioms northKeep99
#print axioms northEscortTo99
#print axioms northToPort99
end OMA.S_oeis_a225551.SolUpper99
