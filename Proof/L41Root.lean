import L41Rebate

namespace OMA.S_oeis_a225551.SolLower41
open KnightRun Shared SolLower1 SolLower38 SolLower39
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

local macro "geo41" : tactic =>
  `(tactic| (simp [Edge,OnBoard,KAdj,Apart,DefenseLine,Cap38,Prod.ext_iff,abs_le] at * <;> omega))

def margin41 (L d j : ℤ) : ℤ := 2*L+d-4-j

/-- Rejoin the selected root prefix at its actual contact node. The
additional quantities all come from the very same continuation. -/
theorem contact41 {n k : ℕ} {L d c j z : ℤ} {w q b : P41}
    (board : (n:ℤ)=2*L+1) (big : 4≤L) (dd : 0≤d ∧ d≤4) (hh : 1≤c+z)
    (wcap : w.1≤j ∧ w.2≤j) (near : ¬modeWide38 L d w b)
    (hb : OnBoard n b) (hq : OnBoard n q) (gap : Apart w b)
    (pair : Pair38 n (2*L+d) (L+c+z) q b) (win : Win n k w q b) :
    ∃ t : Cut41 n w q b k, 0≤debt41 (margin41 L d j) t ∧
      5*L+2*d-c-13+z+(t.rebate:ℤ)+2*debt41 (margin41 L d j) t≤2*(j+z+(k:ℤ)) := by
  obtain ⟨_,_,_,safe,_,sum,_,cap,_⟩ := pair
  unfold Cap38 at cap
  have s : 2*L+d-4≤w.1+w.2 := by
    by_contra no
    exact near (Or.inl (by omega))
  have wk : Edge n (margin41 L d j) w := by unfold margin41;geo41
  have bk : Edge n (L-c-z) b := by geo41
  have neq : q≠b := by rintro rfl; simp [DefenseLine] at safe
  obtain ⟨t,paid,bill⟩ := interiorRebate41 (by omega) (by omega)
    wk bk hb hq neq gap (centre_not_attacked safe) win
  refine ⟨t,paid,?_⟩
  unfold margin41 at bill ⊢
  omega

def rootGain41 {n k : ℕ} {w q b : P41} (e z : ℤ) (c : Cut41 n w q b k) : ℤ :=
  z+(c.rebate:ℤ)+2*debt41 e c

def rootExit41 {n k : ℕ} {L d c t : ℤ} {W Q B : P41}
    (x : PairExitWide38 n L d c W Q B k) : Prop :=
  (High38 n x.b ∧ 3*L-6≤((k+1:ℕ):ℤ)) ∨
  (¬modeWide38 L d x.w x.b ∧ ∃ y : Cut41 n x.w x.q x.b x.k,
    0≤debt41 (margin41 L d (t+(x.j:ℤ))) y ∧
    5*L-9+rootGain41 (margin41 L d (t+(x.j:ℤ))) (x.z:ℤ) y≤2*((k+1:ℕ):ℤ))

private theorem seed41 {n k : ℕ} {L d c t : ℤ} {W Q B : P41}
    (board : (n:ℤ)=2*L+1) (big : 4≤L)
    (dd : 0≤d ∧ d≤4) (cs : 1≤c ∧ c≤3)
    (cost : 0≤t ∧ t≤1 ∧ 2≤2*d-c-2*t) (wc : W.1≤t ∧ W.2≤t)
    (ob : OnBoard n B) (on : OnBoard n Q) (gap : Apart W B)
    (pair : Pair38 n (2*L+d) (L+c) Q B)
    (win : Win n k W Q B) :
    ∃ x : PairExitWide38 n L d c W Q B k, rootExit41 (t:=t) x := by
  have init : Pair38 n (2*L+d) (L+c+((0:ℕ):ℤ)) Q B := by simpa using pair
  have out : Nonempty (PairExitWide38 n L d c W Q B k) := by
    simpa only [Nat.zero_add] using followWide38 board big dd.1 RootLine38.nil ob on gap init win
  obtain ⟨x⟩ := out
  have cap := rootLineCaps38 x.path
  have wk : x.w.1≤t+(x.j:ℤ) ∧ x.w.2≤t+(x.j:ℤ) := by omega
  have time := x.time
  refine ⟨x,?_⟩
  rcases x.stop with hi|near
  · have bill := highCredit38 (highWallLinked39 n) board big wk hi x.onB x.pair x.tail
    exact Or.inl ⟨hi,by omega⟩
  · obtain ⟨y,debt,bill⟩ := contact41 board big dd (by omega) wk near x.onB x.onQ x.gap x.pair x.tail
    refine Or.inr ⟨near,y,debt,?_⟩
    unfold rootGain41
    omega

/-- All legal first White choices are covered. In the low branch
the first move, first black reply, precontact and contact traces
refer to a single path through the chosen Win proof. -/
theorem rootTrace41 {n k : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 4≤L)
    (win : Win n (k+1) (0,0) (1,0) (orig38 L)) :
    ∃ (W Q B : P41) (d c t : ℤ) (x : PairExitWide38 n L d c W Q B k),
      WMove n (0,0) (1,0) (orig38 L) W Q ∧
      BMove n W Q (orig38 L) B ∧ B≠Q ∧
      (2≤d ∧ d≤4) ∧ (1≤c ∧ c≤3) ∧ (0≤t ∧ t≤1 ∧ 2≤2*d-c-2*t) ∧
      (W.1≤t ∧ W.2≤t) ∧ rootExit41 (t:=t) x := by
  obtain ⟨W,Q,mv,_,all⟩ := win
  rcases mv with km|qm
  · have eq := km.1; subst Q
    have adj := km.2.2.1
    have ck : W.1≤1 ∧ W.2≤1 := by geo41
    have r : BMove n W (1,0) (orig38 L) (outer38 L) :=
      ⟨by geo41,by geo41,by geo41,by geo41,Or.inr (centre_not_attacked (by geo41))⟩
    have pair := outerPair38 (c:=1) board big (by decide)
    obtain ⟨nc,go⟩ := all _ r
    have gap : Apart W (outer38 L) := by geo41
    obtain ⟨x,h⟩ := seed41 (d:=4) (c:=3) (t:=1) board big
      (by decide) (by decide) (by decide) ck r.1 (by geo41) gap pair go
    exact ⟨W,(1,0),outer38 L,4,3,1,x,Or.inl km,r,nc,by decide,by decide,by decide,ck,h⟩
  · have eq := qm.1; subst W
    rcases allQueenSeeds38 board big (Or.inr qm) with take|⟨B,d,c,dd,cs,score,r,p⟩
    · exact ((all Q take).1 rfl).elim
    obtain ⟨nc,go⟩ := all _ r
    have bx := r.2.1
    have gap : Apart (0,0) B := by geo41
    obtain ⟨x,h⟩ := seed41 (t:=0) board big (by omega) cs
      (by omega) (by simp) r.1 qm.2.1 gap p go
    exact ⟨(0,0),Q,B,d,c,0,x,Or.inr qm,r,nc,dd,cs,by omega,by simp,h⟩

/-- Exact linear target for the next defence. Below the trial slope
11/8 (up to C), the same root path must use a contact with too little
combined credit. No universal lower bound on this credit is assumed. -/
theorem trialSlope41 {n k : ℕ} {L C : ℤ} (board : (n:ℤ)=2*L+1) (big : 6≤L)
    (allow : 0≤C) (win : Win n (k+1) (0,0) (1,0) (orig38 L))
    (early : 4*((k+1:ℕ):ℤ)<11*L-18-C) :
    ∃ (W Q B : P41) (d c t : ℤ) (x : PairExitWide38 n L d c W Q B k)
       (y : Cut41 n x.w x.q x.b x.k),
      WMove n (0,0) (1,0) (orig38 L) W Q ∧
      BMove n W Q (orig38 L) B ∧ B≠Q ∧ ¬modeWide38 L d x.w x.b ∧
      2*rootGain41 (margin41 L d (t+(x.j:ℤ))) (x.z:ℤ) y+C<L ∧
      5*L-9+rootGain41 (margin41 L d (t+(x.j:ℤ))) (x.z:ℤ) y≤2*((k+1:ℕ):ℤ) := by
  obtain ⟨W,Q,B,d,c,t,x,mv,rep,nc,_,_,_,_,h⟩ := rootTrace41 board (by omega) win
  rcases h with ⟨_,hi⟩|⟨near,y,_,bill⟩
  · omega
  · exact ⟨W,Q,B,d,c,t,x,y,mv,rep,nc,near,by omega,bill⟩

#print axioms contact41
#print axioms rootTrace41
#print axioms trialSlope41
end OMA.S_oeis_a225551.SolLower41
