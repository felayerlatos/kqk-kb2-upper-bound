import L42Suffix

namespace OMA.S_oeis_a225551.SolLower42
open KnightRun Shared SolLower1 SolLower38 SolLower39 SolLower41
open private contactDistance41 from L41Cadence
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

local macro "geom42" : tactic =>
  `(tactic| (simp [Edge,OnBoard,KAdj,Apart,DefenseLine,Cap38,Prod.ext_iff,abs_le] at * <;> omega))

theorem alongRoot42 {n j z : ℕ} {W Q B w q b : P41} (st : Start n W Q B)
    (path : RootLine38 n W Q B j z w q b) : Start n w q b := by
  induction path with
  | nil => exact st
  | king _ mv rep nc ih => exact stepStart ih mv rep nc
  | queen _ mv _ rep nc ih => exact stepStart ih mv rep nc

private theorem fixedStart42 {n : ℕ} {L : ℤ}
    (board : (n:ℤ)=2*L+1) (big : 4≤L) : Start n (0,0) (1,0) (orig38 L) := by
  exact ⟨by geom42,by geom42,by geom42,by decide,by geom42,by geom42,by geom42,
    centre_not_attacked (by geom42)⟩

/-- Below the lower41 trial clock, the actual soft defence exits
through its first excess. The same chosen state can now cash extra
travel on all eligible edges, and actual depth on that same reply. -/
theorem guardedRoot42 {n k H : ℕ} {L : ℤ}
    (board : (n:ℤ)=2*L+1) (big : 4≤L)
    (short : 10*((k+1:ℕ):ℤ)<28*L-10*(H:ℤ)-144)
    (win : Win n (k+1) (0,0) (1,0) (orig38 L)) :
    ∃ (W Q B : P41) (d c : ℤ) (p : PairExitWide38 n L d c W Q B k)
      (s : GuardCut42 n H 7 p.w p.q p.b p.k (depth41 n p.w) (L-c-(p.z:ℤ))),
      WMove n (0,0) (1,0) (orig38 L) W Q ∧ BMove n W Q (orig38 L) B ∧
      B≠Q ∧ ¬modeWide38 L d p.w p.b ∧ s.j=s.z+H+1 ∧
      1+p.j+p.z+s.j+s.z+s.k=k+1 ∧
      ∀ x y : ℤ, Approach42 n s.k (depth41 n p.w-(s.j:ℤ)+x) s.w s.b →
        Edge n (reserve42 H 7 s.charges s.z (L-c-(p.z:ℤ))+y) s.b →
        2*(reserve42 H 7 s.charges s.z (L-c-(p.z:ℤ))+y)+2≤(n:ℤ) →
        20*L-85+4*(p.z:ℤ)+3*(s.z:ℤ)-5*(H:ℤ)+8*x+4*y≤8*((k+1:ℕ):ℤ) := by
  obtain ⟨W,Q,B,d,c,t,p,mv,rep,nc,ds,cs,weights,wc,stop⟩ := rootTrace41 board big win
  rcases stop with ⟨_,h⟩|⟨near,_,_,_⟩
  · omega
  have first := stepStart (fixedStart42 board big) mv rep nc
  have st := alongRoot42 first p.path
  have rootTime := p.time
  have caps := rootLineCaps38 p.path
  have ww : p.w.1≤t+(p.j:ℤ) ∧ p.w.2≤t+(p.j:ℤ) := by omega
  have mass : 2*L+d-4≤p.w.1+p.w.2 := by
    by_contra lose
    exact near (Or.inl (by omega))
  have wk : Edge n (2*L+d-4-(t+(p.j:ℤ))) p.w := by geom42
  have approx := edgeDepth41.mp wk
  have bh : Edge n (L-c-(p.z:ℤ)) p.b := by
    obtain ⟨_,_,_,_,_,bmass,_,box,_⟩ := p.pair
    unfold Cap38 at box
    geom42
  obtain ⟨cut⟩ := guardedCut42 (H:=H) (e:=depth41 n p.w) 7 (contactDistance41 near bh)
    (by omega) (edgeDepth41.mpr (le_refl _)) bh st p.tail
  rcases cut.reason with early|late
  · have budget := cut.time
    refine ⟨W,Q,B,d,c,p,cut,mv,rep,nc,near,early,by omega,?_⟩
    intro x y ap bd room
    have bill := exitBill42 (by omega) cut room bd ap
    have bills := cut.cost
    omega
  · have bill := thinBill42 (by omega) cut late
    have sideFees : 0≤d-c-t := by omega
    omega

#check guardedRoot42
#print axioms guardedRoot42
end OMA.S_oeis_a225551.SolLower42
