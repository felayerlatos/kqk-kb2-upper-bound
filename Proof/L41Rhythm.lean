import L41Cadence

namespace OMA.S_oeis_a225551.SolLower41
open KnightRun Shared SolLower1 SolLower4 SolLower38
open private apart41 replyApart41 edgeHop41 edgeMono41 face41 changed41 from L41Rebate
open private nearest41 edgeAt41 contactDistance41 from L41Cadence
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-- Allow an excess H of actual accumulated King moves, and runs of
at most R King moves. r is the present remaining run allowance.
The constraint is on every Black continuation of the White strategy. -/
def Rhythm41 (n H R : ℕ) : ℕ → ℕ → ℕ → ℕ → P41 → P41 → P41 → Prop
  | 0,_,_,_,_,_,_ => False
  | k+1,j,z,r,w,q,b => j≤z+H ∧ ∃ U Q, WMove n w q b U Q ∧ (Q=q → 0<r) ∧
      (Attacked U Q b ∨ ∃ f, BMove n U Q b f) ∧
      ∀ f, BMove n U Q b f → f≠Q ∧
        Rhythm41 n H R k (if Q=q then j+1 else j) (if Q=q then z else z+1)
          (if Q=q then r-1 else R) U Q f

theorem rhythmWin41 {n H R k j z r : ℕ} {w q b : P41}
    (h : Rhythm41 n H R k j z r w q b) : Win n k w q b := by
  induction k generalizing j z r w q b with
  | zero => exact False.elim h
  | succ k ih =>
    obtain ⟨_,U,Q,m,_,live,all⟩ := h
    exact ⟨U,Q,m,live,fun f rep => ⟨(all _ rep).1,ih (all _ rep).2⟩⟩

private abbrev cost41 (H R : ℕ) : ℤ := (H:ℤ)+R+5

private def Span41 (n : ℕ) (m : ℤ) (r : ℕ) (w q b : P41) : Prop :=
  Hold41 n m q r w b ∨ ∃ a A, Buffer41 n a A m r w q b

private theorem holdDepth41 {n r : ℕ} {m : ℤ} {w q b : P41}
    (h : Hold41 n m q r w b) : Edge n m b := by
  cases r with
  | zero => exact h
  | succ r => exact h.1

private theorem spanKing41 {n r : ℕ} {m : ℤ} {w q b U : P41}
    (span : Span41 n m (r+1) w q b) (step : KAdj w U) (neq : U≠q) (sep : Apart U b) :
    ∃ f, BMove n U q b f ∧ (f=q ∨ Edge n m f ∧ Span41 n m r U q f) := by
  rcases span with h|⟨a,l,h⟩
  · obtain ⟨f,reply,cap|keep⟩ := h.2 U step neq sep
    · exact ⟨f,reply,Or.inl cap⟩
    · exact ⟨f,reply,Or.inr ⟨holdDepth41 keep,Or.inl keep⟩⟩
  · obtain ⟨f,reply,keep⟩ := bufferKing41 h step
    exact ⟨f,reply,Or.inr ⟨bufferedDepth41 keep,Or.inr ⟨a,l,keep⟩⟩⟩

private theorem spanQueen41 {n H R j z : ℕ} {e g : ℤ} {w Q b : P41}
    (setup : g-3≤e) (clock : j≤z+H) (fit : 2*g+2≤(n:ℤ))
    (wk : Edge n (e-(j:ℤ)) w) (notBlack : Q≠b) (sep : Apart w b)
    (live : 1≤g-(z:ℤ)-cost41 H R) (deep : Edge n (g-(z:ℤ)-cost41 H R) b) :
    ∃ f, BMove n w Q b f ∧ (f=Q ∨
      Edge n (g-((z+1:ℕ):ℤ)-cost41 H R) f ∧ Span41 n (g-((z+1:ℕ):ℤ)-cost41 H R) R w Q f) := by
  let m : ℤ := g-(z:ℤ)-cost41 H R
  have one : g-((z+1:ℕ):ℤ)-cost41 H R=m-1 := by dsimp [m];omega
  rw [one]
  by_cases stock : Edge n (m+1) b
  · obtain ⟨f,bm,cap|hold⟩ :=
      OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.resetTwo
        (n:=n) (m:=m-1) (q:=Q) (w:=w) (b:=b) R
        (by dsimp [m];omega) (by dsimp [m,cost41];omega)
        (edgeMono41 stock (by omega)) notBlack sep
    · exact ⟨f,bm,Or.inl cap⟩
    · exact ⟨f,bm,Or.inr ⟨holdDepth41 hold,Or.inl hold⟩⟩
  · have floor : depth41 n b=m := by
      have yes := edgeDepth41.mp deep
      have no : ¬(m+1≤depth41 n b) := fun h => stock (edgeDepth41.mpr h)
      omega
    obtain ⟨axis,hface⟩ := nearest41 n b
    have royal := edgeAt41 axis wk
    have space : faceDist41 n axis b+2+(R:ℤ)≤faceDist41 n axis w := by
      dsimp [m,cost41] at floor
      omega
    have room : 2*m+2≤(n:ℤ) := by dsimp [m,cost41];omega
    obtain ⟨f,reply,cap|band⟩ := mount41 (r:=R) axis space deep (by simpa [m] using live) room notBlack
    · exact ⟨f,reply,Or.inl cap⟩
    · exact ⟨f,reply,Or.inr ⟨bufferedDepth41 band,Or.inr ⟨axis,_,band⟩⟩⟩

private theorem followRhythm41 {n H R k j z r : ℕ} {e g : ℤ} {w q b : P41}
    (hn : 5≤n) (setup : g-3≤e) (fit : 2*g+2≤(n:ℤ))
    (wk : Edge n (e-(j:ℤ)) w) (deep : Edge n (g-(z:ℤ)-cost41 H R) b)
    (ob : OnBoard n b) (oq : OnBoard n q) (sep : Apart w b) (safe : ¬Attacked w q b)
    (next : Span41 n (g-(z:ℤ)-cost41 H R) r w q b)
    (win : Rhythm41 n H R k j z r w q b) :
    e+g-cost41 H R-1≤(j:ℤ)+z+k := by
  induction k generalizing j z r w q b with
  | zero => exact win.elim
  | succ k ih =>
    by_cases out : g-(z:ℤ)-cost41 H R≤0
    · have last := face41 hn ob oq sep safe (rhythmWin41 win)
      have wd := edgeDepth41.mp wk
      omega
    obtain ⟨clock,U,Q,move,whenK,_,all⟩ := win
    rcases move with km|qm
    · have eq := km.1; subst Q
      cases r with
      | zero => exact False.elim (Nat.not_lt_zero _ (whenK rfl))
      | succ r =>
        obtain ⟨f,rep,and⟩ := spanKing41 next km.2.2.1 km.2.2.2.1
          (apart41 km.2.2.2.2.1 km.2.2.2.2.2)
        obtain ⟨nc,tail⟩ := all f rep
        obtain ⟨df,next⟩ := and.resolve_left nc
        have eu : Edge n (e-((j+1:ℕ):ℤ)) U :=
          edgeMono41 (edgeHop41 wk km.2.2.1) (by omega)
        have cut := ih eu df rep.1 oq (replyApart41 rep) (rep.2.2.2.2.resolve_left nc) next
          (by simpa using tail)
        omega
    · have eq := qm.1; subst U
      obtain ⟨f,rep,ans⟩ := spanQueen41 (H:=H) (R:=R) setup clock fit wk qm.2.2.2.1 sep (by omega) deep
      obtain ⟨nc,tail⟩ := all f rep
      obtain ⟨df,next⟩ := ans.resolve_left nc
      have changed := changed41 qm.2.2.2.2
      have cut := ih wk df rep.1 qm.2.1 (replyApart41 rep) (rep.2.2.2.2.resolve_left nc) next
        (by simpa [changed] using tail)
      omega

theorem rhythmInterior41 {n H R k r : ℕ} {e g : ℤ} {w q b : P41}
    (hn : 5≤n) (setup : g-3≤e) (fit : 2*g+2≤(n:ℤ))
    (wk : Edge n e w) (deep : Edge n g b)
    (ob : OnBoard n b) (oq : OnBoard n q) (nc : q≠b) (sep : Apart w b) (safe : ¬Attacked w q b)
    (win : Rhythm41 n H R k 0 0 r w q b) :
    e+g-((H:ℤ)+R+6)≤(k:ℤ) := by
  let m : ℤ := g-cost41 H R
  by_cases shallow : m≤0
  · have last := face41 hn ob oq sep safe (rhythmWin41 win)
    have wd := edgeDepth41.mp wk
    dsimp [m,cost41] at shallow
    omega
  have ed : Edge n m b := edgeMono41 deep (by dsimp [m,cost41];omega)
  have orig : Edge n (m+2) b := edgeMono41 deep (by dsimp [m,cost41];omega)
  have hold : Hold41 n m q r w b := by
    cases r with
    | zero => exact ed
    | succ r =>
      refine ⟨ed,?_⟩
      intro U _ _ sep
      exact OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.resetTwo r
        (by omega) (by dsimp [m,cost41];omega) orig nc sep
  have lower := followRhythm41 (j:=0) (z:=0) hn setup fit (by simpa using wk)
    (by simpa [m] using ed) ob oq sep safe (Or.inl (by simpa [m] using hold)) win
  dsimp [cost41] at lower
  omega

theorem rhythmContact41 {n H R k r : ℕ} {L d c j z t : ℤ} {w q b : P41}
    (board : (n:ℤ)=2*L+1) (big : 4≤L) (ds : 0≤d ∧ d≤4) (fee : 1≤c+z)
    (capW : w.1≤t+j ∧ w.2≤t+j) (near : ¬modeWide38 L d w b)
    (hb : OnBoard n b) (hq : OnBoard n q) (gap : Apart w b)
    (pair : Pair38 n (2*L+d) (L+c+z) q b)
    (win : Rhythm41 n H R k 0 0 r w q b) :
    3*L+d-c-t-((H:ℤ)+R+9)≤1+j+z+(k:ℤ) := by
  obtain ⟨_,_,_,safe,_,bs,_,cap,_⟩ := pair
  unfold Cap38 at cap
  have mass : 2*L+d-4≤w.1+w.2 := by by_contra h; exact near (Or.inl (by omega))
  have bk : Edge n (L-c-z) b := by unfold Edge; omega
  have wk : Edge n (2*L+d-4-(t+j)) w := by unfold Edge; omega
  have neq : q≠b := by rintro rfl; simp [DefenseLine] at safe
  have h := rhythmInterior41 (e:=depth41 n w) (g:=L-c-z)
    (by omega) (contactDistance41 near bk) (by omega) (edgeDepth41.mpr (le_refl _)) bk
    hb hq neq gap (centre_not_attacked safe) win
  have e := edgeDepth41.mp wk
  omega

/-- A parameter result for the full root split: under a sub-3L clock
a genuine reachable contact cannot carry any strategy within the
specified two allowances. This is not a new unconditional diameter bound. -/
theorem rootNeedsRhythmExit41 {n k H R r : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 4≤L)
    (short : ((k+1:ℕ):ℤ)<3*L-((H:ℤ)+R+9))
    (win : Win n (k+1) (0,0) (1,0) (orig38 L)) :
    ∃ (W Q B : P41) (d c t : ℤ) (x : PairExitWide38 n L d c W Q B k),
      WMove n (0,0) (1,0) (orig38 L) W Q ∧ BMove n W Q (orig38 L) B ∧
      B≠Q ∧ ¬modeWide38 L d x.w x.b ∧ ¬Rhythm41 n H R x.k 0 0 r x.w x.q x.b := by
  obtain ⟨W,Q,B,d,c,t,x,mv,rep,nc,ds,cs,cost,wc,stop⟩ := rootTrace41 board big win
  rcases stop with ⟨_,h⟩|⟨near,_,_,_⟩
  · omega
  · refine ⟨W,Q,B,d,c,t,x,mv,rep,nc,near,?_⟩
    intro plan
    have cap := rootLineCaps38 x.path
    have wcap : x.w.1≤t+(x.j:ℤ) ∧ x.w.2≤t+(x.j:ℤ) := by omega
    have net : 0≤d-c-t := by omega
    have h := rhythmContact41 board big (by omega) (by omega) wcap near
      x.onB x.onQ x.gap x.pair plan
    have e := x.time
    omega

#print axioms rhythmInterior41
#print axioms rhythmContact41
#print axioms rootNeedsRhythmExit41
end OMA.S_oeis_a225551.SolLower41
