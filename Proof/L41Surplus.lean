import L41Rhythm

namespace OMA.S_oeis_a225551.SolLower41
open KnightRun Shared SolLower1 SolLower38
open private apart41 replyApart41 edgeHop41 edgeMono41 face41 changed41 from L41Rebate
open private contactDistance41 from L41Cadence
open private Span41 spanKing41 spanQueen41 holdDepth41 from L41Rhythm
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-- Only the actual prefix imbalance J−Z is bounded. Arbitrarily
long consecutive King runs are permitted. -/
def Surplus41 (n H : ℕ) : ℕ → ℕ → ℕ → P41 → P41 → P41 → Prop
  | 0,_,_,_,_,_ => False
  | k+1,j,z,w,q,b => j≤z+H ∧ ∃ U Q, WMove n w q b U Q ∧
      (Attacked U Q b ∨ ∃ f, BMove n U Q b f) ∧
      ∀ f, BMove n U Q b f → f≠Q ∧
        Surplus41 n H k (if Q=q then j+1 else j) (if Q=q then z else z+1) U Q f

theorem surplusWin41 {n H k j z : ℕ} {w q b : P41}
    (h : Surplus41 n H k j z w q b) : Win n k w q b := by
  induction k generalizing j z w q b with
  | zero => exact False.elim h
  | succ k ih =>
    obtain ⟨_,U,Q,m,live,all⟩ := h
    exact ⟨U,Q,m,live,fun f rep => ⟨(all _ rep).1,ih (all _ rep).2⟩⟩

private abbrev floorSoft41 (H R B z : ℕ) (g : ℤ) : ℤ :=
  g-2*(B:ℤ)-(z:ℤ)-((H:ℤ)+R+5)

private def Soft41 (n R k j B : ℕ) (m : ℤ) (w q b : P41) : Prop :=
  ((R+1:ℤ)*(B:ℤ)≤(j:ℤ) ∧ Hold41 n m q k w b) ∨
  ∃ r : ℕ, r≤R ∧ (R+1:ℤ)*(B:ℤ)+(R:ℤ)-(r:ℤ)≤(j:ℤ) ∧ Span41 n m r w q b

private theorem softCount41 {n R k j B : ℕ} {m : ℤ} {w q b : P41}
    (s : Soft41 n R k j B m w q b) : (R+1:ℤ)*(B:ℤ)≤(j:ℤ) := by
  rcases s with ⟨c,_⟩|⟨r,lim,credit,_⟩ <;> omega

private theorem costStep41 (R B : ℕ) :
    (R+1:ℤ)*((B+1:ℕ):ℤ)=(R+1:ℤ)*(B:ℤ)+(R:ℤ)+1 := by
  simp [mul_add]; omega

private theorem softKing41 {n H R k j B z : ℕ} {g : ℤ} {w q b U : P41}
    (fit : 2*g+2≤(n:ℤ)) (mature : 2≤floorSoft41 H R B z g)
    (deep : Edge n (floorSoft41 H R B z g) b) (oldQ : q≠b)
    (s : Soft41 n R (k+1) j B (floorSoft41 H R B z g) w q b)
    (adj : KAdj w U) (diff : U≠q) (gap : Apart U b) :
    ∃ f, BMove n U q b f ∧ (f=q ∨ ∃ C : ℕ,
      Edge n (floorSoft41 H R C z g) f ∧ Soft41 n R k (j+1) C (floorSoft41 H R C z g) U q f) := by
  rcases s with ⟨cash,hold⟩|⟨r,lim,credit,span⟩
  · obtain ⟨f,rep,cap|keep⟩ := hold.2 U adj diff gap
    · exact ⟨f,rep,Or.inl cap⟩
    · exact ⟨f,rep,Or.inr ⟨B,holdDepth41 keep,Or.inl ⟨by omega,keep⟩⟩⟩
  · cases r with
    | zero =>
      have eq : floorSoft41 H R (B+1) z g = floorSoft41 H R B z g-2 := by
        dsimp [floorSoft41];omega
      obtain ⟨f,rep,cap|hold⟩ :=
        OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.resetTwo
          (n:=n) (m:=floorSoft41 H R (B+1) z g) (q:=q) (w:=U) (b:=b) k
          (by omega) (by dsimp [floorSoft41];omega) (edgeMono41 deep (by omega)) oldQ gap
      · exact ⟨f,rep,Or.inl cap⟩
      · have ac := costStep41 R B
        exact ⟨f,rep,Or.inr ⟨B+1,holdDepth41 hold,Or.inl ⟨by omega,hold⟩⟩⟩
    | succ r =>
      obtain ⟨f,rep,cap|⟨ed,stay⟩⟩ := spanKing41 span adj diff gap
      · exact ⟨f,rep,Or.inl cap⟩
      · exact ⟨f,rep,Or.inr ⟨B,ed,Or.inr ⟨r,by omega,by omega,stay⟩⟩⟩

/-- A long King run incurs one two-layer repair, not an ongoing
penalty. Its R+1 King steps are assigned disjointly to this repair. -/
private theorem traceSoft41 {n H R k j z B : ℕ} {e g : ℤ} {w q b : P41}
    (hn : 5≤n) (setup : g-3≤e) (fit : 2*g+2≤(n:ℤ))
    (wk : Edge n (e-(j:ℤ)) w) (deep : Edge n (floorSoft41 H R B z g) b)
    (ob : OnBoard n b) (oq : OnBoard n q) (nc : q≠b) (sep : Apart w b) (safe : ¬Attacked w q b)
    (stage : Soft41 n R k j B (floorSoft41 H R B z g) w q b)
    (win : Surplus41 n H k j z w q b) :
    ∃ (J Z D : ℕ), J≤Z+H ∧ (R+1:ℤ)*(D:ℤ)≤(J:ℤ) ∧
      g-((H:ℤ)+R+6)≤(Z:ℤ)+2*(D:ℤ) ∧ e-1+(Z:ℤ)≤(j:ℤ)+z+k := by
  induction k generalizing j z B w q b with
  | zero => exact win.elim
  | succ k ih =>
    by_cases out : floorSoft41 H R B z g≤1
    · have face := face41 hn ob oq sep safe (surplusWin41 win)
      have wd := edgeDepth41.mp wk
      dsimp [floorSoft41] at out
      exact ⟨j,z,B,win.1,softCount41 stage,by omega,by omega⟩
    obtain ⟨clock,U,Q,m,_,all⟩ := win
    rcases m with km|qm
    · have eq := km.1; subst Q
      obtain ⟨f,rep,ans⟩ := softKing41 fit (by omega) deep nc stage km.2.2.1 km.2.2.2.1
        (apart41 km.2.2.2.2.1 km.2.2.2.2.2)
      obtain ⟨fneq,tail⟩ := all f rep
      obtain ⟨C,ed,guard⟩ := ans.resolve_left fneq
      have u : Edge n (e-((j+1:ℕ):ℤ)) U := edgeMono41 (edgeHop41 wk km.2.2.1) (by omega)
      obtain ⟨J,Z,D,hJ,hD,hfloor,bill⟩ := ih (j:=j+1) (z:=z) (B:=C)
        u ed rep.1 oq (Ne.symm fneq) (replyApart41 rep) (rep.2.2.2.2.resolve_left fneq) guard
        (by simpa using tail)
      exact ⟨J,Z,D,hJ,hD,hfloor,by omega⟩
    · have eq := qm.1; subst U
      have bc := softCount41 stage
      obtain ⟨f,rep,ans⟩ := spanQueen41 (H:=H) (R:=R) (j:=j) (z:=z) (g:=g-2*(B:ℤ))
        (by omega) clock (by omega) wk qm.2.2.2.1 sep (by exact (show 1≤floorSoft41 H R B z g by omega)) deep
      obtain ⟨fneq,tail⟩ := all f rep
      obtain ⟨ed,span⟩ := ans.resolve_left fneq
      have guard : Soft41 n R k j B (floorSoft41 H R B (z+1) g) w Q f :=
        Or.inr ⟨R,le_refl _,by omega,span⟩
      have changed := changed41 qm.2.2.2.2
      obtain ⟨J,Z,D,hJ,hD,hfloor,bill⟩ := ih (j:=j) (z:=z+1) (B:=B)
        wk ed rep.1 qm.2.1 (Ne.symm fneq) (replyApart41 rep) (rep.2.2.2.2.resolve_left fneq) guard
        (by simpa [changed] using tail)
      exact ⟨J,Z,D,hJ,hD,hfloor,by omega⟩

theorem surplusInterior41 {n H k : ℕ} (R : ℕ) {e g : ℤ} {w q b : P41}
    (hn : 5≤n) (setup : g-3≤e) (fit : 2*g+2≤(n:ℤ))
    (wk : Edge n e w) (deep : Edge n g b)
    (ob : OnBoard n b) (oq : OnBoard n q) (nc : q≠b) (sep : Apart w b) (safe : ¬Attacked w q b)
    (win : Surplus41 n H k 0 0 w q b) :
    ∃ (J Z B : ℕ), J≤Z+H ∧ (R+1:ℤ)*(B:ℤ)≤(J:ℤ) ∧
      g-((H:ℤ)+R+6)≤(Z:ℤ)+2*(B:ℤ) ∧ e-1+(Z:ℤ)≤(k:ℤ) := by
  let m := floorSoft41 H R 0 0 g
  by_cases little : m≤1
  · have f := face41 hn ob oq sep safe (surplusWin41 win)
    have s := edgeDepth41.mp wk
    simp [m,floorSoft41] at little
    exact ⟨0,0,0,by omega,by simp,by omega,by omega⟩
  have ed : Edge n m b := edgeMono41 deep (by simp [m,floorSoft41];omega)
  have orig : Edge n (m+2) b := edgeMono41 deep (by simp [m,floorSoft41];omega)
  have h : Hold41 n m q R w b := by
    cases R with
    | zero => exact ed
    | succ r =>
      refine ⟨ed,?_⟩
      intro U _ _ sep
      exact OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.resetTwo r
        (by omega) (by simp [m,floorSoft41];omega) orig nc sep
  have start : Soft41 n R k 0 0 m w q b := Or.inr ⟨R,le_refl _,by simp,Or.inl h⟩
  simpa using traceSoft41 hn setup fit (by simpa using wk) ed ob oq nc sep safe start win

/-- A numerical member of the new family. No bound on the length
of any single King run remains. -/
theorem surplusContact41 {n H k : ℕ} {L d c j z t : ℤ} {w q b : P41}
    (board : (n:ℤ)=2*L+1) (big : 4≤L) (ds : 0≤d ∧ d≤4) (fee : 1≤c+z)
    (capW : w.1≤t+j ∧ w.2≤t+j) (near : ¬modeWide38 L d w b)
    (hb : OnBoard n b) (hq : OnBoard n q) (gap : Apart w b)
    (pair : Pair38 n (2*L+d) (L+c+z) q b)
    (win : Surplus41 n H k 0 0 w q b) :
    28*L+10*d-8*c-10*t+2*z-10*(H:ℤ)-144≤10*(1+j+z+(k:ℤ)) := by
  obtain ⟨_,_,_,safe,_,bs,_,cap,_⟩ := pair
  unfold Cap38 at cap
  have mass : 2*L+d-4≤w.1+w.2 := by by_contra h; exact near (Or.inl (by omega))
  have bk : Edge n (L-c-z) b := by unfold Edge; omega
  have wk : Edge n (2*L+d-4-(t+j)) w := by unfold Edge; omega
  have neq : q≠b := by rintro rfl; simp [DefenseLine] at safe
  obtain ⟨J,Z,B,balance,packs,layers,travel⟩ :=
    surplusInterior41 (e:=depth41 n w) (g:=L-c-z) 7
      (by omega) (contactDistance41 near bk) (by omega) (edgeDepth41.mpr (le_refl _)) bk
      hb hq neq gap (centre_not_attacked safe) win
  have e := edgeDepth41.mp wk
  omega

theorem rootNeedsSurplus41 {n H k : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 4≤L)
    (short : 10*((k+1:ℕ):ℤ)<28*L-10*(H:ℤ)-144)
    (win : Win n (k+1) (0,0) (1,0) (orig38 L)) :
    ∃ (W Q B : P41) (d c _t : ℤ) (x : PairExitWide38 n L d c W Q B k),
      WMove n (0,0) (1,0) (orig38 L) W Q ∧ BMove n W Q (orig38 L) B ∧
      B≠Q ∧ ¬modeWide38 L d x.w x.b ∧ ¬Surplus41 n H x.k 0 0 x.w x.q x.b := by
  obtain ⟨W,Q,B,d,c,t,x,mv,rep,nc,ds,cs,cost,wc,stop⟩ := rootTrace41 board big win
  rcases stop with ⟨_,h⟩|⟨near,_,_,_⟩
  · omega
  · refine ⟨W,Q,B,d,c,t,x,mv,rep,nc,near,?_⟩
    intro plan
    have cap := rootLineCaps38 x.path
    have wcap : x.w.1≤t+(x.j:ℤ) ∧ x.w.2≤t+(x.j:ℤ) := by omega
    have net : 0≤d-c-t := by omega
    have h := surplusContact41 board big (by omega) (by omega) wcap near
      x.onB x.onQ x.gap x.pair plan
    have e := x.time
    omega

#check rootNeedsSurplus41
#print axioms surplusInterior41
#print axioms surplusContact41
#print axioms rootNeedsSurplus41
end OMA.S_oeis_a225551.SolLower41
