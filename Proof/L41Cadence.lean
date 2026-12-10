import L41Gap

namespace OMA.S_oeis_a225551.SolLower41
open KnightRun Shared SolLower1 SolLower4 SolLower38
open private apart41 replyApart41 edgeHop41 edgeMono41 face41 changed41 from L41Rebate
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-- White's conditional class. At the entry the flag is false.
A queen move makes one king step available, a king step consumes it.
This allows consecutive queen moves and excludes a leading king
or two consecutive kings in this contact phase. -/
def Cadence41 (n : ℕ) : ℕ → Bool → P41 → P41 → P41 → Prop
  | 0,_,_,_,_ => False
  | k+1,last,w,q,b => ∃ U Q, WMove n w q b U Q ∧ (Q=q → last=true) ∧
      (Attacked U Q b ∨ ∃ f, BMove n U Q b f) ∧
      ∀ f, BMove n U Q b f → f≠Q ∧ Cadence41 n k (decide (Q≠q)) U Q f

theorem cadenceWin41 {n k : ℕ} {last : Bool} {w q b : P41}
    (h : Cadence41 n k last w q b) : Win n k w q b := by
  induction k generalizing last w q b with
  | zero => exact False.elim h
  | succ k ih =>
    obtain ⟨U,Q,m,_,live,all⟩ := h
    exact ⟨U,Q,m,live,fun f r => ⟨(all _ r).1,ih (all _ r).2⟩⟩

private theorem nearest41 (n : ℕ) (p : P41) : ∃ a : Axis4, faceDist41 n a p=depth41 n p := by
  have eqs : p.1=depth41 n p ∨ p.2=depth41 n p ∨
      (n:ℤ)-1-p.1=depth41 n p ∨ (n:ℤ)-1-p.2=depth41 n p := by
    unfold depth41
    omega
  rcases eqs with x|y|i|j
  · exact ⟨.east,x⟩
  · exact ⟨.north,y⟩
  · exact ⟨.west,i⟩
  · exact ⟨.south,j⟩

private theorem edgeAt41 {n : ℕ} {e : ℤ} {p : P41}
    (a : Axis4) (h : Edge n e p) : e≤faceDist41 n a p := by
  cases a <;> simp [Edge,faceDist41,coreFrame,Frame4.identity,Frame4.transpose,
    Frame4.mirror,Frame4.chain,DeepArrival.FileMirror.rot] at h ⊢ <;> omega

def ReadyKing41 (n : ℕ) (m : ℤ) (w q b : P41) : Prop :=
  ∀ U, KAdj w U → U≠q → Apart U b →
    ∃ f, BMove n U q b f ∧ (f=q ∨ Edge n m f)

/-- The next single genuine black reply is fixed before the next
White choice. If physical depth is tight, choose a CURRENT closest
edge. W stays at least three squares farther from its rail. -/
theorem renewCadence41 {n : ℕ} {e g : ℤ} {j z : ℕ} {w Q b : P41}
    (setup : g-3≤e) (clock : j≤z) (fit : 2*g+2≤(n:ℤ))
    (wk : Edge n (e-(j:ℤ)) w) (notBlack : Q≠b) (sep : Apart w b)
    (live : 1≤g-(z:ℤ)-6) (deep : Edge n (g-(z:ℤ)-6) b) :
    ∃ f, BMove n w Q b f ∧ (f=Q ∨
      Edge n (g-((z+1:ℕ):ℤ)-6) f ∧ ReadyKing41 n (g-((z+1:ℕ):ℤ)-6) w Q f) := by
  let m : ℤ := g-(z:ℤ)-6
  have one : g-((z+1:ℕ):ℤ)-6=m-1 := by dsimp [m]; omega
  rw [one]
  by_cases stock : Edge n (m+1) b
  · obtain ⟨f,bm,cap|hold⟩ :=
      OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.resetTwo
        (n:=n) (m:=m-1) (q:=Q) (w:=w) (b:=b) 1
        (by dsimp [m];omega) (by dsimp [m];omega)
        (edgeMono41 stock (by omega)) notBlack sep
    · exact ⟨f,bm,Or.inl cap⟩
    · refine ⟨f,bm,Or.inr ⟨hold.1,?_⟩⟩
      intro U adj nq gap
      obtain ⟨h,reply,got⟩ := hold.2 U adj nq gap
      exact ⟨h,reply,got⟩
  · have floor : depth41 n b=m := by
      have yes := edgeDepth41.mp deep
      have no : ¬(m+1≤depth41 n b) := fun h => stock (edgeDepth41.mpr h)
      dsimp [m] at *
      omega
    obtain ⟨axis,hface⟩ := nearest41 n b
    have royal := edgeAt41 axis wk
    have space : faceDist41 n axis b+2+(1:ℤ)≤faceDist41 n axis w := by
      dsimp [m] at floor
      omega
    have room : 2*m+2≤(n:ℤ) := by dsimp [m];omega
    obtain ⟨f,r,cap|band⟩ := mount41 (r:=1) axis space deep (by simpa [m] using live) room notBlack
    · exact ⟨f,r,Or.inl cap⟩
    · refine ⟨f,r,Or.inr ⟨bufferedDepth41 band,?_⟩⟩
      intro U adj _ _
      obtain ⟨u,rep,tail⟩ := bufferKing41 (r:=0) band adj
      exact ⟨u,rep,Or.inr (bufferedDepth41 tail)⟩

/-- Each new queen can be charged only one unit of cumulative depth
until the cadence ends. The original six units cover every switch of
the nearest edge, not six units charged separately to each edge. -/
private theorem followCadence41 {n k j z : ℕ} {e g : ℤ} {last : Bool} {w q b : P41}
    (hn : 5≤n) (setup : g-3≤e) (fit : 2*g+2≤(n:ℤ))
    (credit : j+bit41 last≤z)
    (wk : Edge n (e-(j:ℤ)) w) (deep : Edge n (g-(z:ℤ)-6) b)
    (ob : OnBoard n b) (oq : OnBoard n q) (sep : Apart w b) (safe : ¬Attacked w q b)
    (next : last=true → ReadyKing41 n (g-(z:ℤ)-6) w q b)
    (win : Cadence41 n k last w q b) :
    e+g-7≤(j:ℤ)+z+k := by
  induction k generalizing j z last w q b with
  | zero => exact win.elim
  | succ k ih =>
    by_cases noDepth : g-(z:ℤ)-6≤0
    · have sh := face41 hn ob oq sep safe (cadenceWin41 win)
      have wd := edgeDepth41.mp wk
      omega
    obtain ⟨U,Q,m,pay,_,all⟩ := win
    rcases m with km|qm
    · have eq := km.1; subst Q
      have allow := pay rfl
      have kingRoom := next allow
      obtain ⟨f,rep,ans⟩ := kingRoom U km.2.2.1 km.2.2.2.1
        (apart41 km.2.2.2.2.1 km.2.2.2.2.2)
      obtain ⟨nc,tail⟩ := all f rep
      have ed : Edge n (e-((j+1:ℕ):ℤ)) U :=
        edgeMono41 (edgeHop41 wk km.2.2.1) (by omega)
      have bank : (j+1)+bit41 false≤z := by simpa [bit41,allow] using credit
      have bill := ih (j:=j+1) (z:=z) (last:=false) bank ed (ans.resolve_left nc)
        rep.1 oq (replyApart41 rep) (rep.2.2.2.2.resolve_left nc) (by simp)
        (by simpa using tail)
      omega
    · have eq := qm.1; subst U
      have jz : j≤z := by omega
      obtain ⟨f,rep,ans⟩ := renewCadence41 setup jz fit wk qm.2.2.2.1 sep (by omega) deep
      obtain ⟨nc,tail⟩ := all f rep
      obtain ⟨floor,can⟩ := ans.resolve_left nc
      have bank : j+bit41 true≤z+1 := by simp [bit41]; omega
      have bill := ih (j:=j) (z:=z+1) (last:=true) bank wk floor
        rep.1 qm.2.1 (replyApart41 rep) (rep.2.2.2.2.resolve_left nc) (fun _ => can)
        (by simpa [changed41 qm.2.2.2.2] using tail)
      omega

theorem cadenceInterior41 {n k : ℕ} {e g : ℤ} {w q b : P41}
    (hn : 5≤n) (setup : g-3≤e) (fit : 2*g+2≤(n:ℤ))
    (wk : Edge n e w) (deep : Edge n g b)
    (ob : OnBoard n b) (oq : OnBoard n q) (sep : Apart w b) (safe : ¬Attacked w q b)
    (win : Cadence41 n k false w q b) : e+g-7≤(k:ℤ) := by
  have h := followCadence41 (j:=0) (z:=0) hn setup fit (by decide)
    (by simpa using wk) (edgeMono41 deep (by omega)) ob oq sep safe (by simp) win
  simpa using h

private theorem contactDistance41 {n : ℕ} {L d g : ℤ} {w b : P41}
    (near : ¬modeWide38 L d w b) (deep : Edge n g b) :
    g-3≤depth41 n w := by
  have small : ¬Far38 w b := fun big => near (Or.inr big)
  apply edgeDepth41.mp
  simp [Edge,Far38] at small deep ⊢
  omega

/-- Apply the improved conditional slope to precisely the original
contact interface, without pretending all White continuations have
this cadence. The parameter t charges the first king's one-square lead. -/
theorem cadenceContact41 {n k : ℕ} {L d c j z t : ℤ} {w q b : P41}
    (board : (n:ℤ)=2*L+1) (big : 4≤L) (ds : 0≤d ∧ d≤4) (fee : 1≤c+z)
    (capW : w.1≤t+j ∧ w.2≤t+j) (near : ¬modeWide38 L d w b)
    (hb : OnBoard n b) (hq : OnBoard n q) (gap : Apart w b)
    (pair : Pair38 n (2*L+d) (L+c+z) q b)
    (win : Cadence41 n k false w q b) :
    3*L+d-c-t-10≤1+j+z+(k:ℤ) := by
  obtain ⟨_,_,_,safe,_,bs,_,cap,_⟩ := pair
  unfold Cap38 at cap
  have mass : 2*L+d-4≤w.1+w.2 := by by_contra h; exact near (Or.inl (by omega))
  have bk : Edge n (L-c-z) b := by unfold Edge; omega
  have wk : Edge n (2*L+d-4-(t+j)) w := by unfold Edge; omega
  have h := cadenceInterior41 (e:=depth41 n w) (g:=L-c-z)
    (by omega) (contactDistance41 near bk) (by omega) (edgeDepth41.mpr (le_refl _)) bk
    hb hq gap (centre_not_attacked safe) win
  have e := edgeDepth41.mp wk
  omega

/-- If a proposed early root mate exists, some actual contact selected
by the root defence cannot be won in the same clock with this cadence.
All first moves, including King first moves, occur in rootTrace41. -/
theorem rootNeedsCadenceExit41 {n k : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 4≤L)
    (short : ((k+1:ℕ):ℤ)<3*L-10)
    (win : Win n (k+1) (0,0) (1,0) (orig38 L)) :
    ∃ (W Q B : P41) (d c t : ℤ) (x : PairExitWide38 n L d c W Q B k),
      WMove n (0,0) (1,0) (orig38 L) W Q ∧ BMove n W Q (orig38 L) B ∧
      B≠Q ∧ ¬modeWide38 L d x.w x.b ∧ ¬Cadence41 n x.k false x.w x.q x.b := by
  obtain ⟨W,Q,B,d,c,t,x,mv,rep,nc,ds,cs,cost,wc,stop⟩ := rootTrace41 board big win
  rcases stop with ⟨_,h⟩|⟨near,_,_,_⟩
  · omega
  · refine ⟨W,Q,B,d,c,t,x,mv,rep,nc,near,?_⟩
    intro plan
    have cap := rootLineCaps38 x.path
    have wcap : x.w.1≤t+(x.j:ℤ) ∧ x.w.2≤t+(x.j:ℤ) := by omega
    have net : 0≤d-c-t := by omega
    have h := cadenceContact41 board big (by omega) (by omega) wcap near
      x.onB x.onQ x.gap x.pair plan
    have e := x.time
    omega

#print axioms rootNeedsCadenceExit41
#print axioms renewCadence41
#print axioms cadenceInterior41
#print axioms cadenceContact41
end OMA.S_oeis_a225551.SolLower41
