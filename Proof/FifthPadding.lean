import FifthWin

namespace OMA.S_oeis_a225551.NearWestFifth
open KnightRun SolUpper98 SolUpper110 SolUpper112 NearWestTrial
open EdgeBridge (atk near)
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000
set_option linter.unnecessarySeqFocus false

def paddingBytes5 : ByteArray := (include_str "padding-book.txt").toUTF8
def paddingLinks5 : ByteArray := (include_str "padding-links.txt").toUTF8
def paddingRows5 : Read110 := read110 paddingBytes5
def NPadding5 : ℕ := 3351

/-- The two last fields of the reused compact record are now
the required north/south padding. No board is clipped to that padding. -/
def padFits5 (r : Row110) : Prop :=
  1≤r.north ∧ 1≤r.west ∧
  -((r.north:ℤ))≤r.u.2 ∧ -((r.north:ℤ))≤r.v.2 ∧
  r.u.2≤(r.west:ℤ) ∧ r.v.2≤(r.west:ℤ)

instance (r : Row110) : Decidable (padFits5 r) := by unfold padFits5;infer_instance

def padPays5 (r t : Row110) (d : P) : Prop :=
  (t.north:ℤ)<=(r.north:ℤ)+d.2 ∧ (t.west:ℤ)+d.2≤(r.west:ℤ)

instance (r t : Row110) (d : P) : Decidable (padPays5 r t d) := by
  unfold padPays5
  infer_instance

def padAuditRows5 (D : Read110) (i : ℕ) : Bool :=
  let r := D i
  decide (padFits5 r) && (allows110 r.x 1 r).all fun d =>
    decide (padPays5 r (D (r.next (slot110 d))) d)

def padAudit5 : ℕ → Bool := padAuditRows5 paddingRows5

def padId5 (x : ℕ) (j : ℤ) (d f : P) : ℕ :=
  let r := ((((x-1)*3+(j+1).toNat)*81)+9*slot110 d+slot110 (minus110 f d))*3
  digit110 paddingLinks5 r + 64*digit110 paddingLinks5 (r+1) +
    4096*digit110 paddingLinks5 (r+2)

def padEntryRowsOK5 (D : Read110) (N i x : ℕ) (h j : ℤ) (d f : P) : Prop :=
  let r := D i
  dockOKNW D N i x h j d f ∧ (r.north:ℤ)-f.2≤6 ∧ (r.west:ℤ)+f.2≤18

instance (D : Read110) (N i x : ℕ) (h j : ℤ) (d f : P) :
    Decidable (padEntryRowsOK5 D N i x h j d f) := by
  unfold padEntryRowsOK5
  infer_instance

def padEntryRows5 (D : Read110) (N : ℕ) (lookup : ℕ → ℤ → P → P → ℕ)
    (x : ℕ) (h j : ℤ) (d : P) : Bool :=
  let ff := secondMenuNW x h j d
  !ff.isEmpty && ff.all (fun f => decide (padEntryRowsOK5 D N (lookup x j d f) x h j d f))

def padEntry5 (x : ℕ) (j : ℤ) (d : P) : Bool :=
  padEntryRows5 paddingRows5 NPadding5 padId5 x 5 j d

def padPackCheck5 : Bool :=
  decide (paddingBytes5.size=44*NPadding5 ∧ paddingLinks5.size=3*2187) &&
  (List.range NPadding5).all (tailCheckNW paddingRows5 NPadding5) &&
  (List.range NPadding5).all padAudit5 &&
  ((List.range 9).map (·+1)).all (fun x =>
    ([-1,0,1] : List ℤ).all fun j => first112.all (padEntry5 x j))

/-- The finite tables check every permitted move and edge quantitatively;
the padding argument after this check is symbolic. -/
theorem padPacked5 : padPackCheck5=true := by native_decide

theorem padRowsVerified5 {i : ℕ} (idx : i<NPadding5) :
    tailCheckNW paddingRows5 NPadding5 i=true ∧ padAudit5 i=true := by
  have p := padPacked5
  simp only [padPackCheck5,Bool.and_eq_true] at p
  exact ⟨List.all_eq_true.mp p.1.1.2 i (List.mem_range.mpr idx),
         List.all_eq_true.mp p.1.2 i (List.mem_range.mpr idx)⟩

theorem padEntryVerified5 {x : ℕ} (hx : 1≤x ∧ x≤9) {j : ℤ} (hj : |j|≤1)
    {d : P} (hd : d∈first112) : padEntry5 x j d=true := by
  have p := padPacked5
  simp only [padPackCheck5,Bool.and_eq_true] at p
  have a : x∈(List.range 9).map (·+1) := by
    exact List.mem_map.mpr ⟨x-1,List.mem_range.mpr (by omega),by omega⟩
  have b : j∈([-1,0,1] : List ℤ) := by simp [abs_le] at hj; simp; omega
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp p.2 x a) j b) d hd

/-- Each successor's true y is shifted, and the two stored padding
bounds pay its exact drift rather than the maximum rank in every direction. -/
theorem padTailSound5 (D : Read110) (N : ℕ)
    (pack : ∀ l<N, tailCheckNW D N l=true ∧ padAuditRows5 D l=true)
    (n : ℕ) (large : 21≤n) :
    ∀ k : ℕ, ∀ {i : ℕ} {y : ℤ}, i<N → (D i).rank=k →
      ((D i).north:ℤ)≤y → y+((D i).west:ℤ)<n →
      Win n k (shift110 (D i).x y (D i).w)
        (shift110 (D i).x y (D i).q) ((D i).x,y) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i y idx rk lower upper
    obtain ⟨geom,pad⟩ := pack i idx
    simp only [tailCheckNW,Bool.and_eq_true,decide_eq_true_eq] at geom
    simp only [padAuditRows5,Bool.and_eq_true,decide_eq_true_eq] at pad
    let r := D i
    change r.rank=k at rk
    change (r.north:ℤ)≤y at lower
    change y+(r.west:ℤ)<n at upper
    change Win n k (shift110 r.x y r.w) (shift110 r.x y r.q) (r.x,y)
    rcases geom with ⟨⟨⟨⟨⟨⟨good,move⟩,bu⟩,bv⟩,floor⟩,live⟩,children⟩
    obtain ⟨fits,paid⟩ := pad
    obtain ⟨nt,st,un0,vn0,us0,vs0⟩ := fits
    have pos : 0<k := by dsimp [r] at *;omega
    have U : OnBoard n (shift110 r.x y r.u) := by
      have h := of_decide_eq_true bu
      simp [OnBoard,shift110]
      dsimp [r] at *;omega
    have V : OnBoard n (shift110 r.x y r.v) := by
      have h := of_decide_eq_true bv
      simp [OnBoard,shift110]
      dsimp [r] at *;omega
    have menu (d : P) : d∈allows110 r.x 1 r ↔
        BMove n (shift110 r.x y r.u) (shift110 r.x y r.v)
          (shift110 r.x y zero110) (shift110 r.x y d) :=
      verticalMenu (by simp [zero110]) (by simp [zero110];dsimp [r] at *;omega)
        (by simp [zero110];dsimp [r] at *;omega)
    cases k with
    | zero => omega
    | succ k =>
      have start : shift110 r.x y zero110=((r.x:ℤ),y) := by simp [shift110,zero110]
      rw [←start]
      refine ⟨_,_,whiteShift110 U V move,?_,?_⟩
      · simp only [live110,Bool.or_eq_true,Bool.not_eq_true'] at live
        rcases live with check|nonempty
        · exact Or.inl (attackShift110.mp check)
        · obtain ⟨z,mem⟩ := List.exists_mem_of_ne_nil _ (by simpa using nonempty)
          exact Or.inr ⟨shift110 r.x y z,(menu z).1 mem⟩
      · intro d0 hm
        obtain ⟨d,rfl⟩ := unshift110 r.x y d0
        have m := (menu d).2 hm
        have e := List.all_eq_true.mp children d m
        have q0 := of_decide_eq_true (List.all_eq_true.mp paid d m)
        simp only [tailEdgeNW,matches110,Bool.and_eq_true,decide_eq_true_eq] at e
        obtain ⟨⟨pass,nc,ww,qq⟩,xx,cash⟩ := e
        let l := r.next (slot110 d)
        change l<N at pass
        change (D l).w=minus110 r.u d at ww
        change (D l).q=minus110 r.v d at qq
        change ((D l).x:ℤ)=(r.x:ℤ)+d.1 at xx
        change (D l).rank<r.rank at cash
        change padPays5 r (D l) d at q0
        obtain ⟨north0,south0⟩ := q0
        refine ⟨fun eq=>nc (shiftInj110.mp eq),?_⟩
        have a := ih (D l).rank (by omega) pass rfl (y:=y+d.2)
          (by omega) (by omega)
        rw [xx,ww,qq,linkShift110,linkShift110] at a
        have B : (r.x+d.1,y+d.2)=shift110 r.x y d := rfl
        rw [B] at a
        exact liftBudget a (by omega)

theorem paddingCurtain5 (D : Read110) (N : ℕ) (lookup : ℕ → ℤ → P → P → ℕ)
    (pack : ∀ i<N, tailCheckNW D N i=true ∧ padAuditRows5 D i=true)
    {n x : ℕ} (large : 21≤n) (hx : 1≤x ∧ x≤9)
    {y c h j : ℤ} (far : 8≤c) (gh : 3≤h) (gj : |j|≤1) (col : (x:ℤ)+c<n)
    (low : 6≤y) (high : y+18<n)
    (entry : ∀ d∈first112, padEntryRows5 D N lookup x h j d=true) :
    Win n (2*x+7) (shift110 x y (j,h+1)) (shift110 x y (c,h)) (shift110 x y zero110) := by
  let k := 2*x+5
  have clk : 2*x+7=k+1+1 := by rfl
  have menu1 (d : P) := firstMenuNW (n:=n) (x:=x) (y:=y) (c:=c) (h:=h) (j:=j)
    (by omega) (by omega) gh far (by omega) d
  rw [clk]
  refine ⟨_,_,slideDownNW (by omega) (by omega) far gh gj col (by omega),?_,?_⟩
  · exact Or.inr ⟨shift110 x y (-1,0),(menu1 (-1,0)).2 (by decide)⟩
  · intro d0 hm
    obtain ⟨d,rfl⟩ := unshift110 x y d0
    have dm := (menu1 d).1 hm
    have db := firstBoundsNW dm
    have nc : d≠(c,-1) := by
      intro eq
      rw [eq] at db
      change -1≤c ∧ c≤1 ∧ 0≤(-1:ℤ) ∧ (-1:ℤ)≤1 at db
      omega
    refine ⟨fun eq=>nc (shiftInj110.mp eq),?_⟩
    have menu2 (f : P) : f∈secondMenuNW x h j d ↔
        BMove n (shift110 x y (j,h+1)) (shift110 x y (settle112 d))
          (shift110 x y d) (shift110 x y f) :=
      verticalMenu (by omega) (by omega) (by omega)
    have check := entry d dm
    simp only [padEntryRows5,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,decide_eq_true_eq] at check
    obtain ⟨live,kids⟩ := check
    refine ⟨_,_,slideAcrossNW (by omega) (by omega) gh far col (by omega) dm,?_,?_⟩
    · obtain ⟨u,mem⟩ := List.exists_mem_of_ne_nil _ (by simpa using live)
      exact Or.inr ⟨shift110 x y u,(menu2 u).1 mem⟩
    · intro f0 fm
      obtain ⟨f,rfl⟩ := unshift110 x y f0
      have fp := (menu2 f).2 fm
      let i := lookup x j d f
      have hp : padEntryRowsOK5 D N i x h j d f := kids f fp
      obtain ⟨⟨idx,nc0,x0,w0,q0,bill⟩,one,two⟩ := hp
      change i<N at idx
      change ((D i).north:ℤ)-f.2≤6 at one
      change ((D i).west:ℤ)+f.2≤18 at two
      change ((D i).x:ℤ)=(x:ℤ)+f.1 at x0
      change (D i).w=minus110 (j,h+1) f at w0
      change (D i).q=minus110 (settle112 d) f at q0
      change ((D i).rank:ℤ)≤2*(x:ℤ)+5 at bill
      refine ⟨fun eq=>nc0 (shiftInj110.mp eq),?_⟩
      have a := padTailSound5 D N pack n large (D i).rank (i:=i) (y:=y+f.2) idx rfl
        (by omega) (by omega)
      rw [x0,w0,q0,linkShift110,linkShift110] at a
      have B : ((x:ℤ)+f.1,y+f.2)=shift110 x y f := rfl
      rw [B] at a
      exact liftBudget a (by dsimp [k] <;> omega)

/-- The optimized near-west fifth-row certificate is valid from
31x31 upward, not just 75x75. It does not relax the wider-axis proofs. -/
theorem fifthNearWest31 {s x : ℕ} (size : 14≤s) (hx : 1≤x ∧ x≤9)
    {i : ℤ} (lag : |i-(x:ℤ)|≤1) :
    Win (2*s+3) (2*x+7) (i,(s:ℤ)+1) ((s:ℤ)+3,s) (x,(s:ℤ)-5) := by
  let y : ℤ := (s:ℤ)-5
  let j : ℤ := i-x
  let c : ℤ := (s:ℤ)+3-x
  have h := paddingCurtain5 paddingRows5 NPadding5 padId5
     (fun i hi => padRowsVerified5 (i:=i) hi) (n:=2*s+3) (x:=x) (y:=y) (c:=c) (h:=5) (j:=j)
     (by omega) hx (by dsimp [c];omega) (by decide) lag (by dsimp [c];omega)
     (by dsimp [y];omega) (by dsimp [y];omega) (fun _ hd => padEntryVerified5 hx lag hd)
  convert h using 1 <;> (try simp [shift110,zero110,Prod.ext_iff,y,j,c]) <;> omega

theorem fifthBoard9831 {t : ℕ} (size : 16≤t) {i x : ℤ}
    (hx : 1≤x ∧ x≤9) (lag : |i-x|≤1) :
    Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,(t:ℤ)-7) := by
  have xo : (x.toNat:ℤ)=x := by omega
  have tt : 2≤t := by omega
  have a := fifthNearWest31 (s:=t-2) (x:=x.toNat) (by omega)
    (by omega) (by simpa only [xo] using lag)
  have h := liftBudget a (l:=2*(t-2)) (by omega)
  convert h using 1 <;> (try simp [board98, xo, Prod.ext_iff, Nat.cast_sub tt]) <;> omega

#print axioms padPacked5
#print axioms padTailSound5
#print axioms fifthNearWest31
end OMA.S_oeis_a225551.NearWestFifth
