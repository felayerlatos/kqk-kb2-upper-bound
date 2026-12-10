import FifthPadding
import SmallAxis5
import U112Use

namespace OMA.S_oeis_a225551.NearWestFifth
open KnightRun SolUpper110 SolUpper111 SolUpper112 NearWestTrial
open EdgeBridge (After)
set_option maxHeartbeats 16000000
set_option linter.unnecessarySeqFocus false

/-- Padding after allowing a third square of relative Black travel.
Both true axes are still available to the old certified receivers. -/
def roomWide5 (n : ℕ) (x y : ℤ) : Prop :=
  31≤n ∧ 10≤x ∧ 9≤y ∧ x+11≤n ∧ y+11≤n

theorem boardRoomWide5 {n : ℕ} {x y : ℤ} {p : P} (h : roomWide5 n x y)
    (q : box112 6 p) : OnBoard n (shift110 x y p) := by
  simp only [roomWide5,box112] at h q
  simp only [OnBoard,shift110]
  omega

theorem menuRealWide5 {n : ℕ} {x y : ℤ} {w q b f : P} (space : roomWide5 n x y)
    (bx : box112 3 b) :
    f∈localMenu112 w q b ↔ BMove n (shift110 x y w) (shift110 x y q)
      (shift110 x y b) (shift110 x y f) := by
  simp only [roomWide5,box112] at space bx
  rw [←blackShift110 (by omega)]
  exact menuSat110 (by omega)

theorem afterWide5 {n k : ℕ} {x y : ℤ} {w q b : P} (space : roomWide5 n x y)
    (small : box112 3 b) (live : (localMenu112 w q b)≠[])
    (kids : ∀ f∈localMenu112 w q b, f≠q ∧
      Win n k (shift110 x y w) (shift110 x y q) (shift110 x y f)) :
    EdgeBridge.After n k (shift110 x y w) (shift110 x y q) (shift110 x y b) := by
  have menu (f : P) := menuRealWide5 (w:=w) (q:=q) (f:=f) space small
  refine ⟨?_,?_⟩
  · obtain ⟨f,mem⟩ := List.exists_mem_of_ne_nil _ live
    exact Or.inr ⟨shift110 x y f,(menu f).1 mem⟩
  · intro z mv
    obtain ⟨f,rfl⟩ := unshift110 x y z
    obtain ⟨nc,v⟩ := kids f ((menu f).2 mv)
    exact ⟨fun eq=>nc (shiftInj110.mp eq),v⟩

def leafOKWide5 (Cn Cw : ℤ) (w q b : P) (a : Axis112) (id : ℕ) : Prop :=
  let r := (axisRows111 id).r
  id<NAxis111 ∧ box112 3 b ∧ -2≤b.2 ∧ r.w=orient112 a (minus110 w b) ∧
  r.q=orient112 a (minus110 q b) ∧
  debit112 a b+(r.rank:ℤ)≤select112 a Cn Cw+6

instance (Cn Cw : ℤ) (w q b : P) (a : Axis112) (id : ℕ) :
    Decidable (leafOKWide5 Cn Cw w q b a id) := by unfold leafOKWide5;infer_instance

theorem leafWide5 {Cn Cw : ℤ} {w q b : P} {a : Axis112} {id n k : ℕ} {x y : ℤ}
    (ok : leafOKWide5 Cn Cw w q b a id) (space : roomWide5 n x y) (cap : k≤n-3)
    (Cn0 : 2*y+Cn≤(k:ℤ)) (Cw0 : 2*x+Cw≤(k:ℤ)) :
    Win n k (shift110 x y w) (shift110 x y q) (shift110 x y b) := by
  obtain ⟨idx,fit,depth,ww,qq,cash⟩ := ok
  have h := space.1
  simp only [roomWide5,box112] at space fit
  have fx : 7≤x+b.1 ∧ x+b.1≤(n:ℤ)-8 := by omega
  have fy : 7≤y+b.2 ∧ y+b.2≤(n:ℤ)-8 := by omega
  cases a with
  | north =>
    simp only [debit112,select112,orient112] at cash ww qq
    have w0 := axisWinSmall5 h k (i:=id) (x:=x+b.1) (y:=y+b.2) idx cap fx.1 fx.2 fy.1 (by omega)
    rw [ww,qq,linkShift110,linkShift110] at w0
    exact w0
  | west =>
    simp only [debit112,select112,orient112,Prod.swap] at cash ww qq
    have w0 := axisWinSmall5 h k (i:=id) (x:=y+b.2) (y:=x+b.1) idx cap fy.1 fy.2 fx.1 (by omega)
    rw [ww,qq] at w0
    have a := swapWin w0
    convert a using 1 <;> simp [shift110,minus110,Prod.swap]

def auditWide5 : (d : ℕ) → ℤ → ℤ → P → P → P → Plan112 d → Bool
  | 0, Cn, Cw, w, q, b, .land a id => decide (leafOKWide5 Cn Cw w q b a id)
  | _d+1, Cn, Cw, w, q, b, .land a id => decide (leafOKWide5 Cn Cw w q b a id)
  | d+1, Cn, Cw, w, q, b, .step u v cs =>
      decide (box112 3 b ∧ box112 6 u ∧ box112 6 v) && geomWhite110 w q b u v &&
      checkMenu112 u v b (fun f => auditWide5 d (Cn-1) (Cw-1) u v f (cs f))

theorem soundWide5 (d : ℕ) :
    ∀ {n k : ℕ} {x y Cn Cw : ℤ} {w q b : P} {plan : Plan112 d},
      roomWide5 n x y → d≤k → k≤n-3 → 2*y+Cn≤(k:ℤ) → 2*x+Cw≤(k:ℤ) →
      auditWide5 d Cn Cw w q b plan=true →
      Win n k (shift110 x y w) (shift110 x y q) (shift110 x y b) := by
  induction d with
  | zero =>
    intro n k x y Cn Cw w q b plan space enough cap nr wr a
    cases plan with
    | land axis idx => exact leafWide5 (of_decide_eq_true a) space cap nr wr
  | succ d ih =>
    intro n k x y Cn Cw w q b plan space enough cap nr wr a
    cases plan with
    | land axis idx => exact leafWide5 (of_decide_eq_true a) space cap nr wr
    | step u v cs =>
      cases k with
      | zero => omega
      | succ k =>
        simp only [auditWide5,Bool.and_eq_true,decide_eq_true_eq] at a
        obtain ⟨⟨⟨small,fu,fv⟩,move⟩,rest⟩ := a
        obtain ⟨live,kids⟩ := unpackMenu112 rest
        refine ⟨_,_,whiteShift110 (boardRoomWide5 space fu) (boardRoomWide5 space fv) move,
          afterWide5 space small live ?_⟩
        intro f fm
        obtain ⟨nc,checked⟩ := kids f fm
        exact ⟨nc,ih space (by omega) (by omega) (by omega) (by omega) checked⟩

theorem externalWide5 {d n k : ℕ} {x y Cn Cw : ℤ} {w q b u v : P}
    {rs : P → Plan112 d}
    (space : roomWide5 n x y) (small : box112 3 b) (d0 : d≤k) (cap : k≤n-3)
    (nr : 2*y+Cn≤(k:ℤ)) (we : 2*x+Cw≤(k:ℤ))
    (play : WMove n (shift110 x y w) (shift110 x y q) (shift110 x y b)
      (shift110 x y u) (shift110 x y v))
    (after : checkMenu112 u v b (fun f => auditWide5 d Cn Cw u v f (rs f))=true) :
    Win n (k+1) (shift110 x y w) (shift110 x y q) (shift110 x y b) := by
  obtain ⟨live,kids⟩ := unpackMenu112 after
  refine ⟨_,_,play,afterWide5 space small live ?_⟩
  intro f fm
  obtain ⟨nc,ok⟩ := kids f fm
  exact ⟨nc,soundWide5 d space d0 cap nr we ok⟩

/-- Reuse the two exterior slides, but let the finite bridge
accept actual third-square retreats. No fictitious rim is introduced. -/
theorem curtainWide5 {n k : ℕ} {x y c j : ℤ} (space : roomWide5 n x y)
    (lag : |j|≤1) (far : 8≤c) (col : x+c<n)
    (cap : k≤n-1) (north : 2*y+10≤(k:ℤ)) (west : 2*x+12≤(k:ℤ))
    (rs : P→P→Plan112 1)
    (checked : ∀ d∈first112,
      checkMenu112 (j,6) (settle112 d) d
        (fun f => auditWide5 1 8 10 (j,6) (settle112 d) f (rs d f))=true) :
    Win n k (shift110 x y (j,6)) (shift110 x y (c,5)) (shift110 x y zero110) := by
  let m := k-2
  have geo := space
  simp only [roomWide5] at geo
  have k0 : k=m+1+1 := by dsimp [m];omega
  have first (d : P) := firstMenuNW (n:=n) (x:=x) (y:=y) (c:=c) (h:=5) (j:=j)
    (by omega) (by omega) (by decide) far (by omega) d
  rw [k0]
  refine ⟨_,_,slideDownNW (by omega) (by omega) far (by decide) lag col (by omega),?_,?_⟩
  · exact Or.inr ⟨shift110 x y (-1,0),(first (-1,0)).2 (by decide)⟩
  · intro z valid
    obtain ⟨d,rfl⟩ := unshift110 x y z
    have use := (first d).1 valid
    have bounds := firstBoundsNW use
    have box : box112 3 d := by simp [box112];omega
    have nc : d≠(c,-1) := by
      intro h
      rw [h] at bounds
      change -1≤c ∧ c≤1 ∧ 0≤(-1:ℤ) ∧ (-1:ℤ)≤1 at bounds
      omega
    refine ⟨fun e=>nc (shiftInj110.mp e),?_⟩
    exact externalWide5 (d:=1) (k:=m) space box
      (by dsimp [m];omega) (by dsimp [m];omega)
      (by dsimp [m];omega) (by dsimp [m];omega)
      (slideAcrossNW (by omega) (by omega) (by decide) far col (by omega) use)
      (checked d use)

#print axioms menuRealWide5
#print axioms soundWide5
#print axioms curtainWide5
end OMA.S_oeis_a225551.NearWestFifth
