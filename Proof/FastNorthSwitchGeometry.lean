import FastNorthGeometry
import WideWestMarch

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper98 SolUpper100 SolUpper105 SolUpper110 SolUpper112 NearWestFifth
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 28000000
set_option maxRecDepth 16000

def ApplyDeep : Prop :=
    ∀ {n k : ℕ} {x y j g p c : ℤ}, modRoom n 8 x y →
    (5≤g ∧ g≤8) → (-4≤j ∧ j≤4) → (-3≤p ∧ p≤-1) → 1≤c → c≠-p → (g=8 → p=-1) →
    8≤k → k≤n-3 → 2*(y+g)-2≤(k:ℤ) →
    Win n k (shift110 x y (j,g)) (shift110 x y (c,p)) (shift110 x y zero110)

/-- When the pure north strategy runs out of wall margin, move the
queen file to two east of the actual black king and keep its rank.
The very next state qualifies for the true-west proof with one smaller
nominal starting file; no time is gained in dispatch. -/
theorem fastWestSwitchGeom {n k : ℕ} {s y : ℤ} (board : (n:ℤ)=2*s+3)
    (size : 36≤s) {w q b : P} (wideY : b.1+13≤y)
    (wo : OnBoard n w) (qo : OnBoard n q) (bo : OnBoard n b) (st : stripNW q b)
    (qY : q.2=y-1) (qX : q.1=s+3) (bx : b.1≤15)
    (dx : |w.1-b.1|≤2) (dy : 6≤w.2-b.2) (wy : y+7≤w.2) (upper : w.2≤s+1)
    (clock : (s+w.2-2).toNat=k) :
    Win n k w q b := by
  let v : P := (b.1+2,q.2)
  have lo := bo.1
  have xr := bo.2.1
  have by0 := bo.2.2.1
  have qr := qo.2.1
  have qlo := qo.2.2.1
  have qhi := qo.2.2.2
  have V : OnBoard n v := by simp [OnBoard,v];omega
  have S := st
  simp only [stripNW] at S
  have left : b.1<v.1 := by dsimp [v];omega
  have below : v.2<b.2 := by dsimp [v];omega
  have safe : ¬KAdj b v := by simp [v,KAdj,abs_le]
  have move : WMove n w q b w v := by
    right
    refine ⟨rfl,V,?_,?_,(-1,0),by decide,(q.1-(b.1+2)).toNat,by omega,?_,?_⟩
    · simp [v,Prod.ext_iff] <;> omega
    · simp [v,Prod.ext_iff] <;> omega
    · simp [v,Prod.ext_iff] <;> omega
    · intro Z zl zr
      simp [v,Prod.ext_iff] <;> omega
  have active := stripLiveNW (w:=w) bo V left below (by omega) (by omega)
  cases k with
  | zero => omega
  | succ k =>
    refine ⟨w,v,move,Or.inr active,?_⟩
    intro f fm
    obtain ⟨no,step⟩ := stripBlackNW left below (by omega) safe fm
    have close := fm.2.1
    simp only [KAdj,abs_le] at close
    have near := abs_le.mp dx
    have lag : |w.1-f.1|≤3 := by simp only [abs_le];omega
    exact ⟨no,wideWestMarch (y:=y) (x0:=b.1-1) board size (by omega) (by omega) V (by dsimp [v];exact qY)
      (by dsimp [v];omega) k wo fm.1 step lag (by omega) (by omega) upper (by omega)⟩

theorem pressTwoGeom {i x : ℤ} (hx : |i-x|≤2) :
    |i-pressFile100 i x|≤1 ∧ min i x≤pressFile100 i x ∧
    pressFile100 i x≤max i x ∧ |pressFile100 i x-x|≤1 := by
  simp only [abs_le] at hx ⊢
  simp [pressFile100,min_def,max_def]
  repeat split
  all_goals omega

/-- Every white king step returns one unit of north slack relative
to twice the king gap: k−2*b.y−2*(w.y−b.y)=k−2*w.y.
It is valid against every drift, not only the diagonally retreating reply. -/
theorem fastDeepWalkSwitchWith (dock : FastDock) (applyNorth : ApplyDeep) {n : ℕ} {s y : ℤ} (board : (n:ℤ)=2*s+3)
    (size : 36≤s) (ym : 27≤y) (roomLow : 28≤y ∨ s-y≤9)
    {q : P} (qo : OnBoard n q) (qY : q.2=y-1) (qX : q.1=s+3) :
    ∀ k : ℕ, ∀ {w b : P}, OnBoard n w → OnBoard n b → stripNW q b →
      |w.1-b.1|≤2 → 6≤w.2-b.2 → (8≤w.2-b.2 ∨ w.2≤s) →
      y+7≤w.2 → w.2≤s+1 → w.2+b.2≤s+y+2 →
      (s+w.2-2).toNat=k → Win n k w q b := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro w b wo bo strip dx dy start front upper sum clock
    have strip0 := strip
    simp only [stripNW] at strip0
    by_cases small : w.2-b.2≤7
    · have wLe : w.2≤s := by omega
      let j := w.1-b.1
      let g := w.2-b.2
      let c := q.1-b.1
      let e := q.2-b.2
      by_cases west : b.1≤15 ∧ b.1+13≤y
      · exact fastWestSwitchGeom board size west.2 wo qo bo strip qY qX west.1 dx dy front upper clock
      by_cases seam : b.1=15
      · have h9 : s-y≤9 := by omega
        have close : -3≤e := by dsimp [e];omega
        have rm : modRoom n 8 b.1 b.2 := by simp [modRoom];omega
        have a := applyNorth (k:=k) (j:=j) (g:=g) (c:=c) (p:=e) rm
          (by dsimp [g];omega) (by dsimp [j];simp only [abs_le] at dx;omega)
          ⟨close,by dsimp [e];omega⟩ (by dsimp [c];omega)
          (by dsimp [c,e];omega) (by dsimp [g];omega) (by omega) (by omega) (by dsimp [g];omega)
        simpa [j,g,c,e,shift110,zero110,Prod.ext_iff] using a
      · have R : modRoom n 9 b.1 b.2 := by simp [modRoom];omega
        have a := dock (k:=k) (j:=j) (g:=g) (c:=c) (e:=e) R
          (by dsimp [j];omega) ⟨dy,small⟩
          (by dsimp [c];omega) (by dsimp [e];omega) (by dsimp [c,e];omega)
          (by dsimp [c];have := qo.2.1;omega) (by omega) (by omega)
          (by dsimp [g];omega) (by dsimp [g,e];omega)
        simpa [j,g,c,e,shift110,zero110,Prod.ext_iff] using a
    · let u : P := (pressFile100 w.1 b.1,w.2-1)
      have dc := pressTwoGeom dx
      have lo : 0≤min w.1 b.1 := le_min wo.1 bo.1
      have hi : max w.1 b.1<(n:ℤ) := max_lt wo.2.1 bo.2.1
      have U : OnBoard n u := by
        simp only [u,OnBoard,Prod.fst,Prod.snd]
        omega
      have move : WMove n w q b u q := by
        left
        simp [u,U,KAdj,abs_le,Prod.ext_iff]
        simp only [abs_le] at dc
        omega
      have go := stripLiveNW (w:=u) bo qo strip0.1 strip0.2.1 (by omega) (by dsimp [u];omega)
      cases k with
      | zero => omega
      | succ k =>
        refine ⟨u,q,move,Or.inr go,?_⟩
        intro f fm
        obtain ⟨nc,st⟩ := stripBlackNW strip0.1 strip0.2.1 (by dsimp [u];omega)
          (stripNotAdjNW strip) fm
        have near := fm.2.1
        simp only [KAdj,abs_le] at near
        have ck : (s+u.2-2).toNat=k := by dsimp [u];omega
        refine ⟨nc,ih k (by omega) U fm.1 st ?_ ?_ (Or.inr (by dsimp [u];omega)) ?_ ?_ ?_ ck⟩
        · simp [u,abs_le];simp only [abs_le] at dc;omega
        · dsimp [u];omega
        · dsimp [u];omega
        · dsimp [u];omega
        · dsimp [u];omega


theorem fastDeepCutSwitchWith (dock : FastDock) (applyNorth : ApplyDeep) {n : ℕ} {s x y j : ℤ} (board : (n:ℤ)=2*s+3)
    (size : 36≤s) (ym : 27≤y) (roomLow : 28≤y ∨ s-y≤9) (depth : 8≤s-y)
    (east : 1≤x) (west : x≤s+1) (lag : |j|≤1)
    (wo : OnBoard n (x+j,s+1)) :
    Win n (2*s).toNat (x+j,s+1) (s+3,s) (x,y) := by
  let h := s-y
  let c := s+3-x
  let w := shift110 x y (j,h+1)
  let q := shift110 x y (c,-1)
  let B := shift110 x y zero110
  let K := (2*s-1).toNat
  have W : (x+j,s+1)=w := by simp [w,h,shift110,Prod.ext_iff] <;> omega
  have wy : w.2=s+1 := by simp [w,h,shift110];omega
  have C : (s+3,s)=shift110 x y (c,h) := by simp [c,h,shift110,Prod.ext_iff] <;> omega
  have b0 : (x,y)=B := by simp [B,shift110,zero110]
  have WO : OnBoard n w := by rwa [←W]
  have QO : OnBoard n q := by simp [q,OnBoard,shift110,c];omega
  have BO : OnBoard n B := by simp [B,OnBoard,shift110,zero110];omega
  have yl : q.2=y-1 := rfl
  have xl : q.1=s+3 := by simp [q,shift110,c] <;> omega
  have far : 2≤c := by dsimp [c];omega
  have ql : B.1<q.1 := by simp [B,q,shift110,zero110];omega
  have qa : q.2<B.2 := by simp [B,q,shift110,zero110]
  have nc : ¬KAdj B q := by simp [B,q,shift110,zero110,KAdj,abs_le];omega
  have g : B.2+3≤w.2 := by simp [B,shift110,zero110,wy] <;> omega
  have active := stripLiveNW (w:=w) BO QO ql qa (by simp [B,shift110,zero110];omega) g
  have tick : (2*s).toNat=K+1 := by dsimp [K];omega
  rw [W,C,b0,tick]
  refine ⟨w,q,wideDrop (by omega) (by omega) far (by dsimp [h];omega) lag
    (by dsimp [c];omega) (by omega),Or.inr active,?_⟩
  intro f fb
  obtain ⟨no,st⟩ := stripBlackNW ql qa (by omega) nc fb
  have near := fb.2.1
  simp only [B,KAdj,abs_le,shift110,zero110,Prod.fst,Prod.snd] at near
  have lag0 := abs_le.mp lag
  refine ⟨no,fastDeepWalkSwitchWith dock applyNorth board size ym roomLow QO yl xl K WO fb.1 st ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · simp [w,shift110,abs_le];omega
  · omega
  · exact Or.inl (by omega)
  · omega
  · omega
  · omega
  · dsimp [K];omega


def interiorSwitchSkipGeom (t : ℕ) (_ x y : ℤ) : Prop :=
  27≤y ∧ (28≤y ∨ (t:ℤ)-2-y≤9) ∧ 8≤(t:ℤ)-2-y ∧ 1≤x ∧ x≤(t:ℤ)-1

theorem interiorSwitchBoardWith (dock : FastDock) (applyNorth : ApplyDeep) {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (use : interiorSwitchSkipGeom t i x y) (wo : OnBoard (board98 t) (i,(t:ℤ)-1))
    (lag : |i-x|≤1) :
    Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,y) := by
  let s : ℤ := (t:ℤ)-2
  obtain ⟨ym,lower,dep,west,east⟩ := use
  have W : OnBoard (board98 t) (x+(i-x),s+1) := by
    have q : (x+(i-x),s+1)=(i,(t:ℤ)-1) := by simp [s,Prod.ext_iff];omega
    rwa [q]
  have v := fastDeepCutSwitchWith dock applyNorth (n:=board98 t) (s:=s)
    (by simp [s,board98];omega) (by dsimp [s];omega) ym (by dsimp [s];omega) dep west
    (by dsimp [s];omega) lag W
  convert v using 1 <;> simp [s,Prod.ext_iff] <;> omega

#print axioms fastWestSwitchGeom
#print axioms fastDeepCutSwitchWith
#print axioms interiorSwitchBoardWith
end OMA.S_oeis_a225551.NearWestTrial
