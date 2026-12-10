import SixthWideOuter
import RightSevenBook

namespace OMA.S_oeis_a225551.SixthRecovery
open KnightRun SolUpper98 SolUpper100 SolUpper109 SolUpper110 NearWestTrial NearWestRecovery
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 38000000
set_option maxRecDepth 16000

theorem wideFiveShortBandWestSwitch {n k : ℕ} {s y : ℤ} (board : (n:ℤ)=2*s+3)
    (size : 36≤s) {w q b : P} (wideY : b.1+13≤y)
    (wo : OnBoard n w) (qo : OnBoard n q) (bo : OnBoard n b) (st : stripNW q b)
    (qY : q.2=y-1) (qX : q.1=s+5) (bx : b.1≤15)
    (dx : |w.1-b.1|≤2) (dy : 6≤w.2-b.2) (wy : y+4≤w.2) (upper : w.2≤s+1)
    (clock : (s+w.2-3).toNat=k) :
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
    exact ⟨no,rightWestMarch (y:=y) (x0:=b.1-1) board size (by omega) (by omega) V (by dsimp [v];exact qY)
      (by dsimp [v];omega) k wo fm.1 step lag (by omega) (by omega) upper (by omega)⟩

theorem wideFiveWalkBand {n : ℕ} {s y0 x0 : ℤ} {q : P}
    (board : (n:ℤ)=2*s+3) (size : 36≤s)
    (h : 7≤s-y0 ∧ s-y0≤11) (x0low : 12≤x0)
    (qY : q.2=y0-1 ∨ q.2=y0-2 ∧ x0=s+3)
    (Q : OnBoard n q) (qx : q.1=s+5) :
    ∀ k : ℕ, ∀ {w b : P}, OnBoard n w → OnBoard n b → stripNW q b →
      rightContact s x0 w b → 6≤w.2-b.2 → (8≤w.2-b.2 ∨ w.2≤s) → w.2≤s+1 →
      w.2+b.2≤s+y0+2 → x0-s-2≤b.1-w.2 → (s+w.2-3).toNat=k → Win n k w q b := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro w b wo bo strip dx dy start top sum lr tick
    have S := strip
    simp only [stripNW] at S
    have by0 := bo.2.2
    by_cases dock : w.2-b.2≤7
    · have upper : w.2≤s := by omega
      have cash : (k:ℤ)=s+w.2-3 := by omega
      by_cases save : w.2≤s-2
      · have wide : |w.1-b.1|≤2 ∨ w.1-b.1=-3 ∧ 14≤b.1 := by
          rcases dx with a|⟨a,b⟩
          · exact Or.inl a
          · exact Or.inr ⟨a,by omega⟩
        exact rightDeepArrival board size wo Q bo strip (by omega) wide ⟨dy,dock⟩ upper
          (by omega) (by omega) (by omega) (by omega)
      have Y : y0≥25 := by omega
      by_cases near : b.1≤13 ∧ b.1+13≤y0 ∧ q.2=y0-1
      · have two : |w.1-b.1|≤2 := by rcases dx with a|a;exact a;omega
        exact wideFiveShortBandWestSwitch board size near.2.1 wo Q bo strip near.2.2 qx
          (by omega) two dy (by omega) top tick
      let x:=b.1
      let y:=b.2
      let j:=w.1-b.1
      let g:=w.2-b.2
      let p:=q.2-b.2
      let c:=q.1-b.1
      have J : -3≤j ∧ j≤3 := by
        rcases dx with a|⟨a,b⟩
        · have m:=abs_le.mp a;dsimp [j];omega
        · dsimp [j];omega
      by_cases room : 14≤b.1
      · have D := rightRapid (n:=n) (k:=k) (x:=x) (y:=y) (g:=g) (j:=j) (p:=p) (c:=c)
          (by omega) (by simp [x,y,rtWest];split <;> omega) ⟨dy,dock⟩ J
          (by dsimp [p];rcases qY with a|a <;> omega) (by dsimp [c];omega)
          (by dsimp [c,p];omega) (by dsimp [g,y];omega) (by omega)
        convert D using 1 <;> simp [x,y,j,g,p,c,shift110,zero110,Prod.ext_iff] <;> omega
      have original : q.2=y0-1 := by rcases qY with a|a;exact a;omega
      have coords : b.1=13 ∧ y0=25 ∧ s=36 ∧ w.2=s-1 ∧ b.2=28 := by omega
      have eG : g=7 := by dsimp [g];omega
      have eP : p=-4 := by dsimp [p];omega
      have D := rightRapidException (n:=n) (k:=k) (x:=x) (y:=y) (j:=j) (c:=c)
        (by omega) (by dsimp [x,y];omega) J (by dsimp [c];omega)
        (by dsimp [y];omega) (by omega)
      convert D using 1 <;> simp [x,y,j,g,p,c,shift110,zero110,Prod.ext_iff] <;> omega
    · let u : P := (pressFile100 w.1 b.1,w.2-1)
      have J : |w.1-b.1|≤3 := by rcases dx with a|⟨a,b⟩;omega;simp [a]
      have dc := pressWideNW J
      have lo : 0≤min w.1 b.1 := le_min wo.1 bo.1
      have hi : max w.1 b.1<(n:ℤ) := max_lt wo.2.1 bo.2.1
      have U : OnBoard n u := by simp only [u,OnBoard,Prod.fst,Prod.snd];omega
      have M : WMove n w q b u q := by
        left
        simp [u,U,KAdj,abs_le,Prod.ext_iff]
        simp only [abs_le] at dc
        omega
      have live := stripLiveNW (w:=u) bo Q S.1 S.2.1 (by omega) (by dsimp [u];omega)
      cases k with
      | zero => omega
      | succ k =>
        refine ⟨u,q,M,Or.inr live,?_⟩
        intro f fm
        obtain ⟨no,st⟩ := stripBlackNW S.1 S.2.1 (by dsimp [u];omega)
          (stripNotAdjNW strip) fm
        have F := fm.2.1
        simp only [KAdj,abs_le] at F
        have contact : rightContact s x0 u f := by
          rcases dx with a|⟨a,e⟩
          · have p := pressTwoGeom a
            refine Or.inl ?_
            simp only [u,abs_le,Prod.fst] at p ⊢
            omega
          have p : pressFile100 w.1 b.1=w.1+1 := by
            simp [pressFile100,min_def,max_def]
            split <;> split <;> omega
          unfold rightContact
          simp only [u,p,abs_le,Prod.fst,Prod.snd]
          omega
        refine ⟨no,ih k (by omega) U fm.1 st contact ?_ (Or.inr ?_) ?_ ?_ ?_ ?_⟩ <;> dsimp [u] <;> omega

theorem wideFiveBandDrop {n : ℕ} {s x y i : ℤ} (board : (n:ℤ)=2*s+3)
    (size : 36≤s) (h : 8≤s-y ∧ s-y≤11) (wide : 13≤x)
    (east : x≤s+4) (Y : 2≤y) (lag : x-2≤i ∨ (x=s+4 ∧ i=s+1)) (hi : i≤x+1) (wo : OnBoard n (i,s+1)) :
    Win n (2*s-1).toNat (i,s+1) (s+5,s) (x,y) := by
  let w : P := (i,s+1)
  let b : P := (x,y)
  let p : ℤ := if x=s+4 then 2 else 1
  let q : P := (s+5,y-p)
  let ax := if x=s+4 then x-1 else x
  let K := (2*s-2).toNat
  have P0 : p=1 ∨ p=2 := by dsimp only [p];split <;> omega
  have H : 0≤y-p := by
    dsimp [p];split <;> omega
  have BO : OnBoard n b := by simp [b,OnBoard];omega
  have QO : OnBoard n q := by simp [q,OnBoard];omega
  have left : b.1<q.1 := by dsimp [b,q];omega
  have low : q.2<b.2 := by dsimp [b,q];omega
  have safe : ¬KAdj b q := by simp only [b,q,KAdj,abs_le,Prod.fst,Prod.snd];dsimp only [p];split <;> omega
  have M : WMove n w (s+5,s) b w q := by
    right
    refine ⟨rfl,QO,?_,?_,(0,-1),by decide,(s-y+p).toNat,by omega,?_,?_⟩
    · simp [q,w,Prod.ext_iff];omega
    · simp [q,b,Prod.ext_iff];omega
    · simp [q,Prod.ext_iff] <;> omega
    · intro j j0 j1
      simp [q,w,b,Prod.ext_iff];omega
  have live := stripLiveNW (w:=w) BO QO left low (by dsimp [b];omega) (by dsimp [b,w];omega)
  have ck : (2*s-1).toNat=K+1 := by dsimp [K];omega
  rw [ck]
  change Win n (K+1) w (s+5,s) b
  refine ⟨w,q,M,Or.inr live,?_⟩
  intro f fm
  obtain ⟨no,S⟩ := stripBlackNW left low (by dsimp [w,b];omega) safe fm
  have F := fm.2.1
  simp only [b,KAdj,abs_le,Prod.fst,Prod.snd] at F
  have qY : q.2=y-1 ∨ q.2=y-2 ∧ ax=s+3 := by
    by_cases E : x=s+4
    · right; simp [q,p,ax,E];omega
    · left; simp [q,p,E]
  refine ⟨no,wideFiveWalkBand (y0:=y) (x0:=ax) board size (by omega) (by dsimp [ax];split <;> omega) qY QO rfl K wo fm.1 S
    ?_ ?_ (Or.inl ?_) ?_ ?_ ?_ ?_⟩
  · have FX := S.1
    simp only [q,Prod.fst] at FX
    simp only [rightContact,w,abs_le,Prod.fst,Prod.snd]
    dsimp only [ax];split <;> omega
  · dsimp [w];omega
  · dsimp [w];omega
  · dsimp [w];omega
  · dsimp [w];omega
  · dsimp [w,ax];split <;> omega
  · dsimp [w,K];omega

theorem wideFiveSevenCut {n : ℕ} {s x y i : ℤ} (board : (n:ℤ)=2*s+3)
    (size : 36≤s) (h : s-y=7) (wide : 16≤x)
    (east : x≤s+4) (Y : 2≤y) (lag : x-2≤i ∨ (x=s+4 ∧ i=s+1)) (hi : i≤x+1) (wo : OnBoard n (i,s+1)) :
    Win n (2*s-1).toNat (i,s+1) (s+5,s) (x,y) := by
  let w : P := (i,s+1)
  let b : P := (x,y)
  let p : ℤ := if x=s+4 then 2 else 1
  let q : P := (s+5,y-p)
  let ax := if x=s+4 then x-1 else x
  let K := (2*s-2).toNat
  have P0 : p=1 ∨ p=2 := by dsimp only [p];split <;> omega
  have H : 0≤y-p := by
    dsimp [p];split <;> omega
  have BO : OnBoard n b := by simp [b,OnBoard];omega
  have QO : OnBoard n q := by simp [q,OnBoard];omega
  have left : b.1<q.1 := by dsimp [b,q];omega
  have low : q.2<b.2 := by dsimp [b,q];omega
  have safe : ¬KAdj b q := by simp only [b,q,KAdj,abs_le,Prod.fst,Prod.snd];dsimp only [p];split <;> omega
  have M : WMove n w (s+5,s) b w q := by
    right
    refine ⟨rfl,QO,?_,?_,(0,-1),by decide,(s-y+p).toNat,by omega,?_,?_⟩
    · simp [q,w,Prod.ext_iff];omega
    · simp [q,b,Prod.ext_iff];omega
    · simp [q,Prod.ext_iff] <;> omega
    · intro j j0 j1
      simp [q,w,b,Prod.ext_iff];omega
  have live := stripLiveNW (w:=w) BO QO left low (by dsimp [b];omega) (by dsimp [b,w];omega)
  have ck : (2*s-1).toNat=K+1 := by dsimp [K];omega
  rw [ck]
  change Win n (K+1) w (s+5,s) b
  refine ⟨w,q,M,Or.inr live,?_⟩
  intro f fm
  obtain ⟨no,S⟩ := stripBlackNW left low (by dsimp [w,b];omega) safe fm
  have F := fm.2.1
  simp only [b,KAdj,abs_le,Prod.fst,Prod.snd] at F
  have qY : q.2=y-1 ∨ q.2=y-2 ∧ ax=s+3 := by
    by_cases E : x=s+4
    · right; simp [q,p,ax,E];omega
    · left; simp [q,p,E]
  refine ⟨no,?_⟩
  by_cases back : f.2=y+1
  · let j := w.1-f.1
    let p0 := q.2-f.2
    let c := q.1-f.1
    have FX := S.1
    simp only [q,Prod.fst] at FX
    have S0 := S
    simp only [stripNW] at S0
    have V := rightPayTen (n:=n) (k:=K) (x:=f.1) (y:=f.2) (j:=j) (p:=p0) (c:=c)
      (by omega) (by dsimp [q] at S0;omega) (by dsimp [j,w];omega)
      (by dsimp [p0,q];omega) (by dsimp [c];omega) (by dsimp [c,p0];omega)
      (by dsimp [K];omega) (by dsimp [K];omega)
    convert V using 1 <;> simp [shift110,zero110,j,p0,c,w,Prod.ext_iff] <;> omega
  · refine wideFiveWalkBand (y0:=y) (x0:=ax) board size (by omega) (by dsimp [ax];split <;> omega)
      qY QO rfl K wo fm.1 S ?_ ?_ (Or.inl ?_) ?_ ?_ ?_ ?_
    · have FX := S.1
      simp only [q,Prod.fst] at FX
      simp only [rightContact,w,abs_le,Prod.fst,Prod.snd]
      dsimp only [ax];split <;> omega
    · dsimp [w];omega
    · dsimp [w];omega
    · dsimp [w];omega
    · dsimp [w];omega
    · dsimp [w,ax];split <;> omega
    · dsimp [K,w];omega


#print axioms wideFiveBandDrop
#print axioms wideFiveSevenCut
end OMA.S_oeis_a225551.SixthRecovery
