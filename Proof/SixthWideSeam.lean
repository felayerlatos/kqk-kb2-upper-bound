import SixthWideDeep
import RightDeepSeam

namespace OMA.S_oeis_a225551.SixthRecovery
open KnightRun Shared SolLower45 SolUpper98 SolUpper100 SolUpper103 SolUpper110 SolUpper112 NearWestTrial NearWestRecovery
set_option maxHeartbeats 42000000
set_option maxRecDepth 18000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

theorem wideNormalizedArrival7 {n k : ℕ} {s : ℤ} {w q b : P}
    (board : (n:ℤ)=2*s+3) (size : 36≤s) (wo : OnBoard n w) (qo : OnBoard n q)
    (bo : OnBoard n b) (strip : stripNW q b) (qx : s+3≤q.1 ∧ q.1≤s+7)
    (edge : 10≤b.1) (dx : |w.1-b.1|≤4) (wide : |w.1-b.1|≤3 ∨ 15≤b.1) (dy : 5≤w.2-b.2 ∧ w.2-b.2≤8)
    (top : w.2≤s) (yp : -3≤q.2-b.2)
    (p5 : w.2-b.2=5 → q.2-b.2≠-1)
    (p8 : w.2-b.2=8 → q.2-b.2=-1 ∧ q.1-b.1≤2)
    (absCash : w.2+23≤(k:ℤ)) (relCash : 2*w.2-2≤(k:ℤ)) (cap : k≤n-3) :
    Win n k w q b := by
  let x:=b.1
  let y:=b.2
  let j:=w.1-b.1
  let g:=w.2-b.2
  let c:=q.1-b.1
  let p:=q.2-b.2
  have st := strip
  simp only [stripNW] at st
  have j4 := abs_le.mp dx
  have py := qo.2.2.1
  by_cases low : b.2≤16
  · have A := floorApply (n:=n) (k:=k) (x:=x) (y:=y) (g:=g) (j:=j) (p:=p) (c:=c)
      (by omega) edge (by dsimp [x,c];omega) (by dsimp [x];omega) (by dsimp [y];omega)
      (by dsimp [y];omega) dy (by dsimp [j];omega) (by dsimp [p];omega)
      (by dsimp [c];omega) (by unfold floorNeeded;dsimp [g,c,p,y] at *;omega)
      cap (by dsimp [y,g];omega)
    simpa [x,y,j,c,p,g,shift110,zero110,Prod.ext_iff] using A
  by_cases west : b.1≤14
  · have L3 : |w.1-b.1|≤3 := by omega
    have j3 := abs_le.mp L3
    have A := remoteApply (n:=n) (k:=k) (x:=x) (y:=y) (g:=g) (j:=j) (p:=p) (c:=c)
      (by omega) (by dsimp [x,y];omega) (by dsimp [j];omega) (by dsimp [g] at *;omega)
      (by dsimp [c];omega) (by dsimp [p];omega) p5 (by dsimp [y,g];omega) cap
    simpa [x,y,j,c,p,g,shift110,zero110,Prod.ext_iff] using A
  · have A := actualDeepApply (n:=n) (k:=k) (x:=x) (y:=y) (g:=g) (j:=j) (p:=p) (c:=c)
      (by simp [modRoom,x,y];omega) dy (by dsimp [j];omega) (by dsimp [p];omega)
      (by dsimp [c];omega) (by dsimp [c,p];omega) (fun e=> (p8 e).1)
      (by omega) cap (by dsimp [y,g];omega)
    simpa [x,y,j,c,p,g,shift110,zero110,Prod.ext_iff] using A

theorem wideDeepArrival7 {n k : ℕ} {s : ℤ} {w q b : P}
    (board : (n:ℤ)=2*s+3) (size : 36≤s) (wo : OnBoard n w) (qo : OnBoard n q)
    (bo : OnBoard n b) (strip : stripNW q b) (qx : s+3≤q.1 ∧ q.1≤s+7)
    (width : |w.1-b.1|≤2 ∨ w.1-b.1=-3 ∧ 14≤b.1) (dy : 6≤w.2-b.2 ∧ w.2-b.2≤7)
    (top : w.2≤s) (floorCash : w.2+24≤(k:ℤ))
    (bank : 2*w.2-2≤(k:ℤ)) (more : q.2-b.2 < -3 → 2*w.2-1≤(k:ℤ))
    (cap : k≤n-3) :
    Win n k w q b := by
  have st := strip
  simp only [stripNW] at st
  have DX : |w.1-b.1|≤3 := by
    rcases width with u|⟨u,v⟩
    · omega
    · simp [u]
  by_cases corner : b.1≤9
  · have lag : |w.1-b.1|≤2 := by rcases width with u|⟨u,v⟩ <;> omega
    exact switchCorner board size wo qo bo strip qx.1 (by omega) (by omega) lag dy.1 top (by omega)
  by_cases close : -3≤q.2-b.2
  · exact wideNormalizedArrival7 board size wo qo bo strip qx (by omega)
      (by omega) (Or.inl DX) ⟨by omega,by omega⟩ top close (by omega) (by omega) (by omega) bank cap
  by_cases corner2 : b.1=10
  · have lag : |w.1-b.1|≤2 := by rcases width with u|⟨u,v⟩ <;> omega
    exact switchCorner board size wo qo bo strip qx.1 (by omega) (by omega) lag dy.1 top (by omega)
  let c:=q.1-b.1
  let a : ℤ := if c=1 then 2 else 1
  let v : P := (q.1,b.2-a)
  have av : a=1 ∨ a=2 := by dsimp [a];split <;> omega
  have V : OnBoard n v := by simp [v,OnBoard] at qo bo ⊢;omega
  have VL : b.1<v.1 := by dsimp [v];omega
  have VR : v.2<b.2 := by dsimp [v];omega
  have nc0 : ¬KAdj b v := by
    simp only [KAdj,abs_le,v,Prod.fst,Prod.snd]
    dsimp only [a]
    split <;> dsimp [c] at * <;> omega
  have M : WMove n w q b w v := by
    right
    refine ⟨rfl,V,?_,?_,(0,1),by decide,(b.2-a-q.2).toNat,by omega,?_,?_⟩
    · simp [v,Prod.ext_iff];omega
    · simp [v,Prod.ext_iff];omega
    · simp [v,Prod.ext_iff] <;> omega
    · intro j lo hi
      simp [v,Prod.ext_iff];omega
  have live := stripLiveNW (w:=w) bo V VL VR (by omega) (by omega)
  have richer := more (by omega)
  cases k with
  | zero => have z:=bo.2.2.1;omega
  | succ k =>
    refine ⟨w,v,M,Or.inr live,?_⟩
    intro f fm
    obtain ⟨no,S⟩ := stripBlackNW VL VR (by omega) nc0 fm
    have st0 := S
    simp only [stripNW,v,Prod.fst,Prod.snd] at st0
    have H := fm.2.1
    simp only [KAdj,abs_le] at H
    have qxx : s+3≤v.1 ∧ v.1≤s+7 := qx
    refine ⟨no,wideNormalizedArrival7 board size wo V fm.1 S qxx (by omega)
      ?_ ?_ (by omega) top
      (by dsimp [v];omega) ?_ ?_ (by omega) (by omega) (by omega)⟩
    · have dn:=abs_le.mp DX
      simp only [abs_le];omega
    · rcases width with tight|⟨neg,edge⟩
      · left
        simp only [abs_le] at tight ⊢
        omega
      · by_cases L : f.1=b.1+1
        · exact Or.inr (by omega)
        · left
          simp only [abs_le];omega
    · dsimp [v];omega
    · intro h
      have A : a=2 := by omega
      have C : c=1 := by dsimp [a] at A;split at A <;> omega
      dsimp [v]
      dsimp [c] at C
      omega

theorem wideWalkDeep7 {n : ℕ} {s y0 x0 mode : ℤ} {q : P}
    (board : (n:ℤ)=2*s+3) (size : 36≤s)
    (h : 12≤s-y0) (wide : 9≤x0 ∧ (10≤x0 ∨ 14≤s-y0))
    (M : mode=3 ∨ mode=4 ∧ y0=2)
    (Q : OnBoard n q) (qx : s+3≤q.1 ∧ q.1≤s+7) :
    ∀ k : ℕ, ∀ {w b : P}, OnBoard n w → OnBoard n b → stripNW q b →
      rightContact s x0 w b → 6≤w.2-b.2 → w.2≤s+1 →
      w.2+b.2≤s+y0+2 → (s+w.2-mode).toNat=k → Win n k w q b := by
  have m0 : 3≤mode ∧ mode≤4 := by omega
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro w b wo bo strip dx dy top sum tick
    have S := strip
    simp only [stripNW] at S
    have by0 := bo.2.2
    by_cases dock : w.2-b.2≤7
    · have C : (k:ℤ)=s+w.2-mode := by omega
      have debit : w.2≤s-mode+1 := by rcases M with a|a <;> omega
      have j : |w.1-b.1|≤2 ∨ w.1-b.1=-3 ∧ 14≤b.1 := by
        rcases dx with a|⟨a,b⟩
        · exact Or.inl a
        · exact Or.inr ⟨a,by omega⟩
      exact wideDeepArrival7 board size wo Q bo strip qx j ⟨dy,dock⟩ (by omega)
        (by omega) (by omega) (by omega) (by omega)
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
        refine ⟨no,ih k (by omega) U fm.1 st contact ?_ ?_ ?_ ?_⟩ <;> dsimp [u] <;> omega

theorem wideFiveLastSeamAtOne {n : ℕ} {s : ℤ} (board : (n:ℤ)=2*s+3) (size : 36≤s) :
    Win n (2*s-1).toNat (s+1,s+1) (s+5,s) (s+4,1) := by
  let w : P := (s+1,s+1)
  let o : P := (s+5,s)
  let r : P := (s+7,s)
  let q : P := (s+7,0)
  let b : P := (s+4,1)
  let K : ℕ := (2*s-3).toNat
  have WO : OnBoard n w := by simp [OnBoard,w];omega
  have RO : OnBoard n r := by simp [OnBoard,r];omega
  have QO : OnBoard n q := by simp [OnBoard,q];omega
  have first : WMove n w o b w r := by
    right
    refine ⟨rfl,RO,?_,?_,(1,0),by decide,2,by decide,?_,?_⟩
    · simp [r,w,Prod.ext_iff] <;> omega
    · simp [r,b,Prod.ext_iff] <;> omega
    · simp [r,o,Prod.ext_iff] <;> omega
    · intro k low hi
      simp [r,o,w,b,Prod.ext_iff];omega
  have live0 : BMove n w r b (s+4,0) := by
    refine ⟨?_,?_,?_,?_,Or.inr ?_⟩
    · simp [OnBoard];omega
    · simp [b,KAdj,abs_le,Prod.ext_iff]
    · simp [w,Prod.ext_iff]
    · simp [w,KAdj,abs_le] <;> omega
    · apply centre_not_attacked
      simp [r,DefenseLine];omega
  have tick : (2*s-1).toNat=(K+1)+1 := by dsimp [K];omega
  rw [tick]
  change Win n ((K+1)+1) w o b
  refine ⟨w,r,first,Or.inr ⟨_,live0⟩,?_⟩
  intro f fm
  have fd := fm.2.1
  simp only [b,KAdj,abs_le,Prod.fst,Prod.snd] at fd
  have fl := fm.1.2.2.1
  have safe0 : f≠r := by intro p;rw [p] at fd;dsimp [r] at fd;omega
  refine ⟨safe0,w,q,?_,?_,?_⟩
  · right
    refine ⟨rfl,QO,?_,?_,(0,-1),by decide,s.toNat,by omega,?_,?_⟩
    · simp [q,w,Prod.ext_iff] <;> omega
    · intro h
      rw [←h] at fd
      dsimp [q] at fd
      omega
    · simp [q,r,Prod.ext_iff];omega
    · intro j lo hi
      simp [r,q,w,Prod.ext_iff];omega
  · have loc (g : P) (on : OnBoard n g) (adj : KAdj f g) (different : g≠w)
        (dist : ¬KAdj g w) (nr : ¬DefenseLine q g) : BMove n w q f g :=
      ⟨on,adj,different,dist,Or.inr (centre_not_attacked nr)⟩
    right
    by_cases bad : s+7-f.1=f.2+1
    · refine ⟨(f.1+1,f.2+1),loc _ ?_ ?_ ?_ ?_ ?_⟩
      · simp [OnBoard];omega
      · simp [KAdj,abs_le,Prod.ext_iff]
      · simp [w,Prod.ext_iff];omega
      · simp [w,KAdj,abs_le] <;> omega
      · simp [q,DefenseLine];omega
    · refine ⟨(f.1,f.2+1),loc _ ?_ ?_ ?_ ?_ ?_⟩
      · simp [OnBoard];omega
      · simp [KAdj,abs_le,Prod.ext_iff]
      · simp [w,Prod.ext_iff];omega
      · simp [w,KAdj,abs_le] <;> omega
      · simp [q,DefenseLine];omega
  · intro g gm
    have gd:=gm.2.1
    simp only [KAdj,abs_le] at gd
    have g0 := gm.1.2.2.1
    have no : g≠q := by intro h;rw [h] at gd;dsimp [q] at gd;omega
    have lr : ¬DefenseLine q g := by
      intro ray
      exact (gm.2.2.2.2.resolve_left no)
        (defense_attack_box ray no (Or.inr (by dsimp [q,w];omega)))
    have S : stripNW q g := by simp only [DefenseLine,not_or] at lr;simp only [stripNW,q,Prod.fst,Prod.snd] at *;omega
    refine ⟨no,?_⟩
    by_cases extreme : s+5≤g.1
    · let u : P := (s+2,s)
      let J : ℕ := (2*s-4).toNat
      have U : OnBoard n u := by simp [u,OnBoard];omega
      have M : WMove n w q g u q := by
        left
        refine ⟨rfl,U,?_,?_,?_,?_⟩
        · simp [w,u,KAdj,abs_le,Prod.ext_iff]
        · simp [u,q,Prod.ext_iff]
        · simp [u,Prod.ext_iff] <;> omega
        · simp [u,KAdj,abs_le] <;> omega
      have sq := S
      simp only [stripNW] at sq
      have live := stripLiveNW (w:=u) gm.1 QO sq.1 sq.2.1 (by omega) (by dsimp [u];omega)
      have eq : K=J+1 := by dsimp [K,J];omega
      rw [eq]
      refine ⟨u,q,M,Or.inr live,?_⟩
      intro f1 bf
      obtain ⟨nc,strip⟩ := stripBlackNW sq.1 sq.2.1 (by dsimp [u];omega)
          (stripNotAdjNW S) bf
      have d0 := bf.2.1
      simp only [KAdj,abs_le] at d0
      have sx := strip.1
      have fn := bf.1.2.2.1
      let v : P := (s+3,s-1)
      let P : ℕ := (2*s-5).toNat
      have V : OnBoard n v := by simp [v,OnBoard];omega
      have M2 : WMove n u q f1 v q := by
        left
        simp [u,v,q,V,KAdj,abs_le,Prod.ext_iff]
        omega
      have live2 := stripLiveNW (w:=v) bf.1 QO strip.1 strip.2.1 (by omega) (by dsimp [v,u,w] at *;omega)
      have dt : J=P+1 := by dsimp [J,P];omega
      refine ⟨nc,?_⟩
      rw [dt]
      refine ⟨v,q,M2,Or.inr live2,?_⟩
      intro a am
      obtain ⟨nc2,strip2⟩ := stripBlackNW strip.1 strip.2.1 (by dsimp [v,u,w] at *;omega)
        (stripNotAdjNW strip) am
      have d2 := am.2.1
      simp only [KAdj,abs_le] at d2
      have ax := strip2.1
      refine ⟨nc2,wideWalkDeep7 (y0:=2) (x0:=10) (mode:=4) board size (by omega) (by omega)
          (Or.inr ⟨rfl,rfl⟩) QO (by dsimp [q];omega)
          P V am.1 strip2 ?_ ?_ ?_ ?_ ?_⟩
      · simp only [rightContact,v,abs_le,Prod.fst,Prod.snd]
        dsimp [q] at ax
        omega
      · dsimp [v];omega
      · dsimp [v];omega
      · dsimp [v];omega
      · dsimp [v,P];omega
    · refine wideWalkDeep7 (y0:=2) (x0:=10) (mode:=4) board size (by omega) (by omega)
        (Or.inr ⟨rfl,rfl⟩) QO (by dsimp [q];omega) K WO gm.1 S ?_ ?_ ?_ ?_ ?_
      · simp only [rightContact,w,abs_le,Prod.fst,Prod.snd];omega
      · dsimp [w];omega
      · dsimp [w];omega
      · dsimp [w];omega
      · dsimp [w,K];omega

#print axioms wideFiveLastSeamAtOne
end OMA.S_oeis_a225551.SixthRecovery
