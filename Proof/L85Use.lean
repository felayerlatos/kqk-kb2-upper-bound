import L85Rays

namespace OMA.S_oeis_a225551.SolLower85
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61
  SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower73 SolLower74 SolLower82 SolLower83 SolLower84

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 5500000

local macro "g85u" : tactic =>
  `(tactic| (simp [loc72,pt71,diagC69,add45,sub45,OnBoard,KAdj,Apart,close57,abs_le,
    Prod.ext_iff,DefenseLine,sideDist42,uf71,floors45,below74,Cap38,orig38,width45,Edge,
    fit85,lateW85,pairPoint74] at * <;> omega))

theorem actualRay85 {l : ℕ} {w q b Q : P45}
    (mv : WMove (2*l+1) w (loc72 l q) b w Q) :
    ∃ d∈dirs, ∃ t : ℕ, 1≤t ∧ Q=loc72 l (along85 q d t) := by
  have queen := mv.resolve_left (fun x=>x.2.2.1.1 rfl)
  obtain ⟨d,hd,t,lo,eq,_⟩ := queen.2.2.2.2
  refine ⟨d,hd,t,lo,?_⟩
  rw [eq]
  simp [along85,loc72,diagC69,add45,Prod.ext_iff,add_assoc]

theorem earlyMove85 {l i j k : ℕ} {w Q : P45} (big : 10≤l) (mi : i<4)
    (cap : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ)) (sum : w.1+w.2≤2*(l:ℤ)-3)
    (st : Start (2*l+1) w (loc72 l (earlyOld85 i)) (loc72 l (earlyB85 i)))
    (mv : WMove (2*l+1) w (loc72 l (earlyOld85 i)) (loc72 l (earlyB85 i)) w Q)
    (all : ∀ f, BMove (2*l+1) w Q (loc72 l (earlyB85 i)) f →
      f≠Q ∧ Win (2*l+1) k w Q f) :
    (i=0 ∧ Q=xq83 l) ∨ 5*(l:ℤ)-5≤2*((earlyP85 i+j+k:ℕ):ℤ) := by
  obtain ⟨d,hd,t,one,eq⟩ := actualRay85 mv
  let q := along85 (earlyOld85 i) d t
  have Qeq : Q=loc72 l q := eq
  subst Q
  have queen := mv.resolve_left (fun x => x.2.2.1.1 rfl)
  obtain hit|⟨T,s⟩ := anyEarly85 mi hd one
  · change earlyHit85 i q at hit
    rcases hit with illegal|take|special
    · exact (queen.2.2.2.1 (congrArg (loc72 l) illegal)).elim
    · have bs : (earlyB85 i).1+(earlyB85 i).2=2 := by
        unfold earlyB85
        split <;> (try split) <;> decide
      have adj : KAdj (loc72 l (earlyB85 i)) (loc72 l q) := by g85u
      have away : ¬close57 (loc72 l q) w := apartSum83 (by g85u)
      have rep : BMove (2*l+1) w (loc72 l q) (loc72 l (earlyB85 i)) (loc72 l q) :=
        ⟨queen.2.1,adj,by g85u,by g85u,Or.inl rfl⟩
      exact ((all _ rep).1 rfl).elim
    · exact Or.inl ⟨special.1,congrArg (loc72 l) special.2⟩
  · change EarlyShape85 i q T at s
    right
    obtain ⟨dd,cc,hh,quote,credit,hop,link,ff,fg,scF,scG,cpF,cpG,hot⟩ := s.base
    have onF : OnBoard (2*l+1) (loc72 l T.f) := by g85u
    have onG : OnBoard (2*l+1) (loc72 l T.g) := by g85u
    have sep : ¬close57 (loc72 l T.f) w := apartSum83 (by g85u)
    have rep := replyLocal83 onF hop sep s.off.1
    have warm (a : P45) (mem : a∈T.R) : Warm85 l T.h (loc72 l q) (loc72 l a) := by
      intro k w
      have fit (u : P45) (inR : u∈T.R) : floors45 (2*l+1) (uf71 ((l:ℤ)-T.h)) (loc72 l u) := by
        have a := s.fit u inR
        intro t;cases t <;> g85u
      exact keepTranslated71 (by intro s;g85u) s.pane fit mem
    have fp : pairPoint74 (l:ℤ) T.d T.c (loc72 l T.f) := by g85u
    have gp : pairPoint74 (l:ℤ) T.d T.c (loc72 l T.g) := by g85u
    exact warmGate85 (p:=earlyP85 i) big dd cc hh quote credit cap (by g85u) onG (by g85u)
      (by have A := s.off.1;g85u) (by have A := s.off.2;g85u) fp gp
      (hot.elim (fun f=>Or.inl (warm _ f)) (fun g=>Or.inr (warm _ g)))
      (stepStart st mv rep.1 rep.2) (all _ rep.1).2

theorem lateMountOptions85 {l i k : ℕ} {w Q : P45} (big : 9≤l) (mi : i<3)
    (sum : w.1+w.2=2*(l:ℤ)-2) (extra : i=2 → w=loc72 l (1,-3))
    (mv : WMove (2*l+1) w (loc72 l (lateOld85 i)) (loc72 l (lateB85 i)) w Q) :
    (i<2 ∧ Q=loc72 l (0,-1)) ∨
    (i=1 ∧ w=loc72 l (-1,-1) ∧ Q=loc72 l (2,1)) ∨
    Mount68 (2*l+1) k (uf71 ((l:ℤ)-lateH85 i)) w Q (loc72 l (lateB85 i)) := by
  let x : ℤ := w.1-(l:ℤ)
  let u := clamp85 x
  have dx : w=loc72 l (lateW85 x) := by dsimp [x];g85u
  have domain : u∈ws85 i := by
    by_cases ex : i=2
    · have h : x=1 := by have w := extra ex;dsimp [x];g85u
      dsimp [u]
      rw [h]
      simp [ws85,ex,clamp85]
    · have b : -7≤u ∧ u≤7 := by dsimp [u,clamp85];omega
      simp [ws85,ex]
      omega
  obtain ⟨d,hd,t,nz,eq⟩ := actualRay85 mv
  let q := along85 (lateOld85 i) d t
  have Qeq : Q=loc72 l q := eq
  subst Q
  have queen := mv.resolve_left (fun x=>x.2.2.1.1 rfl)
  obtain hit|⟨T,tile⟩ := anyLate85 mi domain hd nz
  · change lateHit85 i q u at hit
    rcases hit with occupied|⟨hop,safe⟩|⟨small,extra⟩|⟨two,whereQ,shot⟩
    · exact (queen.2.2.2.1 (congrArg (loc72 l) occupied)).elim
    · right;right
      have inside : fit85 4 q := by
        obtain h|h|h : i=0 ∨ i=1 ∨ i=2 := by omega
        all_goals subst i; simp [lateB85] at hop; g85u
      have atX := fun c => safe ((clampClose85 (x:=x) inside).mp c)
      have a : ¬close57 (loc72 l q) w := by rw [dx]; g85u
      exact ⟨loc72 l q,⟨queen.2.1,by g85u,by g85u,fun h=>a h.2,Or.inl rfl⟩,Or.inl rfl⟩
    · exact Or.inl ⟨small,congrArg (loc72 l) extra⟩
    · right;left
      have h : x= -1 := by dsimp [u,clamp85] at whereQ;omega
      exact ⟨two,by rw [dx,h];rfl,congrArg (loc72 l) shot⟩
  · change LateShape85 i q u T at tile
    right;right
    obtain ⟨hop,safe,mem⟩ := tile.base
    have coord := tile.fit T.1 mem
    have h : 2≤lateH85 i ∧ lateH85 i≤4 := by
      unfold lateH85
      split <;> decide
    have atX : ¬close57 T.1 (lateW85 x) :=
      fun c => safe ((clampClose85 (x:=x) (by g85u : fit85 4 T.1)).mp c)
    have sep : ¬close57 (loc72 l T.1) w := by rw [dx];g85u
    have hit := replyLocal83 (l:=l) (w:=w) (by g85u : OnBoard (2*l+1) (loc72 l T.1))
      hop sep (tile.pane.1 _ mem)
    have fit (a : P45) (inside : a∈T.2) : floors45 (2*l+1) (uf71 ((l:ℤ)-lateH85 i)) (loc72 l a) := by
      have a := tile.fit a inside
      intro s; cases s <;> g85u
    exact ⟨_,hit.1,Or.inr (keepTranslated71 (by intro a;g85u) tile.pane fit mem)⟩

#print axioms earlyMove85
#print axioms lateMountOptions85
end OMA.S_oeis_a225551.SolLower85

