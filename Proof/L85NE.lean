import L85Use
import L85Special

namespace OMA.S_oeis_a225551.SolLower85
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61
  SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower73 SolLower74 SolLower82 SolLower83 SolLower84
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 3300000

local macro "g85n" : tactic =>
  `(tactic| (simp [loc72,pt71,diagC69,add45,sub45,OnBoard,KAdj,Apart,close57,abs_le,
    Prod.ext_iff,DefenseLine,sideDist42,uf71,floors45,below74,Cap38,orig38,width45,Edge,
    earlyOld85,earlyB85,earlyP85,lateOld85,lateB85,lateH85,farK68,dec68] at * <;> omega))

theorem queenMounted85 {l j k p : ℕ} {s h : ℤ} {w q b Q : P45} (big : 9≤l)
    (hh : 2≤h ∧ h≤6) (slo : s≤0) (cap : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ))
    (sum : 2*(l:ℤ)+s≤w.1+w.2) (st : Start (2*l+1) w q b) (mv : WMove (2*l+1) w q b w Q)
    (mnt : Mount68 (2*l+1) k (uf71 ((l:ℤ)-h)) w Q b)
    (all : ∀ f, BMove (2*l+1) w Q b f → f≠Q ∧ Win (2*l+1) k w Q f) :
    5*(l:ℤ)+2*s-h-3+2*(p:ℤ)≤2*((p+j+k:ℕ):ℤ) := by
  obtain ⟨f,r,hold⟩ := mnt
  obtain ⟨no,tail⟩ := all f r
  exact endDepth83 (p:=p) big hh slo cap sum (hold.resolve_left no) (stepStart st mv r no) tail

theorem exceptionLate85 {l j k : ℕ} {w b Q : P45} (big : 9≤l)
    (cap : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ))
    (sum : 2*(l:ℤ)-2≤w.1+w.2 ∧ w.1+w.2≤2*(l:ℤ)-1)
    (seat : exception83 l b) (st : Start (2*l+1) w (xq83 l) b)
    (mv : WMove (2*l+1) w (xq83 l) b w Q)
    (all : ∀ f, BMove (2*l+1) w Q b f → f≠Q ∧ Win (2*l+1) k w Q f) :
    5*(l:ℤ)-5≤2*((3+j+k:ℕ):ℤ) := by
  by_cases late : 2*(l:ℤ)-1≤w.1+w.2
  · have deep : floors45 (2*l+1) (uf71 ((l:ℤ)-5+2)) b := by
      rcases seat with rfl|rfl <;> intro a <;> cases a <;> g85n
    have h := queenDepth83 (p:=3) (s:= -1) (h:=5) big (by decide) (by decide) cap (by omega) deep st mv all
    omega
  have exactSum : w.1+w.2=2*(l:ℤ)-2 := by omega
  rcases seat with rfl|rfl
  · have deep : floors45 (2*l+1) (uf71 ((l:ℤ)-4+2)) (a83 l) := by intro a; cases a <;> g85n
    have h := queenDepth83 (p:=3) (s:= -2) (h:=4) big (by decide) (by decide) cap (by omega) deep st mv all
    omega
  · have mount : Mount68 (2*l+1) k (uf71 ((l:ℤ)-4)) w Q (d83 l) := by
      by_cases far : farK68 w (d83 l)
      · let F := uf71 ((l:ℤ)-3)
        have debt : OneDebt70 (2*l+1) F .east (d83 l) := by
          constructor
          · intro a; cases a <;> dsimp [F] <;> g85n
          · intro a no; cases a <;> dsimp [F] <;> g85n
        have h := oneDebtFar73 (F:=F) (k:=k) far (by intro a;dsimp [F];g85n)
          (by dsimp [F];g85n) debt (noBQueen84 mv)
        have eq : dec68 F none=uf71 ((l:ℤ)-4) := by funext a;dsimp [F];g85n
        rwa [eq] at h
      · have eq : w=loc72 l (1,-3) := by g85n
        have out := lateMountOptions85 (i:=2) (k:=k) big (by decide) exactSum (fun _=>eq)
          (by simpa [lateOld85,lateB85] using mv)
        rcases out with bad|bad|chosen
        · omega
        · omega
        · simpa [lateH85,lateB85] using chosen
    have h := queenMounted85 (p:=3) (s:= -2) (h:=4) big (by decide) (by decide) cap
      (by omega) st mv mount all
    omega

theorem exceptionNE85 {l j k : ℕ} {w b : P45} (big : 10≤l)
    (cap : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ)) (low : w.1+w.2≤2*(l:ℤ)-1)
    (seat : exception83 l b) (st : Start (2*l+1) w (xq83 l) b)
    (win : Win (2*l+1) k w (xq83 l) b) :
    5*(l:ℤ)-5≤2*((2+j+k:ℕ):ℤ) := by
  have big9 : 9≤l := by omega
  induction k generalizing j w b with
  | zero => exact win.elim
  | succ k ih =>
    obtain ⟨U,Q,m,_,all⟩ := win
    rcases m with K|qm
    · have same := K.1
      subst Q
      have step := K.2.2.1
      have Ucap : U.1≤((j+1:ℕ):ℤ) ∧ U.2≤((j+1:ℕ):ℤ) := by g85n
      have Um : U.1+U.2≤2*(l:ℤ)+1 := by g85n
      have apart : Apart U b := by have ne := K.2.2.2.2.1;have no := K.2.2.2.2.2;g85n
      by_cases still : U.1+U.2≤2*(l:ℤ)-1
      · obtain ⟨f,rr,no,next⟩ := exceptionalAdvance83 big9 seat still
        have h := ih Ucap still next (stepStart st (Or.inl K) rr no) (all _ rr).2
        omega
      · obtain ⟨f,rr,no,box⟩ := exceptionCross83 (k:=k) big9 seat ⟨by omega,Um⟩ apart
        have h := endDepth83 (p:=2) (s:=0) big9 (by decide) (by decide) Ucap
          (by omega) box (stepStart st (Or.inl K) rr no) (all _ rr).2
        omega
    · have same := qm.1
      subst U
      have mv : WMove (2*l+1) w (xq83 l) b w Q := Or.inr qm
      by_cases early : w.1+w.2≤2*(l:ℤ)-3
      · rcases seat with rfl|rfl
        · have h := earlyMove85 (i:=2) big (by decide) cap early
            (by simpa [earlyOld85,earlyB85] using st) (by simpa [earlyOld85,earlyB85] using mv)
            (by simpa [earlyB85] using all)
          rcases h with bad|good
          · omega
          · simp [earlyP85] at good
            omega
        · have h := earlyMove85 (i:=3) big (by decide) cap early
            (by simpa [earlyOld85,earlyB85] using st) (by simpa [earlyOld85,earlyB85] using mv)
            (by simpa [earlyB85] using all)
          rcases h with bad|good
          · omega
          · simp [earlyP85] at good
            omega
      · have h := exceptionLate85 big9 cap ⟨by omega,low⟩ seat st mv all
        omega

def diagParity85 (l j : ℕ) (w b : P45) : Prop :=
  w.1=(j:ℤ) ∧ w.2=(j:ℤ) → (b=b83 l ↔ j%2=1)

theorem carryParity85 {l j : ℕ} {w U b f : P45} (cap : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ))
    (walk : KAdj w U) (prior : diagParity85 l j w b) (switch : f=b83 l ↔ b≠b83 l) :
    diagParity85 l (j+1) U f := by
  intro on
  have same : w.1=(j:ℤ) ∧ w.2=(j:ℤ) := by g85n
  rw [switch]
  have a := prior same
  constructor
  · intro no
    by_contra! slip
    exact no (a.mpr (by omega))
  · intro h old
    have z := a.mp old
    omega

theorem parityAdvance85 {l j : ℕ} {w U b : P45} (big : 9≤l)
    (m : normal83 l w b) (cap : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ)) (walk : KAdj w U)
    (prior : diagParity85 l j w b) (next : U.1+U.2≤2*(l:ℤ)-1) :
    ∃ f, BMove (2*l+1) U (q83 l) b f ∧ f≠q83 l ∧ normal83 l U f ∧ diagParity85 l (j+1) U f := by
  rcases m with ⟨rfl,old⟩|rfl|⟨rfl,old⟩
  · have rr := replyLocal83 (l:=l) (a:=(2,0)) (f:=(1,1)) (q:=(3,2)) (w:=U)
      (by g85n) (by decide) (apartSum83 (by g85n)) (by decide)
    exact ⟨_,rr.1,rr.2,Or.inr (Or.inl rfl),carryParity85 cap walk prior (by g85n)⟩
  · by_cases same : U.1+U.2=2*(l:ℤ)-2
    · have rr := replyLocal83 (l:=l) (a:=(1,1)) (f:=(0,1)) (q:=(3,2)) (w:=U)
        (by g85n) (by decide) (apartSum83 (by g85n)) (by decide)
      exact ⟨_,rr.1,rr.2,Or.inr (Or.inr ⟨rfl,same⟩),carryParity85 cap walk prior (by g85n)⟩
    · have rr := replyLocal83 (l:=l) (a:=(1,1)) (f:=(2,0)) (q:=(3,2)) (w:=U)
        (by g85n) (by decide) (apartSum83 (by g85n)) (by decide)
      exact ⟨_,rr.1,rr.2,Or.inl ⟨rfl,same⟩,carryParity85 cap walk prior (by g85n)⟩
  · have rr := replyLocal83 (l:=l) (a:=(0,1)) (f:=(1,1)) (q:=(3,2)) (w:=U)
      (by g85n) (by decide) (apartSum83 (by g85n)) (by decide)
    exact ⟨_,rr.1,rr.2,Or.inr (Or.inl rfl),carryParity85 cap walk prior (by g85n)⟩

theorem mainLate85 {l j k : ℕ} {w b Q : P45} (big : 9≤l) (even : l%2=0)
    (cap : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ))
    (sum : 2*(l:ℤ)-2≤w.1+w.2 ∧ w.1+w.2≤2*(l:ℤ)-1)
    (seat : normal83 l w b) (trace : diagParity85 l j w b)
    (st : Start (2*l+1) w (q83 l) b) (mv : WMove (2*l+1) w (q83 l) b w Q)
    (all : ∀ f, BMove (2*l+1) w Q b f → f≠Q ∧ Win (2*l+1) k w Q f) :
    5*(l:ℤ)-5≤2*((2+j+k:ℕ):ℤ) := by
  by_cases late : 2*(l:ℤ)-1≤w.1+w.2
  · have deep : floors45 (2*l+1) (uf71 ((l:ℤ)-4+2)) b := by
      rcases seat with ⟨rfl,_⟩|rfl|⟨rfl,_⟩ <;> intro a <;> cases a <;> g85n
    have h := queenDepth83 (p:=2) (s:= -1) (h:=4) big (by decide) (by decide) cap (by omega) deep st mv all
    omega
  have sum' : w.1+w.2=2*(l:ℤ)-2 := by omega
  rcases seat with ⟨_,bad⟩|rfl|⟨rfl,_⟩
  · exact (bad sum').elim
  · have x := lateMountOptions85 (i:=0) (k:=k) big (by decide) sum' (by omega)
      (by simpa [lateB85,lateOld85] using mv)
    rcases x with ⟨_,rfl⟩|⟨bad,_,_⟩|mount
    · exact specialLate85 big cap sum' (Or.inl rfl) st mv all
    · omega
    · have mnt : Mount68 (2*l+1) k (uf71 ((l:ℤ)-2)) w Q (b83 l) := by simpa [lateB85,lateH85] using mount
      have h := queenMounted85 (p:=2) (s:= -2) (h:=2) big (by decide) (by decide) cap (by omega) st mv mnt all
      omega
  · have x := lateMountOptions85 (i:=1) (k:=k) big (by decide) sum' (by omega)
      (by simpa [lateB85,lateOld85] using mv)
    rcases x with ⟨_,rfl⟩|⟨_,rfl,rfl⟩|mount
    · exact specialLate85 big cap sum' (Or.inr rfl) st mv all
    · have enough : l≤j := by
        by_contra! h
        have e : j=l-1 := by omega
        have yes := (trace (by g85n)).2 (by omega)
        g85n
      have newCap : (loc72 l (-1,-1)).1≤((l-1:ℕ):ℤ) ∧ (loc72 l (-1,-1)).2≤((l-1:ℕ):ℤ) := by g85n
      have deep : floors45 (2*l+1) (uf71 ((l:ℤ)-3+2)) (c83 l) := by intro a;cases a <;> g85n
      have h := queenDepth83 (p:=2) (s:= -2) (h:=3) big (by decide) (by decide) newCap
        (by omega) deep st mv all
      omega
    · have mnt : Mount68 (2*l+1) k (uf71 ((l:ℤ)-2)) w Q (c83 l) := by simpa [lateB85,lateH85] using mount
      have h := queenMounted85 (p:=2) (s:= -2) (h:=2) big (by decide) (by decide) cap (by omega) st mv mnt all
      omega

theorem normalNE85 {l j k : ℕ} {w b : P45} (big : 10≤l) (even : l%2=0)
    (cap : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ)) (low : w.1+w.2≤2*(l:ℤ)-1)
    (m : normal83 l w b) (trace : diagParity85 l j w b) (st : Start (2*l+1) w (q83 l) b)
    (win : Win (2*l+1) k w (q83 l) b) :
    5*(l:ℤ)-5≤2*((1+j+k:ℕ):ℤ) := by
  have big9 : 9≤l := by omega
  induction k generalizing j w b with
  | zero => exact win.elim
  | succ k ih =>
    obtain ⟨U,Q,mv,_,all⟩ := win
    rcases mv with K|qm
    · have same := K.1
      subst Q
      have step := K.2.2.1
      have Ucap : U.1≤((j+1:ℕ):ℤ) ∧ U.2≤((j+1:ℕ):ℤ) := by g85n
      have Um : U.1+U.2≤2*(l:ℤ)+1 := by g85n
      have apart : Apart U b := by have ne := K.2.2.2.2.1;have no := K.2.2.2.2.2;g85n
      by_cases still : U.1+U.2≤2*(l:ℤ)-1
      · obtain ⟨f,rr,no,phase,dd⟩ := parityAdvance85 big9 m cap step trace still
        have h := ih Ucap still phase dd (stepStart st (Or.inl K) rr no) (all _ rr).2
        omega
      · obtain ⟨f,rr,no,box⟩ := mainCross83 (k:=k) big9 m ⟨by omega,Um⟩ apart
        have h := endDepth83 (p:=1) (s:=0) big9 (by decide) (by decide) Ucap
          (by omega) box (stepStart st (Or.inl K) rr no) (all _ rr).2
        omega
    · have same := qm.1
      subst U
      have mv : WMove (2*l+1) w (q83 l) b w Q := Or.inr qm
      by_cases early : w.1+w.2≤2*(l:ℤ)-3
      · have seat : b=a83 l ∨ b=b83 l := by
          rcases m with ⟨rfl,_⟩|rfl|⟨rfl,h⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · omega
        rcases seat with rfl|rfl
        · have h := earlyMove85 (i:=0) big (by decide) cap early
            (by simpa [earlyOld85,earlyB85] using st) (by simpa [earlyOld85,earlyB85] using mv)
            (by simpa [earlyB85] using all)
          rcases h with ⟨_,rfl⟩|good
          · have rr := replyLocal83 (l:=l) (a:=(2,0)) (q:=(4,1)) (f:=(3,-1)) (w:=w)
              (by g85n) (by decide) (apartSum83 (by g85n)) (by decide)
            have h := exceptionNE85 big cap low (Or.inr rfl) (stepStart st mv rr.1 rr.2) (all _ rr.1).2
            omega
          · simp [earlyP85] at good
            omega
        · have h := earlyMove85 (i:=1) big (by decide) cap early
            (by simpa [earlyOld85,earlyB85] using st) (by simpa [earlyOld85,earlyB85] using mv)
            (by simpa [earlyB85] using all)
          rcases h with bad|good
          · omega
          · simp [earlyP85] at good
            omega
      · have h := mainLate85 big9 even cap ⟨by omega,low⟩ m trace st mv all
        omega

theorem neFirst85 {l k : ℕ} (big : 10≤l) (even : l%2=0)
    (m : WMove (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (0,0) (q83 l))
    (all : ∀ f, BMove (2*l+1) (0,0) (q83 l) (orig38 (l:ℤ)) f →
      f≠q83 l ∧ Win (2*l+1) k (0,0) (q83 l) f) :
    5*(l:ℤ)-5≤2*((k+1:ℕ):ℤ) := by
  obtain ⟨rr,no⟩ := normalizedFirst83 (l:=l) (by omega)
  have here := stepStart (originalStart74 (L:=(l:ℤ)) (by omega) (by omega)) m rr no
  have p : diagParity85 l 0 (0,0) (a83 l) := by intro _;g85n
  have h := normalNE85 (j:=0) big even (by decide) (by omega) (Or.inl ⟨rfl,by simp;omega⟩) p
    here (all _ rr).2
  omega

theorem reduceToKings85 {l k : ℕ} (big : 10≤l) (even : l%2=0)
    (short : 2*((k+1:ℕ):ℤ)<5*(l:ℤ)-5)
    (win : Win (2*l+1) (k+1) (0,0) (1,0) (orig38 (l:ℤ))) :
    ∃ W, (W=(0,1) ∨ W=(1,1)) ∧ WMove (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) W (1,0) ∧
      ∀ f, BMove (2*l+1) W (1,0) (orig38 (l:ℤ)) f → f≠(1,0) ∧ Win (2*l+1) k W (1,0) f := by
  obtain ⟨W,Q,choice,m,all⟩ := reduceRootThree82 (by omega) short win
  rcases choice with ⟨rfl,ww⟩|⟨rfl,q⟩
  · exact ⟨W,ww,m,all⟩
  · subst Q
    have h := neFirst85 big even m all
    omega

#print axioms exceptionNE85
#print axioms normalNE85
#print axioms neFirst85
#print axioms reduceToKings85
end OMA.S_oeis_a225551.SolLower85

