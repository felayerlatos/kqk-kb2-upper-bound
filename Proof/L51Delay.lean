import L51Geometry

namespace OMA.S_oeis_a225551.SolLower51
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower43 SolLower45 SolLower46
open SolLower47 SolLower48 SolLower49 SolLower50
open private sameRow49 from L49Gate
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def dp51 (L : ℤ) (g : ℕ) (p : P45) : P45 :=
  loc45 L ((g:ℤ)+2+p.1) (-(g:ℤ)-2+p.2)

local macro "delayGeo51" : tactic =>
  `(tactic| (simp [dp51,loc45,KAdj,OnBoard,DefenseLine,Prod.ext_iff,abs_le,
    sideDist42,Eligible42,lead49,sumDepth49,cap50,eastWestOffset49] at * <;> omega))

def OneReply51 (n s k : ℕ) (cap : R45) (A C w q b : P45) : Prop :=
  ∀ U V, WMove n w q b U V → (∃ f, BMove n U V b f) →
    ∃ f, BMove n U V b f ∧ (f=V ∨ LeadSafe49 n (s+1) k cap A C U f)

def TwoReply51 (n s k : ℕ) (cap : R45) (A C w q b : P45) : Prop :=
  ∀ U V, WMove n w q b U V → (∃ f, BMove n U V b f) →
    ∃ f, BMove n U V b f ∧ (f=V ∨
      LeadSafe49 n (s+1) (k+1) cap A C U f ∧ OneReply51 n (s+1) k cap A C U V f)

private theorem downRay51 {w q f : P45} (col : f.1=q.1) (dy : f.2<q.2)
    (free : w.1≠q.1) : Attacked w q f := by
  let t := (q.2-f.2).toNat
  have len : (t:ℤ)=q.2-f.2 := by dsimp [t];omega
  refine ⟨(0,-1),by decide,t,by omega,?_,?_⟩
  · simp [Prod.ext_iff,col,len]
  · intro i lo hi h
    have x := congrArg Prod.fst h
    exact free (by simpa using x.symm)

theorem delayFirstReply51 {n g : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1)
    (pos : 1≤g) (room : (g:ℤ)+7≤L) (f : P45) :
    BMove n (dp51 L g (-2,0)) (dp51 L g (2,1)) (dp51 L g (0,0)) f ↔ f=dp51 L g (1,-1) := by
  constructor
  · intro rep
    have hop := rep.2.1
    have apart := rep.2.2.2.1
    have no : f≠dp51 L g (2,1) := by delayGeo51
    have noAttack := rep.2.2.2.2.resolve_left no
    have left : (dp51 L g (0,0)).1≤f.1 := by
      by_contra! p
      exact apart (by delayGeo51)
    have top : f.2≠(dp51 L g (2,1)).2 := by
      intro y
      exact noAttack (sameRow49 (Ne.symm no) y.symm (by delayGeo51))
    have middle : f.2≠(dp51 L g (0,0)).2 := by
      intro y
      have x : f.1≠(dp51 L g (0,0)).1 := by
        intro e
        exact hop.1 (by simp [Prod.ext_iff,y,e])
      exact noAttack (nearQueen46 (by delayGeo51))
    have x : f.1≠(dp51 L g (0,0)).1 := by
      intro e
      apply noAttack
      refine ⟨(-1,-1),by decide,2,by decide,by delayGeo51,?_⟩
      intro i lo hi h
      have j : i=1 := by omega
      subst i
      delayGeo51
    delayGeo51
  · intro h
    subst f
    exact ⟨by delayGeo51,by delayGeo51,by delayGeo51,by delayGeo51,
      Or.inr (centre_not_attacked (by delayGeo51))⟩

theorem delayLastReply51 {n g : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1)
    (pos : 1≤g) (room : (g:ℤ)+7≤L) (f : P45) :
    BMove n (dp51 L g (-1,-1)) (dp51 L g (2,1)) (dp51 L g (1,-1)) f ↔ f=dp51 L g (1,-2) := by
  constructor
  · intro rep
    have hop := rep.2.1
    have apart := rep.2.2.2.1
    have no : f≠dp51 L g (2,1) := by delayGeo51
    have noAttack := rep.2.2.2.2.resolve_left no
    have left : (dp51 L g (1,-1)).1≤f.1 := by
      by_contra! p
      exact apart (by delayGeo51)
    have right : f.1≠(dp51 L g (2,1)).1 := by
      intro x
      exact noAttack (downRay51 x (by delayGeo51) (by delayGeo51))
    have x : f.1=(dp51 L g (1,-1)).1 := by delayGeo51
    have top : f.2≠(dp51 L g (1,0)).2 := by
      intro y
      exact noAttack (nearQueen46 (by delayGeo51))
    have mid : f.2≠(dp51 L g (1,-1)).2 := by
      intro y
      exact hop.1 (by simp [Prod.ext_iff,x,y])
    delayGeo51
  · intro h
    subst f
    exact ⟨by delayGeo51,by delayGeo51,by delayGeo51,by delayGeo51,
      Or.inr (centre_not_attacked (by delayGeo51))⟩

theorem delayedOne51 {n g : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (pos : 1≤g)
    (room : (g:ℤ)+7≤L) :
    OneReply51 n (g+2) (remain50 L g) (cap50 (g:ℤ))
      (lowWhite43 L) (westSeat43 L) (dp51 L g (-2,0)) (dp51 L g (3,1)) (dp51 L g (0,0)) := by
  intro U V mv replies
  have old (a : Side42) : lead49 n a (lowWhite43 L) (westSeat43 L)
      (dp51 L g (-2,0)) (dp51 L g (0,0)) (g+2)≤cap50 (g:ℤ) a := by
    cases a <;> delayGeo51
  have slack (a : Side42) (ne : a≠.south) : lead49 n a (lowWhite43 L) (westSeat43 L)
      (dp51 L g (-2,0)) (dp51 L g (0,0)) (g+2)<cap50 (g:ℤ) a := by
    cases a <;> delayGeo51
  have seq : g+2+1=g+3 := by omega
  rcases mv with km|qm
  · have e := km.1
    subst V
    have adj := km.2.2.1
    have r : BMove n U (dp51 L g (3,1)) (dp51 L g (0,0)) (dp51 L g (1,0)) :=
      ⟨by delayGeo51,by delayGeo51,by delayGeo51,by delayGeo51,
        Or.inr (centre_not_attacked (by delayGeo51))⟩
    have m : WMove n (dp51 L g (-2,0)) (dp51 L g (3,1)) (dp51 L g (0,0)) U (dp51 L g (3,1)) := Or.inl km
    refine ⟨_,r,Or.inr ?_⟩
    intro a _
    by_cases h : a=.south
    · subst a
      have le := leadStep49 (A:=lowWhite43 L) (C:=westSeat43 L) (s:=g+2) (a:=.south)
        m (f:=dp51 L g (1,0)) (by delayGeo51)
      exact le_trans le (old .south)
    · have bill := (leadRound49 (A:=lowWhite43 L) (C:=westSeat43 L) (s:=g+2) (a:=a) m r).1
      have before := slack a h
      omega
  · have e := qm.1
    subst U
    obtain ⟨f,r⟩ := replies
    have m : WMove n (dp51 L g (-2,0)) (dp51 L g (3,1)) (dp51 L g (0,0)) (dp51 L g (-2,0)) V := Or.inr qm
    refine ⟨f,r,Or.inr ?_⟩
    intro a _
    have bill := (leadRound49 (A:=lowWhite43 L) (C:=westSeat43 L) (s:=g+2) (a:=a) m r).2
    by_contra! fail
    have t := bill.1 (lt_of_le_of_lt (old a) fail)
    unfold jointStep47 at t
    split at t <;> omega

/-- A parameterized rank-two loss of the strict net account. It
does not assert White can win chess with the original remaining clock. -/
theorem delayedTwo51 {n g : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (pos : 1≤g)
    (room : (g:ℤ)+7≤L) :
    ¬TwoReply51 n (g+2) (remain50 L g-1) (cap50 (g:ℤ))
      (lowWhite43 L) (westSeat43 L) (dp51 L g (-2,0)) (dp51 L g (3,1)) (dp51 L g (0,0)) := by
  intro guard
  have qm : WMove n (dp51 L g (-2,0)) (dp51 L g (3,1)) (dp51 L g (0,0))
      (dp51 L g (-2,0)) (dp51 L g (2,1)) := by
    right
    refine ⟨rfl,by delayGeo51,by delayGeo51,by delayGeo51,(-1,0),by decide,1,by decide,by delayGeo51,?_⟩
    intro i lo hi _
    omega
  have one := delayFirstReply51 board pos room
  have two := delayLastReply51 board pos room
  obtain ⟨f,r,ok⟩ := guard _ _ qm ⟨_,(one _).2 rfl⟩
  have rf := (one f).1 r
  subst f
  obtain ⟨_,tail⟩ := ok.resolve_left (by delayGeo51)
  have km : WMove n (dp51 L g (-2,0)) (dp51 L g (2,1)) (dp51 L g (1,-1))
      (dp51 L g (-1,-1)) (dp51 L g (2,1)) :=
    Or.inl ⟨rfl,by delayGeo51,by delayGeo51,by delayGeo51,by delayGeo51,by delayGeo51⟩
  obtain ⟨f,r,ok⟩ := tail _ _ km ⟨_,(two _).2 rfl⟩
  have rf := (two f).1 r
  subst f
  have next : ((remain50 L g-1:ℕ):ℤ)=2*L-2*(g:ℤ)-9 := by unfold remain50;omega
  have notCap : dp51 L g (1,-2)≠dp51 L g (2,1) := by delayGeo51
  have hit := ok.resolve_left notCap .south (by delayGeo51)
  delayGeo51

theorem rootDelay51 (l g : ℕ) (even : l%2=0) (pos : 1≤g) (room : g+7≤l) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l+1+(g+1)) 4
      (dp51 (l:ℤ) g (-2,0)) (dp51 (l:ℤ) g (3,1)) (dp51 (l:ℤ) g (0,0)) := by
  have bd : ((2*l+1:ℕ):ℤ)=2*(l:ℤ)+1 := by omega
  have q : WMove (2*l+1) (wMarch50 (l:ℤ) (g+1)) (checkQ43 (l:ℤ)) (bMarch50 (l:ℤ) (g+1))
      (wMarch50 (l:ℤ) (g+1)) (soloQ50 (l:ℤ) g) := by
    right
    refine ⟨rfl,by simp only [soloQ50];delayGeo51,by simp only [soloQ50,wMarch50];delayGeo51,
      by simp only [soloQ50,bMarch50];delayGeo51,(1,-1),by decide,g+3,by omega,
      by simp only [soloQ50];delayGeo51,?_⟩
    intro i lo hi clash
    rcases clash with a|a <;> simp only [bMarch50,wMarch50] at a <;> delayGeo51
  have p := march50 (n:=2*l+1) (i:=g+1) bd (by omega)
  have Q : soloQ50 (l:ℤ) g=dp51 (l:ℤ) g (3,1) := by simp [soloQ50];delayGeo51
  have W : wMarch50 (l:ℤ) (g+1)=dp51 (l:ℤ) g (-2,0) := by simp [wMarch50];delayGeo51
  have b : bMarch50 (l:ℤ) (g+1)=dp51 (l:ℤ) g (0,1) := by simp [bMarch50];delayGeo51
  have r : BMove (2*l+1) (wMarch50 (l:ℤ) (g+1)) (soloQ50 (l:ℤ) g)
      (bMarch50 (l:ℤ) (g+1)) (dp51 (l:ℤ) g (0,0)) := by
    rw [Q,W,b]
    exact ⟨by delayGeo51,by delayGeo51,by delayGeo51,by delayGeo51,
      Or.inr (centre_not_attacked (by delayGeo51))⟩
  have tail := p.queen q (by rw [Q];delayGeo51) r (by rw [Q];delayGeo51)
  simpa only [Q,W] using appendRoot50 (namedPrefix50 l (by omega) even) tail


theorem delayedEntry51 {n g : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (pos : 1≤g)
    (room : (g:ℤ)+7≤L) :
    LeadSafe49 n (g+2) (remain50 L g+1) (cap50 (g:ℤ))
      (lowWhite43 L) (westSeat43 L) (dp51 L g (-2,0)) (dp51 L g (0,0)) ∧
    Eligible42 n (remain50 L g+1) (dp51 L g (-2,0)) (dp51 L g (0,0)) .east ∧
    Eligible42 n (remain50 L g+1) (dp51 L g (-2,0)) (dp51 L g (0,0)) .south ∧
    L+4+((g+2:ℕ):ℤ)+((remain50 L g+1:ℕ):ℤ)=3*L-(g:ℤ)-1 := by
  have clk : (remain50 L g:ℤ)=2*L-2*(g:ℤ)-8 := by unfold remain50;omega
  refine ⟨?_,by delayGeo51,by delayGeo51,by omega⟩
  intro a _
  cases a <;> delayGeo51

#print axioms delayedEntry51

#print axioms delayFirstReply51
#print axioms delayLastReply51
#print axioms delayedOne51
#print axioms delayedTwo51
#print axioms rootDelay51
end OMA.S_oeis_a225551.SolLower51
