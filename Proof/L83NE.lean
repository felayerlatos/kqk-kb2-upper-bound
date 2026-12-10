import L83Funds
import L83Offers

namespace OMA.S_oeis_a225551.SolLower83
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower74 SolLower75 SolLower76 SolLower82
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1500000

local macro "g83n" : tactic =>
  `(tactic| (simp [loc72,pt71,diagC69,add45,sub45,OnBoard,KAdj,Apart,close57,abs_le,
     Prod.ext_iff,DefenseLine,sideDist42,uf71,floors45,below74,Cap38,orig38,width45] at * <;> omega))

theorem queenDepth83 {l p j k : ℕ} {s h : ℤ} {w q b Q : P45}
    (big : 9≤l) (hh : 3≤h ∧ h≤6) (sSmall : s≤0)
    (cap : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ)) (sum : 2*(l:ℤ)+s≤w.1+w.2)
    (deep : floors45 (2*l+1) (uf71 ((l:ℤ)-h+2)) b)
    (st : Start (2*l+1) w q b) (mv : WMove (2*l+1) w q b w Q)
    (all : ∀ f, BMove (2*l+1) w Q b f → f≠Q ∧ Win (2*l+1) k w Q f) :
    5*(l:ℤ)+2*s-h-3+2*(p:ℤ)≤2*((p+j+k:ℕ):ℤ) := by
  have oldNo := st.2.2.2.2.2.1
  have oldAway := st.2.2.2.2.2.2.1
  have sep : Apart w b := by g83n
  have no := (mv.resolve_left (fun m=>m.2.2.1.1 rfl)).2.2.2.1
  obtain ⟨f,rr,h⟩ := remountDepth83 (k:=k) big hh deep no sep
  obtain ⟨noc,tail⟩ := all f rr
  exact endDepth83 (p:=p) big (by omega) sSmall cap sum (h.resolve_left noc) (stepStart st mv rr noc) tail

/-- Already two Queen moves have been paid on the single
exceptional branch. Crossing by King can end the waiting phase.
An earlier third Queen move retains both previous payments. -/
theorem exceptionalNE83 {l j k : ℕ} {w b : P45} (big : 9≤l)
    (cap : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ)) (low : w.1+w.2≤2*(l:ℤ)-1)
    (seat : exception83 l b) (st : Start (2*l+1) w (xq83 l) b)
    (win : Win (2*l+1) k w (xq83 l) b) :
    5*(l:ℤ)-6≤2*((2+j+k:ℕ):ℤ) := by
  induction k generalizing j w b with
  | zero => exact win.elim
  | succ k ih =>
    obtain ⟨U,Q,m,_,all⟩ := win
    rcases m with K|qm
    · have same := K.1
      subst Q
      have step := K.2.2.1
      have Ucap : U.1≤((j+1:ℕ):ℤ) ∧ U.2≤((j+1:ℕ):ℤ) := by g83n
      have Um : U.1+U.2≤2*(l:ℤ)+1 := by g83n
      have apart : Apart U b := by have ne := K.2.2.2.2.1;have no := K.2.2.2.2.2;g83n
      by_cases still : U.1+U.2≤2*(l:ℤ)-1
      · obtain ⟨f,rr,no,phase⟩ := exceptionalAdvance83 big seat still
        have h := ih Ucap still phase (stepStart st (Or.inl K) rr no) (all f rr).2
        omega
      · obtain ⟨f,rr,no,box⟩ := exceptionCross83 (k:=k) big seat ⟨by omega,Um⟩ apart
        have h := endDepth83 (p:=2) (s:=0) big (by decide) (by decide) Ucap
          (by omega) box (stepStart st (Or.inl K) rr no) (all f rr).2
        omega
    · have same := qm.1
      subst U
      have mv : WMove (2*l+1) w (xq83 l) b w Q := Or.inr qm
      by_cases early : w.1+w.2≤2*(l:ℤ)-3
      · have inner : (1≤b.1 ∧ b.1+1<2*l+1) ∧ (1≤b.2 ∧ b.2+1<2*l+1) ∧
            Cap38 ((l:ℤ)+3) b ∧ 2*(l:ℤ)+2≤b.1+b.2 := by
          rcases seat with rfl|rfl <;> g83n
        rcases pairReset38 (w:=w) (D:=2*(l:ℤ)+2) qm.2.1 qm.2.2.2.1 inner.1 inner.2.1 inner.2.2.1 inner.2.2.2
            (Or.inl (by omega)) with take|⟨f,rr,pair⟩
        · exact ((all _ take).1 rfl).elim
        · have pair' : Pair38 (2*l+1) (2*(l:ℤ)+2) ((l:ℤ)+4) Q f := by
            simpa [add_assoc] using pair
          have below : below74 (l:ℤ) 2 w := by g83n
          have h := gatedPaidFund83 (p:=3) (extra:=0) big (by decide) (by decide) (by decide)
            (by decide) (by decide) cap below pair' (stepStart st mv rr (all f rr).1) (all f rr).2
          omega
      · have deep : floors45 (2*l+1) (uf71 ((l:ℤ)-5+2)) b := by
          rcases seat with rfl|rfl <;> intro a <;> cases a <;> g83n
        have h := queenDepth83 (p:=3) (s:= -2) (h:=5) big (by decide) (by decide) cap (by omega) deep st mv all
        omega

/-- Before crossing, alternate the two high-score replies. The
one slightly earlier inward seat is used only at the exact
2L-2 layer, where a Queen change needs a deeper pre-move seat.
All branches use one same additive White turn clock. -/
theorem regularNE83 {l j k : ℕ} {w b : P45} (big : 9≤l)
    (cap : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ)) (low : w.1+w.2≤2*(l:ℤ)-1)
    (m : normal83 l w b) (st : Start (2*l+1) w (q83 l) b)
    (win : Win (2*l+1) k w (q83 l) b) :
    5*(l:ℤ)-6≤2*((1+j+k:ℕ):ℤ) := by
  induction k generalizing j w b with
  | zero => exact win.elim
  | succ k ih =>
    obtain ⟨U,Q,mv,_,all⟩ := win
    rcases mv with K|qm
    · have same := K.1
      subst Q
      have step := K.2.2.1
      have Ucap : U.1≤((j+1:ℕ):ℤ) ∧ U.2≤((j+1:ℕ):ℤ) := by g83n
      have Um : U.1+U.2≤2*(l:ℤ)+1 := by g83n
      have apart : Apart U b := by have ne := K.2.2.2.2.1;have no := K.2.2.2.2.2;g83n
      by_cases still : U.1+U.2≤2*(l:ℤ)-1
      · obtain ⟨f,rr,no,phase⟩ := normalAdvance83 big m still
        have h := ih Ucap still phase (stepStart st (Or.inl K) rr no) (all f rr).2
        omega
      · obtain ⟨f,rr,no,box⟩ := mainCross83 (k:=k) big m ⟨by omega,Um⟩ apart
        have h := endDepth83 (p:=1) (s:=0) big (by decide) (by decide) Ucap
          (by omega) box (stepStart st (Or.inl K) rr no) (all f rr).2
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
        obtain ⟨B,whereB,eqB⟩ : ∃ B : P45, (B=(2,0) ∨ B=(1,1)) ∧ b=loc72 l B := by
          rcases seat with rfl|rfl
          · exact ⟨_,Or.inl rfl,rfl⟩
          · exact ⟨_,Or.inr rfl,rfl⟩
        subst b
        rcases earlyOffer83 big early whereB mv with ⟨Where,EQ⟩|answer
        · subst B
          subst Q
          have rr := replyLocal83 (l:=l) (a:=(2,0)) (q:=(4,1)) (f:=(3,-1)) (w:=w)
            (by g83n) (by decide) (apartSum83 (by g83n)) (by decide)
          have h := exceptionalNE83 big cap low (Or.inr rfl) (stepStart st mv rr.1 rr.2) (all _ rr.1).2
          omega
        · rcases answer with take|⟨d,c,f,dd,cc,weight,rr,pair⟩
          · exact ((all _ take).1 rfl).elim
          · have below : below74 (l:ℤ) d w := by have d' := dd.1;g83n
            have h := gatedPaidFund83 (p:=2) (extra:=0) big dd cc (by decide)
              (by decide) (by omega) cap below pair (stepStart st mv rr (all f rr).1) (all f rr).2
            omega
      · by_cases tight : w.1+w.2=2*(l:ℤ)-2
        · have deep : floors45 (2*l+1) (uf71 ((l:ℤ)-3+2)) b := by
            rcases m with ⟨rfl,bad⟩|rfl|⟨rfl,_⟩
            · exact (bad tight).elim
            · intro s; cases s <;> g83n
            · intro s; cases s <;> g83n
          have h := queenDepth83 (p:=2) (s:= -2) (h:=3) big (by decide) (by decide) cap (by omega) deep st mv all
          omega
        · have deep : floors45 (2*l+1) (uf71 ((l:ℤ)-4+2)) b := by
            rcases m with ⟨rfl,_⟩|rfl|⟨rfl,_⟩ <;> intro s <;> cases s <;> g83n
          have h := queenDepth83 (p:=2) (s:= -1) (h:=4) big (by decide) (by decide) cap (by omega) deep st mv all
          omega

theorem normalizedFirst83 {l : ℕ} (big : 9≤l) :
    BMove (2*l+1) (0,0) (q83 l) (orig38 (l:ℤ)) (a83 l) ∧ a83 l≠q83 l := by
  have rr := replyLocal83 (w:=(0,0)) (l:=l) (a:=(1,1)) (f:=(2,0)) (q:=(3,2))
    (by g83n) (by decide) (apartSum83 (by g83n)) (by decide)
  simpa [loc72,diagC69,add45,orig38] using rr

theorem neFirst83 {l k : ℕ} (big : 9≤l)
    (m : WMove (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (0,0) (q83 l))
    (all : ∀ f, BMove (2*l+1) (0,0) (q83 l) (orig38 (l:ℤ)) f →
      f≠q83 l ∧ Win (2*l+1) k (0,0) (q83 l) f) :
    5*(l:ℤ)-6≤2*((k+1:ℕ):ℤ) := by
  obtain ⟨rr,no⟩ := normalizedFirst83 big
  have here := stepStart (originalStart74 (L:=(l:ℤ)) (by omega) (by omega)) m rr no
  have h := regularNE83 (j:=0) big (by decide) (by omega) (Or.inl ⟨rfl,by simp;omega⟩)
    here (all _ rr).2
  omega

theorem neFirstOdd83 {l k : ℕ} (big : 9≤l) (odd : l%2=1)
    (m : WMove (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (0,0) (q83 l))
    (all : ∀ f, BMove (2*l+1) (0,0) (q83 l) (orig38 (l:ℤ)) f →
      f≠q83 l ∧ Win (2*l+1) k (0,0) (q83 l) f) :
    5*(l:ℤ)-5≤2*((k+1:ℕ):ℤ) := by
  have h := neFirst83 big m all
  omega

theorem reduceToKings83 {l k : ℕ} (big : 9≤l) (short : 2*((k+1:ℕ):ℤ)<5*(l:ℤ)-5)
    (enough : l%2=1 ∨ 2*((k+1:ℕ):ℤ)<5*(l:ℤ)-6)
    (win : Win (2*l+1) (k+1) (0,0) (1,0) (orig38 (l:ℤ))) :
    ∃ W, (W=(0,1) ∨ W=(1,1)) ∧ WMove (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) W (1,0) ∧
      ∀ f, BMove (2*l+1) W (1,0) (orig38 (l:ℤ)) f → f≠(1,0) ∧ Win (2*l+1) k W (1,0) f := by
  obtain ⟨W,Q,choice,m,all⟩ := reduceRootThree82 big short win
  rcases choice with ⟨rfl,ww⟩|⟨rfl,q⟩
  · exact ⟨W,ww,m,all⟩
  · subst Q
    change WMove (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (0,0) (q83 l) at m
    change ∀ f, BMove (2*l+1) (0,0) (q83 l) (orig38 (l:ℤ)) f →
      f≠q83 l ∧ Win (2*l+1) k (0,0) (q83 l) f at all
    rcases enough with odd|clock
    · have b := neFirstOdd83 big odd m all
      omega
    · have b := neFirst83 big m all
      omega

#print axioms queenDepth83
#print axioms regularNE83
#print axioms exceptionalNE83
#print axioms neFirst83
#print axioms neFirstOdd83
#print axioms reduceToKings83
end OMA.S_oeis_a225551.SolLower83
