import L80Meter
import L38AllQ

namespace OMA.S_oeis_a225551.SolLower80
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower68 SolLower70 SolLower71 SolLower74 SolLower76
open private prefixStart68 uniform68 from L68Root
open private changed41 from L41Rebate
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

local macro "g80g" : tactic =>
  `(tactic| (simp [below74,Cap38,Edge,OnBoard,DefenseLine,Prod.ext_iff,orig38,outer38,
    Apart,KAdj,abs_le,sideDist42,uf71,hot74,frame74] at * <;> omega))

/-- The first White choice and selected Black seat occur in the
indices. Nothing in the Bank phase can replace that actual prefix. -/
structure OneBill80 (n : ℕ) (L : ℤ) (k : ℕ) (W Q B : P45) where
  d : ℤ
  c : ℤ
  t : ℤ
  score : (2≤d ∧ d≤4) ∧ (1≤c ∧ c≤3) ∧ (0≤t ∧ t≤1 ∧ 2≤2*d-c-2*t)
  first : WMove n (0,0) (1,0) (orig38 L) W Q
  reply : BMove n W Q (orig38 L) B
  keepsQueen : B≠Q
  cut : EarlyCut74 n L d c W Q B k
  meter : Meter76 n cut.k cut.w cut.q cut.b (2*L+d-4-t-(cut.kingCount:ℤ)) (L-c-2-(cut.z:ℤ)) 1

theorem OneBill80.rootTime {n k : ℕ} {L : ℤ} {W Q B : P45} (a : OneBill80 n L k W Q B) :
    1+a.cut.kingCount+a.cut.z+a.meter.j+a.meter.z+a.meter.k=k+1 := by
  have t : a.cut.kingCount+a.cut.z+a.cut.k=k := a.cut.spent
  have u := a.meter.time
  omega

theorem OneBill80.actual {n k : ℕ} {L : ℤ} {W Q B : P45} (a : OneBill80 n L k W Q B) :
    RootLine38 n (0,0) (1,0) (orig38 L)
      ((if W=(0,0) then 0 else 1)+a.cut.kingCount+a.meter.j)
      ((if W=(0,0) then 1 else 0)+a.cut.z+a.meter.z)
      a.meter.w a.meter.q a.meter.b := by
  have rest := joinTrace70 (earlyPath74 a.cut) a.meter.path
  have p : RootLine38 n (0,0) (1,0) (orig38 L) (if W=(0,0) then 0 else 1) (if W=(0,0) then 1 else 0) W Q B := by
    rcases a.first with K|q
    · have nw : W≠(0,0) := fun e => K.2.2.1.1 e.symm
      have mv : WMove n (0,0) (1,0) (orig38 L) W (1,0) := K.1 ▸ a.first
      have r : BMove n W (1,0) (orig38 L) B := K.1 ▸ a.reply
      have nq : B≠(1,0) := K.1 ▸ a.keepsQueen
      have line : RootLine38 n (0,0) (1,0) (orig38 L) 1 0 W (1,0) B := .king .nil mv r nq
      simpa only [if_neg nw,K.1] using line
    · have mv : WMove n (0,0) (1,0) (orig38 L) (0,0) Q := q.1 ▸ a.first
      have r : BMove n (0,0) Q (orig38 L) B := q.1 ▸ a.reply
      have line : RootLine38 n (0,0) (1,0) (orig38 L) 0 1 (0,0) Q B :=
        .queen .nil mv (changed41 q.2.2.2.2) r a.keepsQueen
      simpa [q.1] using line
  simpa only [←Nat.add_assoc] using joinTrace70 p rest

theorem OneBill80.rootClock {n k : ℕ} {L : ℤ} {W Q B : P45} (a : OneBill80 n L k W Q B) :
    8*L+3*a.d-3*a.t-2*a.c-18+(a.cut.z:ℤ)≤3*((k+1:ℕ):ℤ)+(a.meter.p:ℤ) := by
  have u := a.meter.clock
  have t : a.cut.kingCount+a.cut.z+a.cut.k=k := a.cut.spent
  omega

theorem OneBill80.uniformClock {n k : ℕ} {L : ℤ} {W Q B : P45} (a : OneBill80 n L k W Q B) :
    8*L-16+(a.cut.z:ℤ)≤3*((k+1:ℕ):ℤ)+(a.meter.p:ℤ) := by
  have u := a.rootClock
  have s := a.score
  omega

theorem OneBill80.rootQuarter {n k : ℕ} {L C : ℤ} {W Q B : P45} (a : OneBill80 n L k W Q B)
    (h : 4*(a.meter.p:ℤ)≤3*(a.meter.z:ℤ)+C) :
    38*L+15*a.d-15*a.t-8*a.c-84+7*(a.cut.z:ℤ)≤15*((k+1:ℕ):ℤ)+C := by
  have u := a.meter.quarter C h
  have t : a.cut.kingCount+a.cut.z+a.cut.k=k := a.cut.spent
  omega

theorem OneBill80.uniformQuarter {n k : ℕ} {L C : ℤ} {W Q B : P45} (a : OneBill80 n L k W Q B)
    (h : 4*(a.meter.p:ℤ)≤3*(a.meter.z:ℤ)+C) :
    38*L-70+7*(a.cut.z:ℤ)≤15*((k+1:ℕ):ℤ)+C := by
  have u := a.rootQuarter h
  have s := a.score
  omega

abbrev OneClock80 (n : ℕ) (L : ℤ) (k : ℕ) (W Q B : P45) :=
  3*L-7≤((k+1:ℕ):ℤ) ∨ Nonempty (OneBill80 n L k W Q B)

/-- Use the old strong-score gate, but keep the ordinary donor and
the charged phase in one proof, rather than closing either alone. -/
theorem oneAfterFirst80 {n k : ℕ} {L d c t : ℤ} {W Q B : P45}
    (board : (n:ℤ)=2*L+1) (big : 4≤L)
    (score : (2≤d ∧ d≤4) ∧ (1≤c ∧ c≤3) ∧ (0≤t ∧ t≤1 ∧ 2≤2*d-c-2*t))
    (lead : W.1≤t ∧ W.2≤t) (m : WMove n (0,0) (1,0) (orig38 L) W Q)
    (rep : BMove n W Q (orig38 L) B) (nq : B≠Q)
    (pair : Pair38 n (2*L+d) (L+c) Q B) (win : Win n k W Q B) :
    OneClock80 n L k W Q B := by
  have low : below74 L d W := by g80g
  have pp : Pair38 n (2*L+d) (L+(c+((0:ℕ):ℤ))) Q B := by simpa using pair
  have exactCut := followThreshold74 board big score.1.1 lead
    (LowLine74.nil low : LowLine74 n L d W Q B 0 0 W Q B) rep.1 pp win
  rcases exactCut with wall|result
  · exact Or.inl (by omega)
  obtain ⟨y⟩ := result
  have x : EarlyCut74 n L d c W Q B k := by simpa only [Nat.zero_add] using y
  have tr := earlyPath74 x
  have caps := rootLineCaps38 tr
  have time : x.kingCount+x.z+x.k=k := x.spent
  have cross := x.above
  let e : ℤ := 2*L+d-4-t-(x.kingCount:ℤ)
  have edge : Edge n e x.w := by dsimp [e]; g80g
  have white : ∀ s, e≤sideDist42 n s x.w := uniform68.mp edge
  have st := prefixStart68 (stepStart (originalStart74 board big) m rep nq) tr
  by_cases z : 4≤L-c-(x.z:ℤ)
  · let F := frame74 L (c+(x.z:ℤ))
    have ff (s : Side42) : F s=L-c-2-(x.z:ℤ) := by simp [F,frame74,uf71]; omega
    have deep (s : Side42) : 2≤F s := by rw [ff]; omega
    have room : width45 n F := by simp [width45,F,frame74,uf71]; omega
    have eq : hot74 L (c+(x.z:ℤ))=(fun s => F s+1) := by
      funext s; rw [ff]; simp [hot74,uf71]; omega
    have hold := x.hot z
    rw [eq] at hold
    obtain ⟨b⟩ := meterOne80 (by omega) white (fun s => (ff s).ge) deep room hold st x.tail
    exact Or.inr ⟨⟨d,c,t,score,m,rep,nq,x,b⟩⟩
  · have dist := approachEnd42 (by omega : 2≤n) st (fun s _ => white s) x.tail
    dsimp [e] at dist
    exact Or.inl (by omega)

/-- On every legal first move Black picks a seat without using
the residual clock or the future White choices. The certificate
either captures immediately, or retains the original clock. -/
theorem everyFirstOne80 {n : ℕ} {L : ℤ} {W Q : P45}
    (board : (n:ℤ)=2*L+1) (big : 4≤L)
    (mv : WMove n (0,0) (1,0) (orig38 L) W Q) :
    ∃ B, BMove n W Q (orig38 L) B ∧
      (B=Q ∨ (B≠Q ∧ ∀ k : ℕ, Win n k W Q B → OneClock80 n L k W Q B)) := by
  rcases mv with king|queen
  · have eq := king.1
    subst Q
    have adj := king.2.2.1
    have cap : W.1≤1 ∧ W.2≤1 := by g80g
    have rep : BMove n W (1,0) (orig38 L) (outer38 L) :=
      ⟨by g80g,by g80g,by g80g,by g80g,Or.inr (centre_not_attacked (by g80g))⟩
    have noc : outer38 L≠(1,0) := by g80g
    exact ⟨_,rep,Or.inr ⟨noc,fun _ win =>
      oneAfterFirst80 (d:=4) (c:=3) (t:=1) board big (by decide) cap (Or.inl king) rep noc
        (outerPair38 (c:=1) board big (by decide)) win⟩⟩
  · have e := queen.1
    subst W
    rcases allQueenSeeds38 board big (Or.inr queen) with take|⟨B,d,c,dd,cc,score,rep,pair⟩
    · exact ⟨_,take,Or.inl rfl⟩
    · have h : B≠Q := by
        obtain ⟨_,_,_,off,_⟩ := pair
        intro e
        apply off
        subst B
        simp [DefenseLine]
      exact ⟨B,rep,Or.inr ⟨h,fun _ win =>
        oneAfterFirst80 (t:=0) board big ⟨dd,cc,by omega⟩ (by simp) (Or.inr queen) rep h pair win⟩⟩

theorem rootOneGate80 {n k : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 4≤L)
    (win : Win n (k+1) (0,0) (1,0) (orig38 L)) :
    3*L-7≤((k+1:ℕ):ℤ) ∨ ∃ W Q B, Nonempty (OneBill80 n L k W Q B) := by
  obtain ⟨W,Q,m,_,all⟩ := win
  obtain ⟨B,rep,take|⟨_,h⟩⟩ := everyFirstOne80 board big m
  · exact ((all _ rep).1 take).elim
  rcases h k (all _ rep).2 with long|meter
  · exact Or.inl long
  · exact Or.inr ⟨W,Q,B,meter⟩

#print axioms OneBill80.actual
#print axioms OneBill80.rootTime
#print axioms OneBill80.uniformClock
#print axioms OneBill80.uniformQuarter
#print axioms oneAfterFirst80
#print axioms everyFirstOne80
#print axioms rootOneGate80
end OMA.S_oeis_a225551.SolLower80
