module
public import L14Finish
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower14
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10 SolLower11 SolLower12 SolLower13
set_option linter.unusedSimpArgs false

def swapHeading : Heading → Heading
  | .xp => .yp | .xm => .ym | .yp => .xp | .ym => .xm

theorem lagSwap (A w : P) (h : Heading) :
    lag A.swap w.swap (swapHeading h)=lag A w h := by
  have r : spread A.swap w.swap=spread A w := by simp [spread,Prod.swap,max_comm]
  unfold lag
  rw [r]
  cases h <;> rfl

def HasUnique (A w : P) : Prop := ∃ h, UniqueLead A w h

/-- A binary reserve for loss of a genuinely live gate. Positive-radius
ties count one; the origin is conservatively assigned one as well. -/
noncomputable def tieReserve (A w : P) : ℤ := by
  classical
  exact if HasUnique A w then 0 else 1

theorem tieRange (A w : P) : 0≤tieReserve A w ∧ tieReserve A w≤1 := by
  unfold tieReserve
  split <;> omega

theorem freeTieDecreases {A w U : P} (adj : KAdj w U)
    (free : spread A U=spread A w+1) :
    tieReserve A U≤tieReserve A w := by
  classical
  have keep : HasUnique A w → HasUnique A U := by
    rintro ⟨h,old⟩
    exact ⟨h,(uniqueStep old adj free).1⟩
  unfold tieReserve
  by_cases h : HasUnique A w
  · simp [h,keep h]
  · simp only [h,if_false]
    split <;> omega

theorem liveBreachSpendsTie {A w U : P} {h : Heading} {H : ℤ}
    (adj : KAdj w U) (free : spread A U=spread A w+1) (rad : 0<spread A w)
    (old : Leads A w h) (sep : H+2≤along h w) (out : along h U<H+2) :
    tieReserve A U+1≤tieReserve A w := by
  classical
  have lost : ¬Leads A U h := freeBreach adj free sep out
  obtain ⟨k,_,kU⟩ := freeLossUnique rad adj free old lost
  have bef : ¬HasUnique A w := by
    rintro ⟨i,hi⟩
    have e := hi.2 h old
    subst i
    exact lost (uniqueStep hi adj free).1.1
  have aft : HasUnique A U := ⟨k,kU⟩
  simp [tieReserve,bef,aft]

/-- This is the exact leaf inequality for a proposed rank-based
remount, on a single pair of endpoints. In particular a recreated
tie consumes one king-credit before that credit can pay a floor loss. -/
theorem rankLedger {s j z J Z : ℕ} {w b U f : P} :
    unpaid s J Z U f+tieReserve (center s) U ≤ unpaid s j z w b+tieReserve (center s) w ↔
    trueDepth (N s) b-trueDepth (N s) f ≤
      ((Z:ℤ)-z)+(pathDebt (center s) U J-pathDebt (center s) w j)+
      tieReserve (center s) w-tieReserve (center s) U := by
  change unpaid s J Z U f+tieReserve (center s) U ≤ unpaid s j z w b+tieReserve (center s) w ↔
    trueDepth (2*s+9) b-trueDepth (2*s+9) f ≤ _
  unfold unpaid
  omega

private def opp : Heading → Heading
  | .xp => .xm | .xm => .xp | .yp => .ym | .ym => .yp

private theorem oppSign (h : Heading) (p : P) :
    along (opp h) p = -along h p := by
  cases h <;> simp [opp,along]

private theorem noOppAtRest {A w U : P} {h : Heading} (adj : KAdj w U)
    (old : Leads A w h) (r : 0<spread A w) (same : spread A U=spread A w) :
    ¬Leads A U (opp h) := by
  intro l
  have delta := kingAlong adj (opp h)
  rw [oppSign,oppSign] at delta
  unfold Leads lag at old l
  rw [oppSign,oppSign] at l
  omega

private theorem orthogonalPair {h k v : Heading}
    (kh : k≠h) (ko : k≠opp h) (vh : v≠h) (vo : v≠opp h) :
    v=k ∨ v=opp k := by
  cases h <;> cases k <;> cases v <;> simp [opp] at *

private theorem noOppTogether {A w : P} {h : Heading} (r : 0<spread A w) (a : Leads A w h) :
    ¬Leads A w (opp h) := by
  intro b
  unfold Leads lag at a b
  rw [oppSign,oppSign] at b
  omega

/-- A one-unit debt payment recreating a tie cannot at the same time
breach the old gate. While radius is unchanged, both new leaders
cannot lie on the remaining signed axis. -/
theorem equalRadiusRetie {A w U : P} {h : Heading} (adj : KAdj w U) (old : UniqueLead A w h)
    (pos : 0<spread A w) (same : spread A U=spread A w) (tie : ¬HasUnique A U) :
    Leads A U h ∧ along h U=along h w := by
  have keep : Leads A U h := by
    by_contra lost
    obtain ⟨k,lk⟩ := someLead A U
    have notOpp := noOppAtRest adj old.1 pos same
    have pos' : 0<spread A U := by omega
    apply tie
    refine ⟨k,lk,?_⟩
    intro v lv
    have hd : k≠h := by rintro rfl; exact lost lk
    have he : k≠opp h := by rintro rfl; exact notOpp lk
    have vd : v≠h := by rintro rfl; exact lost lv
    have ve : v≠opp h := by rintro rfl; exact notOpp lv
    rcases orthogonalPair hd he vd ve with e|e
    · exact e
    · subst v
      exact (noOppTogether pos' lk lv).elim
  have b := old.1
  refine ⟨keep,?_⟩
  unfold Leads lag at keep b
  omega

theorem retieKeepsGate {s j z : ℕ} {h : Heading} {H C m : ℤ} {w q b U : P}
    (g : StrictFence s h H C m j z w q b)
    (mv : WMove (N s) w q b U q)
    (rad : 0<spread (center s) w)
    (pay : pathDebt (center s) U (j+1)=pathDebt (center s) w j+1)
    (tied : ¬HasUnique (center s) U) :
    Leads (center s) U h ∧ ∃ f, BMove (N s) U q b f ∧
      Fence s (axisFrame s h) H C m (j+1) z U q f := by
  have adj := (sameQueenKing mv).1
  have same : spread (center s) U=spread (center s) w := by unfold pathDebt at pay; omega
  obtain ⟨active,coord⟩ := equalRadiusRetie adj g.2 rad same tied
  have oldGap := g.1.sep
  have diff := axisDiff s h w U
  have within : H+2≤((axisFrame s h).toFun U).2 := by omega
  have ne := Ne.symm adj.1
  obtain ⟨f,v,new⟩ := walk g.1.floor within g.1.pair
  refine ⟨active,(axisFrame s h).back f,(axisFrame s h).reply v,⟨g.1.floor,g.1.room,?_,within,?_⟩⟩
  · simpa only [(axisFrame s h).right] using new
  · have old := g.1.budget
    omega

/-- The earliest paid exit returned by the terminal search can
be resumed on the very same path when it is a one-credit re-tie.
The resulting fence is deliberately not asserted to be strict. -/
theorem retieExitResume {s I Z₀ T : ℕ} {a p c : P} {h : Heading} {H C : ℤ}
    (e : AxisExit s I Z₀ a p c h H C T)
    (rad : 0<spread (center s) e.w)
    (pay : pathDebt (center s) e.U (e.J+1)=pathDebt (center s) e.w e.J+1)
    (tied : ¬HasUnique (center s) e.U) :
    Leads (center s) e.U h ∧ ∃ f, BMove (N s) e.U e.q e.b f ∧
      PaidLine s I Z₀ a p c (e.l+1) (e.J+1) e.Z e.U e.q f ∧
      Fence s (axisFrame s h) H C e.m (e.J+1) e.Z e.U e.q f ∧
      Win (N s) e.k e.U e.q f := by
  obtain ⟨lead,f,r,gate⟩ := retieKeepsGate e.gate e.move rad pay tied
  obtain ⟨ne,win⟩ := e.tail f r
  have neq := Ne.symm (sameQueenKing e.move).1.1
  have history := PaidLine.step e.history e.move r ne
  exact ⟨lead,f,r,by simpa [jStep,zStep,neq] using history,gate,win⟩

theorem phaseBudgetOrExit {s I Z₀ l j z k T r root : ℕ} {a p c w q b : P}
    {h : Heading} {H C : ℤ}
    (hist : PaidLine s I Z₀ a p c l j z w q b)
    (g : AxisPhase s h H C j z w q b)
    (st : Start (N s) w q b) (win : Win (N s) k w q b) (clock : j+z+k≤T)
    (prefixCost : s+6≤r) (budget : r+T≤root) :
    3*((s:ℤ)+4)-1-C≤(root:ℤ) ∨ Nonempty (AxisExit s I Z₀ a p c h H C T) := by
  rcases phaseWithHistory hist g st win clock with mt|exit
  · obtain ⟨mate⟩ := mt
    exact Or.inl (axisMateBudget mate prefixCost budget)
  · exact Or.inr exit

#print axioms phaseBudgetOrExit
#print axioms retieExitResume
#print axioms lagSwap
#print axioms liveBreachSpendsTie
#print axioms rankLedger
#print axioms equalRadiusRetie
#print axioms retieKeepsGate
end OMA.S_oeis_a225551.SolLower14



