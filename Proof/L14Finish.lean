module
public import L14Lead
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower14
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10 SolLower11 SolLower12 SolLower13
set_option linter.unusedSimpArgs false

def SettledCredit (s : ℕ) (C : ℤ) (j z : ℕ) (w : P) : Prop :=
   (s:ℤ)+2-z-pathDebt (center s) w j≤C

def AxisPhase (s : ℕ) (h : Heading) (H C : ℤ) (j z : ℕ) (w q b : P) : Prop :=
  SettledCredit s C j z w ∨ ∃ m, StrictFence s h H C m j z w q b

abbrev Aligned (s : ℕ) (h : Heading) (H : ℤ) (w : P) :=
  UniqueLead (center s) w h ∧ H+2≤((axisFrame s h).toFun w).2

theorem freeAligned {s j : ℕ} {h : Heading} {H : ℤ} {w q b U Q : P}
    (g : Aligned s h H w) (mv : WMove (N s) w q b U Q)
    (p : pathDebt (center s) U (jStep j w U)=pathDebt (center s) w j) :
    Aligned s h H U := by
  rcases travelShape mv p with rfl|⟨adj,rad⟩
  · exact g
  · obtain ⟨step,inc⟩ := uniqueStep g.1 adj rad
    have d := axisDiff s h w U
    exact ⟨step,by have a := g.2; omega⟩

private theorem moveDebt {s j : ℕ} {w q b U Q : P}
    (mv : WMove (N s) w q b U Q) :
    pathDebt (center s) w j≤pathDebt (center s) U (jStep j w U) := by
  rcases mv with ⟨_,_,adj,_⟩|⟨rfl,_⟩
  · have ne := Ne.symm adj.1
    have d := spreadStep (A:=center s) adj
    simp only [jStep,if_neg ne,pathDebt,Nat.cast_add,Nat.cast_one]
    omega
  · simp [jStep]

structure AxisMate (s I Z₀ : ℕ) (a p c : P) (C : ℤ) (T : ℕ) where
  l : ℕ
  J : ℕ
  Z : ℕ
  w : P
  q : P
  b : P
  U : P
  Q : P
  history : PaidLine s I Z₀ a p c l J Z w q b
  start : Start (N s) w q b
  move : WMove (N s) w q b U Q
  check : Attacked U Q b
  noReply : ¬∃ f, BMove (N s) U Q b f
  cap : unpaid s J Z w b≤C
  spent : J+Z+1≤T

/-- An exit must be the actual next winning White move, not a king
move chosen merely because it would evade the fixed gate. Counters and
the positive reserve are those of the one selected black branch. -/
structure AxisExit (s I Z₀ : ℕ) (a p c : P) (h : Heading) (H C : ℤ) (T : ℕ) where
  l : ℕ
  J : ℕ
  Z : ℕ
  w : P
  q : P
  b : P
  U : P
  m : ℤ
  k : ℕ
  history : PaidLine s I Z₀ a p c l J Z w q b
  start : Start (N s) w q b
  gate : StrictFence s h H C m J Z w q b
  positive : 0<m
  unsettled : ¬SettledCredit s C J Z w
  move : WMove (N s) w q b U q
  charge : pathDebt (center s) w J < pathDebt (center s) U (jStep J w U)
  fails : ¬Aligned s h H U
  more : ∃ f, BMove (N s) U q b f
  tail : ∀ f, BMove (N s) U q b f → f≠q ∧ Win (N s) k U q f
  spent : J+Z+k+1≤T

/-- Iterate on the White winning strategy, choosing one actual reply.
Once the reserve settles, the remainder may use either piece freely.
The only unclosed outcome before that is a paid king departure. -/
theorem phaseWithHistory {s I Z₀ l j z k T : ℕ} {a p c w q b : P} {h : Heading} {H C : ℤ}
    (hist : PaidLine s I Z₀ a p c l j z w q b)
    (g : AxisPhase s h H C j z w q b)
    (st : Start (N s) w q b) (win : Win (N s) k w q b) (clock : j+z+k≤T) :
    Nonempty (AxisMate s I Z₀ a p c C T) ∨ Nonempty (AxisExit s I Z₀ a p c h H C T) := by
  induction k generalizing l j z w q b with
  | zero => exact win.elim
  | succ k ih =>
    obtain ⟨U,Q,mv,live,all⟩ := win
    have tick : jStep j w U+zStep z w U+k≤T := by
      by_cases same : U=w <;> simp [jStep,zStep,same] <;> omega
    by_cases closed : SettledCredit s C j z w
    · by_cases more : ∃ f, BMove (N s) U Q b f
      · obtain ⟨f,r⟩ := more
        obtain ⟨ne,next⟩ := all f r
        have new : SettledCredit s C (jStep j w U) (zStep z w U) U := by
          have d := moveDebt (j:=j) mv
          have a : z≤zStep z w U := by unfold zStep; split <;> omega
          unfold SettledCredit at *
          omega
        exact ih (.step hist mv r ne) (Or.inl new) (stepStart st mv r ne) next tick
      · have ck := live.resolve_right more
        have ed : Edge (N s) 0 b := by simpa [Edge,OnBoard] using st.2.2.1
        have deep : 0≤trueDepth (2*s+9) b := edgeIffDepth.mp ed
        have bound : unpaid s j z w b≤C := by unfold SettledCredit at closed; unfold unpaid; omega
        exact Or.inl ⟨⟨l,j,z,w,q,b,U,Q,hist,st,mv,ck,more,bound,by omega⟩⟩
    · have ⟨m,gate⟩ := g.resolve_left closed
      have positive : 0<m := by
        have floor := gate.1.floor
        have book := gate.1.budget
        unfold SettledCredit at closed
        omega
      by_cases good : Aligned s h H U
      · obtain ⟨f,r,caseQ|again⟩ := fenceStep gate.1 positive st mv good.2
        · exact ((all f r).1 caseQ).elim
        · obtain ⟨ne,next⟩ := all f r
          exact ih (.step hist mv r ne) (Or.inr ⟨_,again,good.1⟩) (stepStart st mv r ne) next tick
      · have charge : pathDebt (center s) w j < pathDebt (center s) U (jStep j w U) := by
          have nondecr := moveDebt (j:=j) mv
          by_contra h0
          have eq : pathDebt (center s) U (jStep j w U)=pathDebt (center s) w j := by omega
          exact good (freeAligned ⟨gate.2,gate.1.sep⟩ mv eq)
        have sameQ : Q=q := by
          rcases mv with ⟨eq,_⟩|⟨eq,_⟩
          · exact eq
          · subst U
            exact (good ⟨gate.2,gate.1.sep⟩).elim
        subst Q
        have more : ∃ f, BMove (N s) U q b f := by
          by_contra no
          have gm := realMateGeometry (by simp [N]) st mv (live.resolve_right no) no
          exact gm.2.1 rfl
        exact Or.inr ⟨⟨l,j,z,w,q,b,U,m,k,hist,st,gate,positive,closed,mv,charge,good,more,all,by omega⟩⟩

private theorem trueMateEdge {n : ℕ} {w q b U Q : P} (st : Start n w q b)
    (m : WMove n w q b U Q) (check : Attacked U Q b)
    (no : ¬∃ f, BMove n U Q b f) :
    ¬Edge n 1 b := by
  intro ed
  obtain ⟨_,qo,_,qb,wb,far,_⟩ := afterPlacement st m
  have sep : ¬SolRim20.covers U.1 U.2 b.1 b.2 := by
    simp [KAdj,abs_le,Prod.ext_iff,SolRim20.covers] at wb far ⊢
    omega
  have fit : SolRim20.depth n 1 b := by simpa [Edge,SolRim20.depth] using ed
  exact no (SolRim20.interiorCheckEscape qo qb sep fit check)

theorem axisMateBudget {s I Z₀ T r root : ℕ} {a p c : P} {C : ℤ}
    (e : AxisMate s I Z₀ a p c C T) (prefixCost : s+6≤r) (budget : r+T≤root) :
    3*((s:ℤ)+4)-1-C≤(root:ℤ) := by
  have g := realMateGeometry (n:=N s) (by simp [N]) e.start e.move e.check e.noReply
  rw [g.1] at g
  have edge := mateRoom e.start.1 e.start.2.2.1 (trueMateEdge e.start e.move e.check e.noReply) g.2.2
  have bill := terminalIdentity (r:=r) (j:=e.J) (z:=e.Z) (w:=e.w) edge.1
  have spend := e.spent
  have cap := e.cap
  have room := edge.2.1
  omega

#print axioms freeAligned
#print axioms phaseWithHistory
#print axioms axisMateBudget
end OMA.S_oeis_a225551.SolLower14


