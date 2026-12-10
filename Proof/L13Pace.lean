module
public import L12Depth
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower13
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10 SolLower11 SolLower12
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-- Zero debt at a bank endpoint is upward movement at full speed.
    The file bounds remember the bank's original starting file. -/
def Pace (s j : ℕ) (w : P) : Prop :=
  (s:ℤ)+5-j≤w.1 ∧ w.1≤(s:ℤ)+j+1 ∧ w.2=(s:ℤ)+j+4

theorem bankPace (s : ℕ) : Pace s 2 (W0 s) := by
  simp [Pace,tr] <;> omega

theorem paceZero {s j : ℕ} {w : P} (h : Pace s j w) :
    pathDebt (center s) w j=0 := by
  obtain ⟨lo,hi,y⟩ := h
  have side : |w.1-((s:ℤ)+4)|≤(j:ℤ) := by rw [abs_le];omega
  have row : |w.2-((s:ℤ)+4)|=(j:ℤ) := by
    rw [show w.2-((s:ℤ)+4)=(j:ℤ) by omega,abs_of_nonneg (by omega)]
  unfold pathDebt spread
  change (j:ℤ)-max |w.1-((s:ℤ)+4)| |w.2-((s:ℤ)+4)|=0
  rw [row,max_eq_right side]
  omega

theorem paceStep {s j : ℕ} {w q b U : P} (h : Pace s j w)
    (m : WMove (N s) w q b U q) :
    1≤pathDebt (center s) U (j+1) ∨ Pace s (j+1) U := by
  obtain ⟨xlo,xhi,y⟩:=h
  have step := (sameQueenKing m).1
  simp [KAdj,abs_le] at step
  by_cases advance : U.2=(s:ℤ)+(j:ℤ)+5
  · right
    unfold Pace
    omega
  · left
    have lim : spread (center s) U≤(j:ℤ) := by
      simp [spread,tr,max_le_iff,abs_le]
      omega
    unfold pathDebt
    omega

/-- Exit of a forward-only bridge into a real rear pair. No origin
    for the clock is chosen here. Negative caps can be retained. -/
def SeatReady (s j : ℕ) (w q b : P) : Prop :=
  ∃ H C m : ℤ, C≤0 ∧ Rear s H C m j 3 w q b

/-- Bounded amount of NEW geometry to negotiate. On the live
    branch every forward zero-debt white king is quantified.
    Paid kings and queen moves leave through the common interface. -/
def Walkway (s : ℕ) : ℕ → ℕ → P → P → P → Prop
  | 0, j,w,q,b => SeatReady s j w q b
  | fuel+1,j,w,q,b => SeatReady s j w q b ∨
      (Pace s j w ∧ Edge (N s) ((s:ℤ)-1) b ∧ b≠q ∧
        ∀ U, WMove (N s) w q b U q → Pace s (j+1) U →
          ∃ f, BMove (N s) U q b f ∧ (f=q ∨ Walkway s fuel (j+1) U q f))

theorem walkwayRear {s fuel j : ℕ} {w q b : P} (g : SeatReady s j w q b) :
    Walkway s fuel j w q b := by
  cases fuel with
  | zero => exact g
  | succ _ => exact Or.inl g

/-- Pair arithmetic shared by all the forward bridges. -/
theorem finishRow {s j : ℕ} {w q b a : P} {H C m : ℤ}
    (pace : Pace s j w) (cap : C≤0) (floor : 0≤m) (space : 2*m+2≤(N s:ℕ))
    (funds : (s:ℤ)+2-m-3≤C) (gap : H+2≤w.2)
    (bD : Edge (N s) m b) (aD : Edge (N s) m a)
    (bY : b.2≤H) (aY : a.2≤H) (adj : KAdj b a)
    (offB : ¬DefenseLine q b) (offA : ¬DefenseLine q a) : SeatReady s j w q b := by
  have zero := paceZero pace
  have h := pace.2.2
  refine ⟨H,C,m,cap,⟨⟨floor,space,?_,gap,by omega⟩,by omega,funds⟩⟩
  exact ⟨a,bD,bY,offB,adj,aD,aY,offA⟩

def Reissued (s j z : ℕ) (w q b : P) : Prop :=
  ∃ a : Axis4, ∃ H m : ℤ, Fence s (coreFrame (N s) a) H 0 m j z w q b

/-- On an actual same-clock line, the live bridge has a legal
    response to each white placement. On exit the same actual
    reply carries the new pair and the new clock. When a rear pair
    is already ready, turn to lower12's rearWithin/rearReverse. -/
theorem walkwayReply {s fuel l j : ℕ} {w q b U Q : P} (big : 2≤s)
    (span : Walkway s fuel j w q b)
    (hist : PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) l j 3 w q b)
    (st : Start (N s) w q b) (mv : WMove (N s) w q b U Q) :
    SeatReady s j w q b ∨ ∃ f, BMove (N s) U Q b f ∧ (f=Q ∨
      PaidLine s 2 1 (W0 s) (Q0 s) (B0 s) (l+1) (jStep j w U) (zStep 3 w U) U Q f ∧
       (Reissued s (jStep j w U) (zStep 3 w U) U Q f ∨
        ∃ k, k<fuel ∧ zStep 3 w U=3 ∧ Walkway s k (jStep j w U) U Q f)) := by
  cases fuel with
  | zero => exact Or.inl span
  | succ n =>
    rcases span with ready|⟨pace,deep,_,forward⟩
    · exact Or.inl ready
    · right
      have move := mv
      have room : 2*((s:ℤ)-1)+2≤(N s:ℕ) := by unfold N;omega
      rcases move with ⟨eq,_,adj,_,_⟩|⟨eq,_⟩
      · subst Q
        have distinct := Ne.symm adj.1
        rcases paceStep pace mv with cost|next
        · have bill : Bill s (j+1) 3 U 0 ((s:ℤ)-1-1) := by unfold Bill;omega
          obtain ⟨f,r,cap|⟨a,g⟩⟩ := hinge st mv deep (by omega) room bill
          · exact ⟨f,r,Or.inl cap⟩
          · have ne : f≠q := by intro eq;subst f;exact g.pair.choose_spec.2.2.1 (Or.inl rfl)
            exact ⟨f,r,Or.inr ⟨PaidLine.step hist mv r ne,
              Or.inl ⟨a,_,_,by simpa [jStep,zStep,distinct] using g⟩⟩⟩
        · obtain ⟨f,r,cap|g⟩ := forward U mv next
          · exact ⟨f,r,Or.inl cap⟩
          · -- All live or final seats of a walkway are non-captures.
            have ne : f≠q := by
              intro eq
              subst f
              cases n with
              | zero =>
                obtain ⟨H,C,m,_,r⟩ := g
                exact r.fence.pair.choose_spec.2.2.1 (Or.inl rfl)
              | succ n =>
                rcases g with ⟨H,C,m,_,r⟩|⟨_,_,ne,_⟩
                · exact r.fence.pair.choose_spec.2.2.1 (Or.inl rfl)
                · exact ne rfl
            exact ⟨f,r,Or.inr ⟨PaidLine.step hist mv r ne,
              Or.inr ⟨n,by omega,by simp [zStep,distinct],by simpa [jStep,distinct] using g⟩⟩⟩
      · subst U
        have zero := paceZero pace
        have bill : Bill s j 4 w 0 ((s:ℤ)-1-1) := by unfold Bill;omega
        obtain ⟨f,r,cap|⟨a,g⟩⟩ := hinge st mv deep (by omega) room bill
        · exact ⟨f,r,Or.inl cap⟩
        · have ne : f≠Q := by intro eq;subst f;exact g.pair.choose_spec.2.2.1 (Or.inl rfl)
          exact ⟨f,r,Or.inr ⟨PaidLine.step hist mv r ne,
            Or.inl ⟨a,_,_,by simpa [jStep,zStep] using g⟩⟩⟩

#print axioms paceStep
#print axioms walkwayReply
end OMA.S_oeis_a225551.SolLower13
