module
public import L10Relay
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower11
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10
set_option linter.unusedSimpArgs false

abbrev P := P4

private theorem framedDepth {n : ℕ} {g : ℤ} {b : P} (axis : Axis4)
    (deep : Edge n g b) : Edge n g ((coreFrame n axis).toFun b) := by
  cases axis <;>
    simp [Edge,coreFrame,Frame4.identity,Frame4.transpose,Frame4.mirror,
      Frame4.chain,DeepArrival.FileMirror.rot] at deep ⊢ <;> omega

private theorem signedAxis {n : ℕ} {W b : P} (away : Apart W b) :
    ∃ axis : Axis4, ((coreFrame n axis).toFun b).2+2≤((coreFrame n axis).toFun W).2 := by
  rcases away with c|c|c|c
  · refine ⟨.west,?_⟩
    simp [coreFrame,Frame4.identity,Frame4.transpose,Frame4.mirror,
      Frame4.chain,DeepArrival.FileMirror.rot]; omega
  · exact ⟨.east,c⟩
  · refine ⟨.south,?_⟩
    simp [coreFrame,Frame4.identity,Frame4.transpose,Frame4.mirror,
      Frame4.chain,DeepArrival.FileMirror.rot]; omega
  · exact ⟨.north,c⟩

/-- Exact residual-depth test. The clock in a handoff is that of
    the new White state, not the previous gate or an alternative reply. -/
def Bill (s J Z : ℕ) (W : P) (C k : ℤ) : Prop :=
  (s:ℤ)+2-k-Z-pathDebt (center s) W J≤C

/-- A change of axis after any actual White placement. The loss is
    one unit relative to the old black square's certified depth.
    It uses no assumption about the old pair, which may no longer fit.
    The returned Black reply carries both the new geometry and bill. -/
theorem hinge {s J Z : ℕ} {m C : ℤ} {w q b W Q : P}
    (st : Start (N s) w q b) (move : WMove (N s) w q b W Q)
    (deep : Edge (N s) m b) (pos : 0<m) (wide : 2*m+2≤(N s:ℕ))
    (bill : Bill s J Z W C (m-1)) :
    ∃ f, BMove (N s) W Q b f ∧
      (f=Q ∨ ∃ a : Axis4, Fence s (coreFrame (N s) a)
        ((coreFrame (N s) a).toFun b).2 C (m-1) J Z W Q f) := by
  obtain ⟨a,gap⟩ := signedAxis (n:=N s) (legalFar st move)
  let F := coreFrame (N s) a
  change 2*m+2≤(2*s+9:ℕ) at wide
  have ed : Edge (N s) m (F.toFun b) := framedDepth a deep
  have sep : (F.toFun b).2+2≤(F.toFun W).2 := gap
  have dif := (afterPlacement st move).2.2.2.1
  have ne : F.toFun Q≠F.toFun b := by
    intro eq
    exact dif (by simpa only [F.left] using congrArg F.back eq)
  obtain ⟨x,r,cap|pair⟩ := reset (by omega) wide ed (le_refl _) sep ne
  · refine ⟨F.back x,F.reply r,Or.inl ?_⟩
    rw [cap,F.left]
  · refine ⟨F.back x,F.reply r,Or.inr ⟨a,?_⟩⟩
    change Fence s F (F.toFun b).2 C (m-1) J Z W Q (F.back x)
    exact ⟨by omega,by omega,by simpa only [F.right] using pair,sep,bill⟩

theorem fenceCurrentDepth {s j z : ℕ} {F : Frame4 (N s)} {H C m : ℤ}
    {w q b : P} (old : Fence s F H C m j z w q b) : Edge (N s) m b := by
  simpa only [F.left] using F.depth (pairDepth old.pair)

/-- The actual preceding fence provides one certified-depth source.
    Repeated uses do not create free units: the new bill is checked
    every time, with its own counters and optional smaller cap. -/
theorem hingeFromFence {s j z J Z : ℕ} {F : Frame4 (N s)} {H C C' m : ℤ}
    {w q b W Q : P} (old : Fence s F H C m j z w q b) (pos : 0<m)
    (st : Start (N s) w q b) (mv : WMove (N s) w q b W Q)
    (bill : Bill s J Z W C' (m-1)) :
    ∃ f, BMove (N s) W Q b f ∧
      (f=Q ∨ ∃ a : Axis4, Fence s (coreFrame (N s) a)
        ((coreFrame (N s) a).toFun b).2 C' (m-1) J Z W Q f) :=
  hinge st mv (fenceCurrentDepth old) pos old.room bill

/-- One new queen move pays one layer even when changing the axis,
    with no assumption that the old pair survives the new queen ray. -/
theorem hingeQueen {s j z : ℕ} {F : Frame4 (N s)} {H C m : ℤ}
    {w q b Q : P} (old : Fence s F H C m j z w q b) (pos : 0<m)
    (st : Start (N s) w q b) (mv : WMove (N s) w q b w Q) :
    ∃ f, BMove (N s) w Q b f ∧
      (f=Q ∨ ∃ a : Axis4, Fence s (coreFrame (N s) a)
        ((coreFrame (N s) a).toFun b).2 C (m-1) j (z+1) w Q f) := by
  apply hingeFromFence old pos st mv
  have oldBill := old.budget
  unfold Bill
  omega

/-- When the new king move earns enough real credit, the same
    hinge closes the crossing. This is also the reverse-turn test.
    Surplus from before the move is represented explicitly by the bill. -/
theorem hingeKing {s j z : ℕ} {F : Frame4 (N s)} {H C D m : ℤ}
    {w q b W : P} (old : Fence s F H C m j z w q b) (pos : 0<m)
    (st : Start (N s) w q b) (mv : WMove (N s) w q b W q)
    (credit : 1+C-D≤pathDebt (center s) W (j+1)-pathDebt (center s) w j) :
    ∃ f, BMove (N s) W q b f ∧
      (f=q ∨ ∃ a : Axis4, Fence s (coreFrame (N s) a)
        ((coreFrame (N s) a).toFun b).2 D (m-1) (j+1) z W q f) := by
  apply hingeFromFence old pos st mv
  have oldBill := old.budget
  unfold Bill
  omega

#print axioms hinge
#print axioms hingeFromFence
#print axioms hingeQueen
#print axioms hingeKing
end OMA.S_oeis_a225551.SolLower11
