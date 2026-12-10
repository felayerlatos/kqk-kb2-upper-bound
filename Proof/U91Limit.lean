import U91Miss

namespace OMA.S_oeis_a225551.SolUpper91
open KnightRun SolLower45 SolLower90

private theorem loosenGate91 {n j : ℕ} {I U v' v : ℤ} {a z : Arm90}
    (lo : v'≤v) (trace : PlayedEscort90 n I U v j a z) : PlayedEscort90 n I U v' j a z := by
  induction trace with
  | nil a => exact .nil a
  | step before black white leg _ ih =>
    exact .step (by simp only [Dock90,not_or] at before ⊢;omega) black white leg ih

/-- This requirement only limits South-oriented receivers for King
height four. The continuation may use a completely different test if
it can also trigger arbitrarily high or under a different orientation. -/
def RoofCap91 (test : ℕ → Arm90 → Prop) (H : ℤ) : Prop :=
  ∀ j a,a.h=4 → test j a → a.v≤H

/-- A legal trajectory with no activation of the proposed receiver.
The clock decreases by the number of actual White turns played. -/
inductive AvoidTest91 (test : ℕ → Arm90 → Prop) (n : ℕ) (I U V : ℤ) (k : ℕ) :
    ℕ → Arm90 → Arm90 → Prop
  | nil {a} : ¬test k a → AvoidTest91 test n I U V k 0 a a
  | step {j : ℕ} {a c z : Arm90} : ¬test (k+j+1) a →
      ¬Dock90 I U V a → BMove n a.w a.q a.b c.b → WMove n a.w a.q c.b c.w c.q →
      (c=a.cross ∨ ∃ d e,Back90 a d e ∧ c=a.copy d e) →
      AvoidTest91 test n I U V k j c z → AvoidTest91 test n I U V k (j+1) a z

private theorem aboveAvoid91 {test : ℕ→Arm90→Prop} {n j k : ℕ} {I U V H : ℤ} {a z : Arm90}
    (cap : RoofCap91 test H) (trace : PlayedEscort90 n I U V j a z)
    (high : z.h=4 ∧ H<z.v) : AvoidTest91 test n I U V k j a z := by
  induction trace with
  | nil _ => exact .nil (fun yes=>not_lt_of_ge (cap _ _ high.1 yes) high.2)
  | step before black white leg rest ih =>
    have last := escortShape91 rest
    have one := escortLeg91 leg
    exact .step (fun yes=>by have contra := cap _ _ (by omega) yes;omega)
      before black white leg (ih high)

/-- Adding any fixed finite collection of equally oriented roofs
alone cannot repair this steering. Choose V strictly above the cap;
the West gate is reached while the trace never enters the receiver.
This holds even if the controller's South gate was lower than V. -/
theorem cappedRoofObstruction91 {test : ℕ→Arm90→Prop} {r V : ℕ} {southGate : ℤ}
    (size : 9≤V ∧ V≤2*r+6) (cut : southGate≤(V:ℤ)) (cap : RoofCap91 test ((V:ℤ)-1)) :
    AvoidTest91 test (4*r+15) (2*(r:ℤ)+6) 3 southGate (V-3) (6*r+18-V)
      (earlyArm90 (2*r+8)) (coldGate91 r V) ∧
    upperT90 (4*r+15)-5=(6*r+18-V)+(V-3) ∧
    BMove (4*r+15) (coldGate91 r V).w (coldGate91 r V).q (coldGate91 r V).b (0,(V:ℤ)-1) ∧
    ¬Win (4*r+15) (V-3) (coldGate91 r V).w (coldGate91 r V).q (0,(V:ℤ)-1) := by
  have ends : (coldGate91 r V).h=4 ∧ (V:ℤ)-1<(coldGate91 r V).v := by
    simp [coldGate91]
  exact ⟨aboveAvoid91 cap (loosenGate91 cut (fixedGatePath91 size)) ends,fixedGateDead91 size⟩

#print axioms cappedRoofObstruction91
end OMA.S_oeis_a225551.SolUpper91
