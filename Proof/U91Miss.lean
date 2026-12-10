import U91Trigger

namespace OMA.S_oeis_a225551.SolUpper91
open KnightRun SolLower45 SolLower90
open EdgeBridge (After)

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem roofBound91 {n k : ℕ} {a : Arm90} (flat : a.h=4) (ready : Ready91 n k a) :
    a.v≤10 ∧ (a.u-a.i=6 ∨ a.u-a.i=7) := by
  obtain ⟨g,mem,h,d,v,_,_,_⟩ := ready
  simp only [stations91,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [flat] at h d v <;> omega

theorem escortLeg91 {a b : Arm90}
    (leg : b=a.cross ∨ ∃ d e,Back90 a d e ∧ b=a.copy d e) : a.h=b.h ∧ b.v≤a.v := by
  rcases leg with rfl|⟨d,e,move,rfl⟩
  · exact ⟨rfl,le_rfl⟩
  · have v := (backCoords90 move).2.1
    exact ⟨rfl,by simp [Arm90.copy];omega⟩

theorem escortShape91 {n m : ℕ} {I U V : ℤ} {a b : Arm90}
    (trace : PlayedEscort90 n I U V m a b) : a.h=b.h ∧ b.v≤a.v := by
  induction trace with
  | nil a => exact ⟨rfl,le_rfl⟩
  | step _ _ _ leg _ ih =>
    have mov := escortLeg91 leg
    exact ⟨mov.1.trans ih.1,ih.2.trans mov.2⟩

/-- A real trace in which the current catalogue misses every state on
its actual clock. The parameter k is the unused clock at the endpoint,
so the real clock at the start of a segment with m moves is k+m. -/
inductive Missed91 (n : ℕ) (I U V : ℤ) (k : ℕ) : ℕ → Arm90 → Arm90 → Prop
  | nil {a} : ¬Ready91 n k a → Missed91 n I U V k 0 a a
  | step {m : ℕ} {a c z : Arm90} : ¬Ready91 n (k+(m+1)) a →
      ¬Dock90 I U V a → BMove n a.w a.q a.b c.b → WMove n a.w a.q c.b c.w c.q →
      (c=a.cross ∨ ∃ d e,Back90 a d e ∧ c=a.copy d e) →
      Missed91 n I U V k m c z → Missed91 n I U V k (m+1) a z

theorem prependHigh91 {n l m k : ℕ} {I U V : ℤ} {a b z : Arm90}
    (lead : PlayedEscort90 n I U V l a b) (high : b.h=4 ∧ 10<b.v)
    (tail : Missed91 n I U V k m b z) : Missed91 n I U V k (l+m) a z := by
  induction lead with
  | nil _ => simpa using tail
  | @step l a c b before black white leg prior ih =>
    have h := escortShape91 prior
    have g := escortLeg91 leg
    have no : ∀ j,¬Ready91 n j a := by
      intro j yes
      have low := (roofBound91 (by omega) yes).1
      omega
    rw [show l+1+m=l+m+1 by omega]
    exact .step (no _) before black white leg (ih high tail)

theorem oneMissed91 {n k : ℕ} {I U V : ℤ} {a b : Arm90}
    (p : PlayedEscort90 n I U V 1 a b) (pre : ¬Ready91 n (k+1) a)
    (post : ¬Ready91 n k b) : Missed91 n I U V k 1 a b := by
  cases p with
  | step no black white move rest =>
    cases rest
    exact .step pre no black white move (.nil post)

/-- The catalogue is sound, but is not a winning controller if installed
alone on top of row-10 escort steering: this real trace never triggers it. -/
theorem fullMissCounter91 {r : ℕ} (size : 2≤r) :
    Missed91 (4*r+15) (2*(r:ℤ)+6) 3 10 7 (6*r+8) (earlyArm90 (2*r+8)) (coldGate91 r 10) ∧
    upperT90 (4*r+15)-5=(6*r+8)+7 ∧
    BMove (4*r+15) (coldGate91 r 10).w (coldGate91 r 10).q (coldGate91 r 10).b (0,9) ∧
    ¬Win (4*r+15) 7 (coldGate91 r 10).w (coldGate91 r 10).q (0,9) := by
  have sized : 9≤(10:ℕ) ∧ 10≤2*r+6 := by omega
  obtain ⟨lead,last⟩ := fixedGateLead91 sized
  have high : (warmGate91 r 10).h=4 ∧ 10<(warmGate91 r 10).v := by
    simp [warmGate91]
  have pre : ¬Ready91 (4*r+15) 8 (warmGate91 r 10) :=
    fun yes=>not_lt_of_ge (roofBound91 high.1 yes).1 high.2
  have tail := oneMissed91 last pre (badRoofNotReady91 sized)
  have joined := prependHigh91 lead high tail
  have len : 6*r+17-10+1=6*r+8 := by omega
  have stops : Missed91 (4*r+15) (2*(r:ℤ)+6) 3 10 7 (6*r+8)
      (earlyArm90 (2*r+8)) (coldGate91 r 10) := by
    simpa [len] using joined
  have dead := fixedGateDead91 sized
  exact ⟨stops,by omega,dead.2.1,dead.2.2⟩

#print axioms roofBound91
#print axioms prependHigh91
#print axioms fullMissCounter91
end OMA.S_oeis_a225551.SolUpper91
