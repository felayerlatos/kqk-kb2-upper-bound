import U91Miss

namespace OMA.S_oeis_a225551.SolUpper91
open KnightRun Shared SolLower45 SolLower90

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-- On a transverse answer spend the same King turn, but alternate two
files near West instead of committing the King to East. The black menu
is unchanged as long as the queen roof retains the certified clearance. -/
def westBank91 (a : Arm90) : Arm90 := {a with i:=if a.south then 5 else 4}

local macro "westStep91" : tactic =>
  `(tactic| (simp [westBank91,Arm90.w,Arm90.q,Arm90.b,Arm90.cross,Arm90.copy,Arm90.fit,
    OnBoard,KAdj,abs_le,Prod.ext_iff,Back90,coldGate91] at * <;> omega))

theorem westFits91 {n : ℕ} {a : Arm90} (size : 6≤n) (good : a.fit n) : (westBank91 a).fit n := by
  rcases a with ⟨i,h,u,v,s⟩
  cases s <;> westStep91

theorem westSameReplies91 {n : ℕ} {a : Arm90} {f : P45}
    (size : 6≤n) (good : a.fit n) :
    BMove n (westBank91 a).w (westBank91 a).q (westBank91 a).b f ↔ BMove n a.w a.q a.b f := by
  rw [armedReplies90 (westFits91 size good),armedReplies90 good]
  rfl

private theorem westBankCross91 {n : ℕ} {a : Arm90} (size : 6≤n) (good : a.fit n) :
    WMove n (westBank91 a).w (westBank91 a).q (westBank91 a.cross).b
      (westBank91 a.cross).w (westBank91 a.cross).q := by
  rcases a with ⟨i,h,u,v,s⟩
  cases s
  all_goals
    left
    exact ⟨rfl,by westStep91,by westStep91,by westStep91,by westStep91,by westStep91⟩

inductive WestTrace91 (n : ℕ) : ℕ → Arm90 → Arm90 → Prop
  | nil (a) : WestTrace91 n 0 a a
  | step {m : ℕ} {a c z : Arm90} : BMove n a.w a.q a.b c.b →
      WMove n a.w a.q c.b c.w c.q → WestTrace91 n m c z → WestTrace91 n (m+1) a z

/-- Every old path lifts with the very same Black choices and time,
not just the adverse example. Old docking is used only to certify
king clearance along the lifted path, not to force a new finish. -/
theorem westReplay91 {n m : ℕ} {I V : ℤ} {a z : Arm90} (size : 6≤n) (iroom : I<n)
    (height : 9≤V) (start : a.fit n) (flat : a.h=4)
    (path : PlayedEscort90 n I 3 V m a z) : WestTrace91 n m (westBank91 a) (westBank91 z) := by
  induction path with
  | nil _ => exact .nil _
  | @step m a c z before black white shape rest ih =>
    have menu : BMove n (westBank91 a).w (westBank91 a).q (westBank91 a).b (westBank91 c).b :=
      (westSameReplies91 size start).2 black
    simp only [Dock90,not_or] at before
    rcases shape with rfl|⟨d,e,use,rfl⟩
    · have newFit := (kingOnCross90 start (by omega : a.i+1<n)).2
      exact .step menu (westBankCross91 size start) (ih newFit flat)
    · have u : 4≤a.u := by omega
      have v : a.h+6≤a.v := by omega
      obtain ⟨newWhite,_⟩ := queenOnBack90 (westFits91 size start) use u v
      have newFit := (queenOnBack90 start use u v).2
      exact .step menu newWhite (ih newFit flat)

theorem westBankReceipt91 {r V : ℕ} (size : 9≤V ∧ V≤2*r+6) :
    WestTrace91 (4*r+15) (6*r+18-V) (earlyArm90 (2*r+8)) (westBank91 (coldGate91 r V)) ∧
    upperT90 (4*r+15)-5=(6*r+18-V)+(V-3) := by
  have fit : (earlyArm90 (2*r+8)).fit (4*r+15) := by
    simp [earlyArm90,Arm90.fit,Arm90.w,OnBoard]
    omega
  exact ⟨westReplay91 (by omega) (by omega) (by omega) fit rfl (fixedGatePath91 size),
    (fixedGateDead91 size).1⟩

theorem bankWestMenu91 {r V : ℕ} (size : 9≤V ∧ V≤2*r+6) (f : P45) :
    let a := westBank91 (coldGate91 r V)
    BMove (4*r+15) a.w a.q a.b f ↔ f=(2,(V:ℤ)-2) ∨ f=(0,(V:ℤ)-2) ∨ f=(0,(V:ℤ)-1) := by
  dsimp only
  have fits : (westBank91 (coldGate91 r V)).fit (4*r+15) := by westStep91
  rw [armedReplies90 fits]
  rcases f with ⟨x,y⟩
  constructor
  · rintro (a|⟨d,e,c,b⟩) <;> westStep91
  · intro e
    rcases e with eq|eq|eq
    · exact Or.inl (by westStep91)
    · exact Or.inr ⟨1,1,by westStep91,by westStep91⟩
    · exact Or.inr ⟨1,0,by westStep91,by westStep91⟩

/-- On either real West reply the clock now suffices without an extra
prep turn. The remaining transverse reply is a separate obligation. -/
theorem bankWestEdge91 {r V : ℕ} {y : ℤ} (size : 9≤V ∧ V≤2*r+6)
    (trueWest : 0≤y ∧ y≤(V:ℤ)-1) :
    let a := westBank91 (coldGate91 r V)
    Win (4*r+15) (V-3) a.w a.q (0,y) := by
  dsimp only
  have more : V-4+1=V-3 := by omega
  have rail := genuineWestGate90 (n:=4*r+15) (k:=V-4) (i:=5) (v:=(V:ℤ))
    (by omega) trueWest (by omega)
  simpa [more,westBank91,coldGate91,Arm90.w,Arm90.q] using rail

#print axioms westSameReplies91
#print axioms westReplay91
#print axioms westBankReceipt91
#print axioms bankWestMenu91
#print axioms bankWestEdge91
end OMA.S_oeis_a225551.SolUpper91
