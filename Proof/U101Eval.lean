import U101Data

namespace OMA.S_oeis_a225551.SolUpper101
open KnightRun SolUpper100 StraightTurn
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def wantBase101 (x y : ℕ) : Prop :=
  1≤x ∧ x≤17 ∧ 1≤y ∧ y≤13 ∧ (x:ℤ)-(y:ℤ)≠4 ∧
    ¬ ((x=4 ∧ 3≤y) ∨ (x=5 ∧ 4≤y))

instance (x y : ℕ) : Decidable (wantBase101 x y) := by
  unfold wantBase101
  infer_instance

def getRoot101 (x y : ℕ) : ℕ :=
  baseIndices101[x*14+y]?.getD baseCount101

def checkRoot101 (x y : ℕ) : Bool :=
  if wantBase101 x y then
    match baseRead101 (getRoot101 x y) with
    | none => false
    | some a => decide (a.w=(14,15) ∧ a.q=(18,14) ∧ a.b=((x:ℤ),(y:ℤ)) ∧ a.k≤27)
  else true

def packedBaseOK101 : Bool :=
  verifyInterval101 baseBook101 baseCount101 0 baseCount101 &&
    (List.range 18).all (fun x => (List.range 14).all (checkRoot101 x))

/-- Concrete large-certificate evaluation only. The soundness argument
and the parameterized rim moves are separate kernel-checked lemmas. -/
theorem packedBaseChecked101 : packedBaseOK101=true := by
  native_decide


#print axioms packedBaseChecked101
end OMA.S_oeis_a225551.SolUpper101
