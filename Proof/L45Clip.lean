import L45Meter

namespace OMA.S_oeis_a225551.SolLower45
open KnightRun Shared SolLower1 SolLower41 SolLower42
set_option linter.unnecessarySeqFocus false

noncomputable def clipQueen45 (n : ℕ) (F : R45) (b : P45) : R45 :=
    fun s => max 0 (afterQueen45 n F b s)

theorem clipSide45 (n : ℕ) (F : R45) (b : P45) (s : Side42) :
    (F s≤1 → clipQueen45 n F b s=0) ∧
      (2≤F s → clipQueen45 n F b s=afterQueen45 n F b s) := by
  obtain ⟨nonneg,up⟩ := repairRange45 n F b s
  unfold clipQueen45 afterQueen45
  exact ⟨fun h => max_eq_left (by omega),fun h => max_eq_right (by omega)⟩

/-- A promised face may have thinned to zero without stopping the
other three books. What this particular reset really needs on that
face is two *actual* squares from the true edge, not two promised
squares. A future King segment may lose those physical squares. -/
theorem clippedFrame45 {n k : ℕ} {F : R45} {w q b : P45}
    (nonneg : ∀ s, 0≤F s) (room : width45 n F) (front : floors45 n F b)
    (real : ∀ s, 2≤sideDist42 n s b) (nq : q≠b) (apart : Apart w b) :
    ∃ f, BMove n w q b f ∧
      (f=q ∨ Keep45 n (floors45 n (clipQueen45 n F b)) q k w f ∧
        (∀ s, clipQueen45 n F b s+1≤sideDist42 n s f)) := by
  have geom : ∀ s, 0≤clipQueen45 n F b s := fun _ => le_max_left _ _
  have down (s : Side42) : clipQueen45 n F b s≤F s := by
    have r := (repairRange45 n F b s).1
    unfold clipQueen45 afterQueen45
    exact max_le (nonneg s) (by omega)
  have wide : width45 n (clipQueen45 n F b) := by
    have a := down .west
    have z := down .east
    have c := down .south
    have f := down .north
    unfold width45 at room ⊢
    omega
  have inBefore : floors45 n (fun s=>clipQueen45 n F b s+2) b := by
    intro s
    have p := stockQueen45 front s
    have d := real s
    by_cases a : 0≤afterQueen45 n F b s
    · simpa [clipQueen45,max_eq_right a] using p
    · simpa [clipQueen45,max_eq_left (by omega : afterQueen45 n F b s≤0)] using d
  obtain ⟨f,r,reply⟩ := remount45 geom wide inBefore nq apart
  refine ⟨f,r,reply.imp id (fun held => ⟨held,?_⟩)⟩
  intro s
  have p := inBefore s
  have h : clipQueen45 n F b s+2≤sideDist42 n s b := p
  have d := (abs_le.mp (kingSide42 (n:=n) s r.2.1)).2
  omega

#print axioms clipSide45
#print axioms clippedFrame45
end OMA.S_oeis_a225551.SolLower45
