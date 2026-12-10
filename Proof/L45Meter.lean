import L45Rect

namespace OMA.S_oeis_a225551.SolLower45
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower44
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

open Classical in
noncomputable def repair45 (n : ℕ) (F : R45) (b : P45) (s : Side42) : ℤ :=
  if F s+1≤sideDist42 n s b then 0 else 1

noncomputable def afterQueen45 (n : ℕ) (F : R45) (b : P45) : R45 :=
  fun s => F s-1-repair45 n F b s

theorem repairRange45 (n : ℕ) (F : R45) (b : P45) (s : Side42) :
    0≤repair45 n F b s ∧ repair45 n F b s≤1 := by
  unfold repair45
  split <;> decide

theorem noRepair45 {n : ℕ} {F : R45} {b : P45} {s : Side42}
    (h : F s+1≤sideDist42 n s b) : repair45 n F b s=0 := by
  simp [repair45,h]

/-- Credit one per Queen on *each* face. The extra debit is precisely
the face on which the actual old seat has no one-layer reserve. -/
theorem stockQueen45 {n : ℕ} {F : R45} {b : P45}
    (h : floors45 n F b) :
    floors45 n (fun s => afterQueen45 n F b s+2) b := by
  intro s
  have t := h s
  by_cases one : F s+1≤sideDist42 n s b
  · simp [afterQueen45,repair45,one] <;> omega
  · simp [afterQueen45,repair45,one] <;> omega

theorem widthQueen45 {n : ℕ} {F : R45} {b : P45} (h : width45 n F) :
    width45 n (afterQueen45 n F b) := by
  have w := (repairRange45 n F b .west).1
  have e := (repairRange45 n F b .east).1
  have s := (repairRange45 n F b .south).1
  have p := (repairRange45 n F b .north).1
  unfold width45 at h ⊢
  simp only [afterQueen45]
  omega

theorem freshQueen45 {n : ℕ} {F : R45} {w q b B : P45}
    (front : floors45 n F b) (move : BMove n w q b B) :
    ∀ s, afterQueen45 n F b s+1≤sideDist42 n s B := by
  intro s
  have z : afterQueen45 n F b s+2≤sideDist42 n s b := stockQueen45 front s
  have v := (abs_le.mp (kingSide42 (n:=n) s move.2.1)).2
  omega

/-- All active reservations share a single legal actual reply. If
the next turn is another Queen, every face has a tangible layer
already in the bank; the repair charge cannot recur then. -/
theorem queenFrame45 {n k : ℕ} {F : R45} {w q b : P45}
    (mature : ∀ s, 2≤F s) (room : width45 n F) (front : floors45 n F b)
    (nq : q≠b) (apart : Apart w b) :
    ∃ f, BMove n w q b f ∧
      (f=q ∨ Keep45 n (floors45 n (afterQueen45 n F b)) q k w f ∧
        (∀ s, afterQueen45 n F b s+1≤sideDist42 n s f)) := by
  have nn : ∀ s, 0≤afterQueen45 n F b s := by
    intro s
    have up := (repairRange45 n F b s).2
    have ba := mature s
    unfold afterQueen45
    omega
  obtain ⟨f,r,ans⟩ := remount45 nn (widthQueen45 room) (stockQueen45 front) nq apart
  exact ⟨f,r,ans.imp id (fun h => ⟨h,freshQueen45 front r⟩)⟩

def receipt45 (n : ℕ) (t : ℤ) (F : R45) (w : P45) (s : Side42) : ℤ :=
  paid44 n t w s+F s

theorem receiptKing45 {n : ℕ} {F : R45} {t : ℤ} {w q b U Q : P45}
    (s : Side42) (m : WMove n w q b U Q) :
    receipt45 n t F w s≤receipt45 n (t+1) F U s := by
  unfold receipt45
  have a := keepWhiteBill44 (t:=t) s m
  omega

theorem receiptQueen45 (n : ℕ) (F : R45) (t : ℤ) (w b : P45) (s : Side42) :
    receipt45 n (t+1) (afterQueen45 n F b) w s =
      receipt45 n t F w s-repair45 n F b s := by
  unfold receipt45 paid44 afterQueen45
  omega

#print axioms queenFrame45
#print axioms receiptKing45
#print axioms receiptQueen45
end OMA.S_oeis_a225551.SolLower45
