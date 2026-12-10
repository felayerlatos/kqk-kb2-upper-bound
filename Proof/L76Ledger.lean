import L75Spare
import L72Root

namespace OMA.S_oeis_a225551.SolLower76
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower68 SolLower70 SolLower72 SolLower75
set_option linter.unnecessarySeqFocus false

/-- Queen turns never change the starting King's distance.
Counting by actual King turns is valid across arbitrarily long runs. -/
theorem traceTravel76 {n j z : ℕ} {A Q B w q b : P45}
    (line : RootLine38 n A Q B j z w q b) :
    ∀ s, sideDist42 n s A-(j:ℤ)≤sideDist42 n s w := by
  intro s
  induction line with
  | nil => simp
  | king _ m _ _ ih => have h := whiteSide42 s m; omega
  | queen _ _ _ _ _ ih => exact ih

/-- All entries carry a trace from the same local start. No
pending credit is carried across the choice of physical reserve. -/
structure Meter76 (n T : ℕ) (A Q B : P45) (e m : ℤ) (free : ℕ) where
  j : ℕ
  z : ℕ
  p : ℕ
  k : ℕ
  w : P45
  q : P45
  b : P45
  path : RootLine38 n A Q B j z w q b
  time : j+z+k=T
  st : Start n w q b
  win : Win n k w q b
  paidKings : p≤j
  paidQueens : p+free≤z
  clock : 3*e+2*m-6+(free:ℤ)≤3*(T:ℤ)+(p:ℤ)
  quarter : ∀ C : ℤ, 4*(p:ℤ)≤3*(z:ℤ)+C →
    15*e+8*m-27+4*(free:ℤ)≤15*(T:ℤ)+C

theorem meterPlain76 {n T : ℕ} {A Q B : P45} {F : R45} {e m : ℤ}
    (nn : 2≤n) (W : ∀ s, e≤sideDist42 n s A) (depth : ∀ s, m≤F s)
    (room : width45 n F) (keep : Keep45 n (floors45 n F) Q T A B)
    (stock : Stock68 n F B) (st : Start n A Q B) (win : Win n T A Q B) :
    Nonempty (Meter76 n T A Q B e m 0) := by
  obtain ⟨y⟩ := traceBank68 room keep stock st win
  exact ⟨⟨y.j,y.z,y.p,y.k,y.w,y.q,y.b,bankRoot72 y.line,y.time,y.st,y.win,
    (countBank68 y.line).1,by simpa using y.budget.1,by simpa using bankClock68 nn W depth y,
    fun C h => by simpa using bankQuarter68 nn W depth y h⟩⟩

/-- Consume the two verified ordinary turns, then enter the
standard charged phase exactly once. The two Queens are real
turns, subtract two from each nominal face, and contribute no P.
The terminal clock conversion retains their net gain, not just
the weaker inequality P+2≤Z. -/
theorem meterTwo76 {n T : ℕ} {A Q B : P45} {F : R45} {e m : ℤ}
    (nn : 2≤n) (W : ∀ s, e≤sideDist42 n s A) (depth : ∀ s, m≤F s)
    (pos : ∀ s, 1≤F s) (room : width45 n (plus75 F 1))
    (hold : Keep45 n (floors45 n (plus75 F 3)) Q T A B)
    (st : Start n A Q B) (win : Win n T A Q B) :
    Nonempty (Meter76 n T A Q B e m 2) := by
  have bill : Bill68 F F (fun _ => 0) 0 0 := by simp [Bill68,total68]
  obtain ⟨r⟩ := relayTwo75 pos room hold bill st win
  let J := r.first.j+r.second.j
  let G := dec68 (dec68 F none) none
  have d (s : Side42) : G s=F s-2 := by simp [G,dec68]; omega
  have w : width45 n G := widthDown68 room (fun s => by rw [d]; change F s-2≤F s+1; omega)
  have take {p : P45} (h : floors45 n (plus75 F (-1)) p) : floors45 n G p := by
    intro s
    have a := h s
    change F s+(-1)≤_ at a
    rw [d]
    omega
  have keep := weakenKeep72 (fun _ h => take h) r.second.keep
  have stock : Stock68 n G r.second.b := by
    intro s
    have h := keepAt45 r.second.keep s
    change F s+(-1)≤_ at h
    rw [d]
    omega
  obtain ⟨y⟩ := traceBank68 w keep stock r.second.start r.second.tail
  have e' (s : Side42) : e-(J:ℤ)≤sideDist42 n s r.second.w := by
    have h := traceTravel76 r.allMoves s
    have k := W s
    omega
  have m' (s : Side42) : m-2≤G s := by rw [d]; have h := depth s; omega
  have a := bankClock68 nn e' m' y
  have rt := r.clock
  have yt := y.time
  have t : J+2+r.second.k=T := by dsimp [J]; omega
  refine ⟨⟨J+y.j,2+y.z,y.p,y.k,y.w,y.q,y.b,joinTrace70 r.allMoves (bankRoot72 y.line),
    by omega,y.st,y.win,?_,?_,?_,?_⟩⟩
  · have h := (countBank68 y.line).1
    omega
  · have h := y.budget.1
    omega
  · push_cast
    omega
  · intro C cap
    have cap' : 4*(y.p:ℤ)≤3*(y.z:ℤ)+(C+6) := by push_cast at cap; omega
    have q := bankQuarter68 nn e' m' y cap'
    push_cast
    omega

#print axioms traceTravel76
#print axioms meterPlain76
#print axioms meterTwo76
end OMA.S_oeis_a225551.SolLower76
