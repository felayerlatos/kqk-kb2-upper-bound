import L50Ledger

namespace OMA.S_oeis_a225551.SolLower50
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower43 SolLower45 SolLower46
open SolLower47 SolLower48 SolLower49
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

theorem marchSafe50 {n i g : ℕ} {L : ℤ} (le : i≤g+1) (a : Side42) :
    lead49 n a (lowWhite43 L) (westSeat43 L) (wMarch50 L i) (bMarch50 L i) i≤cap50 (g:ℤ) a := by
  cases a <;>
    simp [lead49,sumDepth49,sideDist42,cap50,eastWestOffset49,wMarch50,bMarch50,loc45] <;> omega

theorem pivotSafe50 {n g : ℕ} {L : ℤ} (a : Side42) :
    lead49 n a (lowWhite43 L) (westSeat43 L)
      (wMarch50 L (g+1)) (nose50 L ((g:ℤ)+3)) (g+2)≤cap50 (g:ℤ) a := by
  cases a <;>
    simp [lead49,sumDepth49,sideDist42,cap50,eastWestOffset49,wMarch50,nose50,loc45] <;> omega

theorem elapsedBounds50 {n j z d : ℕ} {A Q C w q b : P45} {last : Bool}
    (p : Tape41 n A Q C j z d last w q b) (a : Side42) :
    lead49 n a A C w b (j+z)≤(j:ℤ)+(z:ℤ) := by
  induction p with
  | nil => simp [lead49]
  | @king j z d last w q b U f p mv rep noc ih =>
    have x := (leadRound49 (s:=j+z) (a:=a) (A:=A) (C:=C) mv rep).1
    have eq : j+1+z=j+z+1 := by omega
    rw [eq]
    omega
  | @queen j z d last w q b Q f p mv ch rep noc ih =>
    have x := (leadRound49 (s:=j+z) (a:=a) (A:=A) (C:=C) mv rep).1
    have eq : j+(z+1)=j+z+1 := by omega
    rw [eq]
    omega

theorem oppositeNotTight50 {n s g : ℕ} {L : ℤ} {w b : P45}
    (board : (n:ℤ)=2*L+1) (a : Side42)
    (one : lead49 n a (lowWhite43 L) (westSeat43 L) w b s=cap50 (g:ℤ) a)
    (other : lead49 n (opposite46 a) (lowWhite43 L) (westSeat43 L) w b s=cap50 (g:ℤ) (opposite46 a)) :
    False := by
  have x := (namedTight50 board a).1 one
  have y := (namedTight50 board (opposite46 a)).1 other
  unfold sumDepth49 at x y
  rw [oppDepth46,oppDepth46] at y
  omega

/-- Through the two earliest possible paired layers, only the
east/south pair can be simultaneously tight. A later proof may use
this before opening any two-axis geometry. -/
theorem earlyPair50 {n j z d g : ℕ} {L : ℤ} {w q b : P45} {last : Bool}
    (_board : (n:ℤ)=2*L+1)
    (p : Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) j z d last w q b)
    (early : j+z≤g+2) {a c : Side42} (diff : a≠c)
    (one : lead49 n a (lowWhite43 L) (westSeat43 L) w b (j+z)=cap50 (g:ℤ) a)
    (other : lead49 n c (lowWhite43 L) (westSeat43 L) w b (j+z)=cap50 (g:ℤ) c) :
    g+1≤j+z ∧ ((a=.east ∧ c=.south) ∨ (a=.south ∧ c=.east)) := by
  have a1 := elapsedBounds50 p a
  have c1 := elapsedBounds50 p c
  cases a <;> cases c <;> simp [cap50,eastWestOffset49] at * <;> omega

#print axioms marchSafe50
#print axioms pivotSafe50
#print axioms elapsedBounds50
#print axioms oppositeNotTight50
#print axioms earlyPair50
end OMA.S_oeis_a225551.SolLower50
