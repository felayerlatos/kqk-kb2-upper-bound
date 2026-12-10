import L43Box

namespace OMA.S_oeis_a225551.SolLower43
open KnightRun Shared SolLower1 SolLower4 SolLower10 SolLower14 SolLower15 SolLower41 SolLower42
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def turn43 (n : ℕ) (sx sy : Bool) (p : P41) : P41 :=
  (if sx then (n:ℤ)-1-p.1 else p.1,if sy then (n:ℤ)-1-p.2 else p.2)

theorem turnStart43 {n : ℕ} (x y : Bool) {w q b : P41} (p : Start n w q b) :
    Start n (turn43 n x y w) (turn43 n x y q) (turn43 n x y b) := by
  cases x <;> cases y
  · exact p
  · simpa [turn43,mir,DeepArrival.FileMirror.rot,Prod.swap] using
      transposeStart (mirrorStart (transposeStart p))
  · exact mirrorStart p
  · simpa [turn43,mir,DeepArrival.FileMirror.rot,Prod.swap] using
      mirrorStart (transposeStart (mirrorStart (transposeStart p)))

theorem turnWin43 {n k : ℕ} (x y : Bool) {w q b : P41} (p : Win n k w q b) :
    Win n k (turn43 n x y w) (turn43 n x y q) (turn43 n x y b) := by
  cases x <;> cases y
  · exact p
  · simpa [turn43,DeepArrival.FileMirror.rot,Prod.swap] using
      swapWin (DeepArrival.FileMirror.rotateWin (swapWin p))
  · exact DeepArrival.FileMirror.rotateWin p
  · simpa [turn43,DeepArrival.FileMirror.rot,Prod.swap] using
      DeepArrival.FileMirror.rotateWin (swapWin (DeepArrival.FileMirror.rotateWin (swapWin p)))

theorem turnPair43 {n : ℕ} {L : ℤ} {b : P41} (board : (n:ℤ)=2*L+1) (big : 6≤L)
    (x y : Bool) (inside : Box43 L b) :
    DiagPair n (L-4) (2*L+6) (turn43 n x y (qw42 L)) (turn43 n x y b) := by
  let a : P41 := (b.1,2*L+3-b.2)
  refine ⟨turn43 n x y a,⟨?_,?_,?_,?_,?_⟩,?_,?_⟩ <;>
    cases x <;> cases y <;>
    simp [Edge,KAdj,abs_le,Free,DefenseLine,Prod.ext_iff,diag,turn43,a,Box43] at * <;> omega

private theorem insideTurn43 {n j : ℕ} {L : ℤ} {w : P41} (board : (n:ℤ)=2*L+1)
    (old : Travel43 L j w) :
    ∃ x y : Bool, let p := turn43 n x y w
      L≤p.1 ∧ L≤p.2 ∧ p.1≤L+(j:ℤ) ∧ p.2≤L+(j:ℤ) := by
  have h (x y : Bool)
      (a : if x then w.1<L else L≤w.1) (b : if y then w.2<L else L≤w.2) :
      L≤(turn43 n x y w).1 ∧ L≤(turn43 n x y w).2 ∧
        (turn43 n x y w).1≤L+(j:ℤ) ∧ (turn43 n x y w).2≤L+(j:ℤ) := by
    cases x <;> cases y <;> simp [turn43,Travel43] at * <;> omega
  by_cases x : w.1<L <;> by_cases y : w.2<L
  · exact ⟨true,true,h true true x y⟩
  · exact ⟨true,false,h true false x (by simpa using le_of_not_gt y)⟩
  · exact ⟨false,true,h false true (by simpa using le_of_not_gt x) y⟩
  · exact ⟨false,false,h false false (by simpa using le_of_not_gt x) (by simpa using le_of_not_gt y)⟩

/-- The selected frame only relabels the sides of the *current*
selected black square and its partner. It is not a second choice of
black reply after learning which mating edge White will use. -/
private theorem orientedBill43 {n j k : ℕ} {L : ℤ} {w q b : P41}
    (board : (n:ℤ)=2*L+1) (big : 6≤L)
    (coords : L≤w.1 ∧ L≤w.2 ∧ w.1≤L+(j:ℤ) ∧ w.2≤L+(j:ℤ))
    (pair : DiagPair n (L-4) (2*L+6) q b)
    (st : Start n w q b) (win : Win n k w q b) :
    let T := L+(j:ℤ)+2+(k:ℤ)
    3*L-4≤T ∨ 5*L+2*(j:ℤ)-23≤2*T := by
  dsimp only
  let s := max (w.1-L) (w.2-L)
  have a : w.1-L≤s := le_max_left ..
  have b' : w.2-L≤s := le_max_right ..
  have cap : s≤(j:ℤ) := max_le (by omega) (by omega)
  have ns : 0≤s := by omega
  have sum : 2*L+s≤diag w := by
    have hs : s≤w.1+w.2-2*L := max_le (by omega) (by omega)
    unfold diag
    omega
  have approach : Approach42 n k (L-s) w b := by
    intro side _
    cases side <;> simp [sideDist42] <;> omega
  by_cases low : s≤8
  · have v := directionalInterior42 (by omega : 5≤n) (by omega : 2*(L-4)+2≤(n:ℤ))
      approach pair.choose_spec.1.1 st win
    exact Or.inr (by omega)
  have bound := twoEdgeBudget43 (x:=s-8) (by omega : 5≤n) (by omega : 0≤L-4)
    pair (by omega) (by omega) approach
    (by
      intro side _ E N
      cases side
      · simp [sideDist42] <;> omega
      · exact (E rfl).elim
      · simp [sideDist42] <;> omega
      · exact (N rfl).elim) st win
  rcases bound with a|a
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem polyKingClock43 {n j k : ℕ} {L : ℤ} {w b : P41}
    (board : (n:ℤ)=2*L+1) (big : 6≤L)
    (travel : Travel43 L j w) (box : Box43 L b)
    (st : Start n w (qw42 L) b) (win : Win n k w (qw42 L) b) :
    let T := L+(j:ℤ)+2+(k:ℤ)
    3*L-4≤T ∨ 5*L+2*(j:ℤ)-23≤2*T := by
  obtain ⟨x,y,near⟩ := insideTurn43 board travel
  exact orientedBill43 board big near
    (turnPair43 board big x y box) (turnStart43 x y st) (turnWin43 x y win)

/-- For any actual winning White continuation after the named first
post-contact Queen and its actual initial reply, either a real second
Queen is selected before overflow, or the first overflow pays the
coordinate-free box clock. The branch clock is the root clock. -/
theorem boxEither43 {n H k : ℕ} {L : ℤ}
    (board : (n:ℤ)=2*L+1) (big : 6≤L)
    (win : Win n k (cw42 L) (qw42 L) (bs42 L)) :
    ∃ c : BoxCut43 n H k L,
    c.j≤H+1 ∨ (c.j=H+2 ∧
      (3*L-4≤L+2+(k:ℤ) ∨ 5*L+2*((H+2:ℕ):ℤ)-23≤2*(L+2+(k:ℤ)))) := by
  obtain ⟨c⟩ := boxRun43 (H:=H) board big win
  rcases c.reason with when | early
  · have b := polyKingClock43 board big c.travel c.cell c.st c.win
    have clock := c.time
    refine ⟨c,Or.inr ⟨when,?_⟩⟩
    dsimp only at b
    rcases b with a|a
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · exact ⟨c,Or.inl early.1⟩

/-- A sub-3L clock in this phase must choose a real second Queen
before the threshold, not just instead of the example King route.
BoxCut43 records that actual White move and its full remaining tree. -/
theorem earlyQueen43 {n H k : ℕ} {L : ℤ}
    (board : (n:ℤ)=2*L+1) (big : 6≤L)
    (rate : L≤2*((H+2:ℕ):ℤ)) (short : L+2+(k:ℤ)<3*L-11)
    (win : Win n k (cw42 L) (qw42 L) (bs42 L)) :
    ∃ c : BoxCut43 n H k L, c.j≤H+1 := by
  obtain ⟨c,h⟩ := boxEither43 board big win
  rcases h with early|⟨_,a|a⟩
  · exact ⟨c,early⟩
  · omega
  · omega

#check boxEither43
#check earlyQueen43
#print axioms turnPair43
#print axioms polyKingClock43
#print axioms boxEither43
#print axioms earlyQueen43
end OMA.S_oeis_a225551.SolLower43
