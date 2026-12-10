import L74Loss

namespace OMA.S_oeis_a225551.SolLower75
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower73 SolLower74
open private apart41 changed41 from L41Rebate
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

abbrev plus75 (F : R45) (z : ℤ) : R45 := fun s => F s+z

/-- If there is at most one tight hot face, the old two distinct
far directions suffice even for the deeper remount of F itself.
This is a Queen-exit criterion, not a King-phase invariant. -/
theorem farOneHot75 {n k : ℕ} {F : R45} {w Q b : P45} {a : Side42}
    (deep : ∀ s, 1≤F s) (width : width45 n (plus75 F 1))
    (far : farK68 w b) (nq : Q≠b) (one : OneDebt70 n (plus75 F 1) a b) :
    Mount68 n k F w Q b := by
  have m := oneDebtFar73 (k:=k) far (by intro s; have m := deep s; change 2≤F s+1; omega) width one nq
  have same : dec68 (plus75 F 1) none=F := by
    funext s
    simp [dec68]
  rwa [same] at m

structure RelayOne75 (n T : ℕ) (A Q0 B0 : P45) (G : R45) where
  j : ℕ
  k : ℕ
  w : P45
  q : P45
  b : P45
  path : RootLine38 n A Q0 B0 j 1 w q b
  clock : j+1+k=T
  keep : Keep45 n (floors45 n G) q k w b
  start : Start n w q b
  tail : Win n k w q b

private theorem relayFrom75 {n j k : ℕ} {W Q0 B0 w q b : P45} {G : R45}
    (prefixLine : RootLine38 n W Q0 B0 j 0 w q b)
    (nn : ∀ s, 0≤G s) (room : width45 n G)
    (deep : Keep45 n (floors45 n (plus75 G 2)) q k w b)
    (st : Start n w q b) (win : Win n k w q b) :
    Nonempty (RelayOne75 n (j+k) W Q0 B0 G) := by
  induction k generalizing j w q b with
  | zero => exact win.elim
  | succ k ih =>
    obtain ⟨U,Q,m,_,all⟩ := win
    rcases m with K|Qc
    · have e := K.1
      subst Q
      have mv : WMove n w q b U q := Or.inl K
      have gap := apart41 K.2.2.2.2.1 K.2.2.2.2.2
      obtain ⟨f,r,h⟩ := keepKing45 deep K.2.2.1 K.2.2.2.1 gap
      obtain ⟨nq,next⟩ := all f r
      have out := ih (prefixLine.king mv r nq) (h.resolve_left nq) (stepStart st mv r nq) next
      simpa only [show j+1+k=j+(k+1) by omega] using out
    · have e := Qc.1
      subst U
      have mv : WMove n w q b w Q := Or.inr Qc
      have sep := apart41 st.2.2.2.2.2.1 st.2.2.2.2.2.2.1
      obtain ⟨f,r,hold⟩ := remount45 (k:=k) nn room (keepAt45 deep) Qc.2.2.2.1 sep
      obtain ⟨nq,next⟩ := all f r
      exact ⟨⟨j,k,w,Q,f,prefixLine.queen mv (changed41 Qc.2.2.2.2) r nq,
        by omega,hold.resolve_left nq,stepStart st mv r nq,next⟩⟩

/-- A static or dynamic King invariant may supply the deep floor.
No assumption about the next pursuit direction or the wait until
the next actual Queen relocation enters this transition. -/
theorem relayOne75 {n T : ℕ} {w q b : P45} {G : R45}
    (nn : ∀ s, 0≤G s) (width : width45 n G)
    (deep : Keep45 n (floors45 n (plus75 G 2)) q T w b)
    (st : Start n w q b) (win : Win n T w q b) :
    Nonempty (RelayOne75 n T w q b G) := by
  simpa only [Nat.zero_add] using relayFrom75 RootLine38.nil nn width deep st win

structure RelayTwo75 (n T : ℕ) (A Q0 B0 : P45) (M F R : R45) (Z P : ℕ) where
  first : RelayOne75 n T A Q0 B0 (plus75 F 1)
  second : RelayOne75 n first.k first.w first.q first.b (plus75 F (-1))
  allMoves : RootLine38 n A Q0 B0 (first.j+second.j) 2 second.w second.q second.b
  clock : first.j+1+second.j+1+second.k=T
  bill : Bill68 M (dec68 (dec68 F none) none) R (Z+2) P

/-- Three spare layers before the first Queen suffice. The first
actual Queen leaves two relative to its new book reserve. The
second actual Queen re-enters the usual heated floor. -/
theorem relayTwo75 {n T Z P : ℕ} {w q b : P45} {M F R : R45}
    (pos : ∀ s, 1≤F s) (width : width45 n (plus75 F 1))
    (stock : Keep45 n (floors45 n (plus75 F 3)) q T w b)
    (bill : Bill68 M F R Z P) (st : Start n w q b) (win : Win n T w q b) :
    Nonempty (RelayTwo75 n T w q b M F R Z P) := by
  have eq1 : plus75 (plus75 F 1) 2=plus75 F 3 := by
    funext s
    simp [plus75]
    omega
  obtain ⟨a⟩ := relayOne75 (by intro s; have h := pos s; change 0≤F s+1; omega) width
    (eq1.symm ▸ stock) st win
  have eq2 : plus75 (plus75 F (-1)) 2=plus75 F 1 := by
    funext s
    simp [plus75]
    omega
  have width2 : width45 n (plus75 F (-1)) :=
    widthDown68 width (fun s => by change F s-1≤F s+1; omega)
  obtain ⟨c⟩ := relayOne75 (by intro s; have h := pos s; change 0≤F s-1; omega)
    width2 (eq2.symm ▸ a.keep) a.start a.tail
  have timA := a.clock
  have timC := c.clock
  exact ⟨⟨a,c,joinTrace70 a.path c.path,by omega,billFree68 (billFree68 bill)⟩⟩

#print axioms farOneHot75
#print axioms relayOne75
#print axioms relayTwo75
end OMA.S_oeis_a225551.SolLower75
