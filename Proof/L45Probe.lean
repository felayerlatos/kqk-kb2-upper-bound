import L45Meter

namespace OMA.S_oeis_a225551.SolLower45
open KnightRun Shared SolLower1 SolLower10 SolLower14 SolLower15 SolLower41 SolLower42 SolLower43 SolLower44
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

abbrev loc45 (L x y : ℤ) : P45 := (L+x,L+y)

local macro "geoProbe45" : tactic =>
  `(tactic| (simp [floors45,width45,sideDist42,Edge,OnBoard,KAdj,Apart,Free,
      DefenseLine,Prod.ext_iff,diag,abs_le] at * <;> omega))

private theorem leg45 {n j : ℕ} {A Q C w b U B : P45}
    (p : Tape41 n A Q C j 0 0 false w Q b)
    (mv : WMove n w Q b U Q) (r : BMove n U Q b B) (noc : B≠Q) :
    Tape41 n A Q C (j+1) 0 0 false U Q B := p.king mv r noc

local macro "legP45" p:term : tactic =>
  `(tactic| exact (leg45 $p (by exact Or.inl ⟨rfl,by geoProbe45,by geoProbe45,by geoProbe45,by geoProbe45,by geoProbe45⟩) (by exact ⟨by geoProbe45,by geoProbe45,by geoProbe45,by geoProbe45,Or.inr (centre_not_attacked (by geoProbe45))⟩) (by geoProbe45)))

/-- A legal fixed-Queen loop can be prepended any number of times,
so the delayed probe is not tied to a bounded King-run length. -/
theorem cornerLaps45 {n : ℕ} {L : ℤ} (r : ℕ)
    (board : (n:ℤ)=2*L+1) (big : 9≤L) :
    Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) (2*r) 0 0 false
      (lowWhite43 L) (checkQ43 L) (westSeat43 L) := by
  induction r with
  | zero => exact Tape41.nil
  | succ r ih =>
    have one : Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) (2*r+1) 0 0 false
        (loc45 L (-1) (-2)) (checkQ43 L) (loc45 L 3 (-1)) := by legP45 ih
    have two : Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) (2*r+1+1) 0 0 false
        (lowWhite43 L) (checkQ43 L) (westSeat43 L) := by legP45 one
    have length : 2*r+1+1=2*(r+1) := by omega
    exact length ▸ two

/-- Probe fixture only, not a prescribed defensive line. It is glued
to the previously verified earliest real rise. -/
theorem cornerPrefix45 {n : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 9≤L) :
    Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) 5 0 0 false
      (loc45 L 4 (-2)) (checkQ43 L) (loc45 L 4 (-5)) := by
  have z : Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) 0 0 0 false
      (lowWhite43 L) (checkQ43 L) (westSeat43 L) := Tape41.nil
  have a : Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) 1 0 0 false
      (loc45 L 0 (-2)) (checkQ43 L) (loc45 L 3 (-1)) := by legP45 z
  have b : Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) 2 0 0 false
      (loc45 L 1 (-3)) (checkQ43 L) (loc45 L 4 (-2)) := by legP45 a
  have c : Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) 3 0 0 false
      (loc45 L 2 (-4)) (checkQ43 L) (loc45 L 5 (-3)) := by legP45 b
  have d : Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) 4 0 0 false
      (loc45 L 3 (-3)) (checkQ43 L) (loc45 L 5 (-4)) := by legP45 c
  legP45 d

theorem cornerMoves45 {n : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 9≤L) :
    WMove n (loc45 L 4 (-2)) (checkQ43 L) (loc45 L 4 (-5))
      (loc45 L 5 (-3)) (checkQ43 L) ∧
    BMove n (loc45 L 5 (-3)) (checkQ43 L) (loc45 L 4 (-5)) (loc45 L 5 (-5)) ∧
    WMove n (loc45 L 5 (-3)) (checkQ43 L) (loc45 L 5 (-5))
      (loc45 L 5 (-3)) (loc45 L 9 (-5)) := by
  refine ⟨Or.inl ⟨rfl,by geoProbe45,by geoProbe45,by geoProbe45,by geoProbe45,by geoProbe45⟩,
    ⟨by geoProbe45,by geoProbe45,by geoProbe45,by geoProbe45,Or.inr (centre_not_attacked (by geoProbe45))⟩,?_⟩
  refine Or.inr ⟨rfl,by geoProbe45,by geoProbe45,by geoProbe45,(1,-1),by decide,7,by decide,
    by geoProbe45,?_⟩
  intro i _ _ wall
  geoProbe45

private theorem rowCheck45 {L : ℤ} {b : P45} (row : b.2=L-5) (lo : b.1<L+9) :
    Attacked (loc45 L 5 (-3)) (loc45 L 9 (-5)) b := by
  let k : ℕ := (L+9-b.1).toNat
  have eq : (k:ℤ)=L+9-b.1 := by dsimp [k]; omega
  refine ⟨(-1,0),by decide,k,(by omega),by geoProbe45,?_⟩
  intro i _ _ blocked
  geoProbe45

theorem allCornerReplies45 {n : ℕ} {L : ℤ} {b : P45}
    (reply : BMove n (loc45 L 5 (-3)) (loc45 L 9 (-5)) (loc45 L 5 (-5)) b) :
    b.2=L-6 ∧ L+4≤b.1 ∧ b.1≤L+6 := by
  have adj := reply.2.1
  have sep := reply.2.2.2.1
  have cand : L-6≤b.2 ∧ b.2≤L-4 ∧ L+4≤b.1 ∧ b.1≤L+6 := by geoProbe45
  have dist : b≠loc45 L 9 (-5) := by geoProbe45
  have notCheck := reply.2.2.2.2.resolve_left dist
  have row : b.2≠L-5 := fun e => notCheck (rowCheck45 e (by omega))
  have high : b.2≠L-4 := by
    intro e
    have ne := reply.2.2.1
    exact sep (by geoProbe45)
  omega

/-- A sign kernel for ALL king directions cannot live in the one
row below the Queen. This is not a claim of checkmate. -/
theorem noRowKernel45 {L : ℤ} {b : P45} {P : P45 → Prop}
    (row : b.2=L-6) (mem : P b)
    (cell : ∀ c, P c → L-6≤c.1 ∧ L-6≤c.2 ∧ Free (loc45 L 9 (-5)) c)
    (west : ∀ c, P c → ∃ f, P f ∧ KAdj c f ∧ f.1≤c.1) : False := by
  have closed (c : P45) (member : P c) (h : c.2=L-6) :
      ∃ f, P f ∧ f.2=L-6 ∧ f.1+1≤c.1 := by
    obtain ⟨f,e,k,m⟩ := west c member
    obtain ⟨lo,low,off⟩ := cell f e
    have blocked : f.2≠L-5 := by
      intro eq
      exact off (Or.inr (Or.inl (by geoProbe45)))
    have y : f.2=L-6 := by geoProbe45
    have x : f.1+1≤c.1 := by geoProbe45
    exact ⟨f,e,y,x⟩
  have no (t : ℕ) : ∀ c, P c → c.2=L-6 → c.1≤L-6+(t:ℤ) → False := by
    induction t with
    | zero =>
      intro c e a d
      obtain ⟨f,h,k,m⟩ := closed c e a
      have fmin := (cell f h).1
      omega
    | succ t ih =>
      intro c e a d
      obtain ⟨f,h,k,m⟩ := closed c e a
      exact ih f h k (by omega)
  exact no ((b.1-(L-6)).toNat) b mem row (by omega)

/-- Change the previous answer, before the new Queen is known.
The selected seat leaves a spare square on ALL four sides, and
the one-layer remount then works for every legitimate next Queen. -/
theorem cornerEarlier45 {n k : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 9≤L) :
    BMove n (loc45 L 5 (-3)) (checkQ43 L) (loc45 L 4 (-5)) (loc45 L 3 (-4)) ∧
    Five44 L (loc45 L 3 (-4)) ∧
    ∀ Q, WMove n (loc45 L 5 (-3)) (checkQ43 L) (loc45 L 3 (-4)) (loc45 L 5 (-3)) Q →
      ∃ f, BMove n (loc45 L 5 (-3)) Q (loc45 L 3 (-4)) f ∧
        (f=Q ∨ Keep45 n (floors45 n (fun _ => L-6)) Q k (loc45 L 5 (-3)) f) := by
  refine ⟨⟨by geoProbe45,by geoProbe45,by geoProbe45,by geoProbe45,
    Or.inr (centre_not_attacked (by geoProbe45))⟩,by
      simp [Five44] <;> omega,?_⟩
  intro Q mv
  have distinct : Q≠loc45 L 3 (-4) := by
    rcases mv with k|q
    · rw [k.1]
      geoProbe45
    · exact q.2.2.2.1
  apply remount45 (F:=fun _=>L-6) (by intro s; omega) (by geoProbe45)
  · intro s
    cases s <;> simp [sideDist42] <;> omega
  · exact distinct
  · geoProbe45

/-- The corner reply can instead enter a diagonal band, on the very
same Black move. Its East return bonus is just one in this fixture. -/
theorem cornerDiag45 {n : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 9≤L) :
    BMove n (loc45 L 5 (-3)) (loc45 L 9 (-5)) (loc45 L 5 (-5)) (loc45 L 4 (-6)) ∧
    DiagPair n (L-6) (2*L-1) (loc45 L 9 (-5)) (loc45 L 4 (-6)) ∧
    diag (loc45 L 5 (-3))=2*L+2 ∧
    sideDist42 n .east (loc45 L 5 (-3))=L-5 ∧
    returnDist43 n (2*L-1) .east (loc45 L 5 (-3))=L-4 := by
  refine ⟨⟨by geoProbe45,by geoProbe45,by geoProbe45,by geoProbe45,
    Or.inr (centre_not_attacked (by geoProbe45))⟩,
    ⟨loc45 L 5 (-6),⟨by geoProbe45,by geoProbe45,by geoProbe45,by geoProbe45,by geoProbe45⟩,
      by geoProbe45,by geoProbe45⟩,by geoProbe45,?_ ,?_⟩
  · simp [sideDist42] <;> omega
  · simp [returnDist43] <;> omega

/-- Exact fallback interface at the corner, with the same true Black
reply as in the geometric witness. The weakest side is East. -/
theorem cornerBandClock45 {n k : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 9≤L)
    (win : Win n k (loc45 L 5 (-3)) (loc45 L 9 (-5)) (loc45 L 4 (-6))) :
    3*L-21≤2*(k:ℤ) := by
  have diagProof := cornerDiag45 board big
  have st : Start n (loc45 L 5 (-3)) (loc45 L 9 (-5)) (loc45 L 4 (-6)) := by
    exact ⟨by geoProbe45,by geoProbe45,by geoProbe45,by geoProbe45,by geoProbe45,
      by geoProbe45,by geoProbe45,centre_not_attacked (by geoProbe45)⟩
  obtain ⟨s,_,a|a⟩ := vecGate44 (e:=fun s=>sideDist42 n s (loc45 L 5 (-3)))
    (f:=fun s=>returnDist43 n (2*L-1) s (loc45 L 5 (-3)))
    (by omega : 5≤n) (by omega : 0≤L-6) diagProof.2.1
    (by rw [diagProof.2.2.1]; omega) (fun _ _ => le_refl _) (fun _ _ => le_refl _) st win
  · cases s <;> simp [sideDist42] at a <;> omega
  · cases s <;> simp [returnDist43] at a <;> omega

/-- The same post-corner clock can use paid waiting from the prefix,
even though the relative return geometry did not change. -/
theorem cornerWaitBill45 {n k : ℕ} {L : ℤ} (r : ℕ)
    (board : (n:ℤ)=2*L+1) (big : 9≤L)
    (win : Win n k (loc45 L 5 (-3)) (loc45 L 9 (-5)) (loc45 L 4 (-6))) :
    let T := L+11+2*(r:ℤ)+(k:ℤ)
    5*L+1+4*(r:ℤ)≤2*T ∧ (L≤4*(r:ℤ)+9 → 3*L-4≤T) := by
  dsimp
  have p := cornerBandClock45 board big win
  omega

#print axioms cornerLaps45
#print axioms cornerWaitBill45
#print axioms cornerBandClock45
#print axioms cornerPrefix45
#print axioms cornerMoves45
#print axioms allCornerReplies45
#print axioms noRowKernel45
#print axioms cornerEarlier45
#print axioms cornerDiag45
end OMA.S_oeis_a225551.SolLower45
