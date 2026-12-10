import L45Probe
import L47Meter

namespace OMA.S_oeis_a225551.SolLower47
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower43 SolLower44 SolLower45 SolLower46
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

local macro "geo47" : tactic =>
  `(tactic| (simp [loc45,OnBoard,KAdj,Apart,DefenseLine,Prod.ext_iff,abs_le] at * <;> omega))

private theorem rightRay47 {w q b : P45} {s : ℤ}
    (dir : s= -1 ∨ s=0 ∨ s=1) (adv : q.1<b.1)
    (align : b.2=q.2+(b.1-q.1)*s)
    (clearRay : w.1≤q.1 ∨ (s=0 ∧ q.2≠w.2)) : Attacked w q b := by
  let t := (b.1-q.1).toNat
  have len : (t:ℤ)=b.1-q.1 := by dsimp [t]; omega
  have dirs1 : (1,s)∈dirs := by
    rcases dir with r|r|r <;> rw [r] <;> decide
  refine ⟨(1,s),dirs1,t,by omega,?_,?_⟩
  · simp only [Prod.ext_iff,Prod.fst,Prod.snd,Int.mul_one,len]
    exact ⟨by omega,align⟩
  · intro j lo hi h
    have x := congrArg Prod.fst h
    have y := congrArg Prod.snd h
    rcases clearRay with led|⟨e,ne⟩
    · simp at x
      omega
    · simp [e] at y
      exact ne y

private theorem leg47 {n j : ℕ} {w q b U B : P45}
    {A C : P45} (p : Tape41 n A q C j 0 0 false w q b)
    (mv : WMove n w q b U q) (r : BMove n U q b B) (no : B≠q) :
    Tape41 n A q C (j+1) 0 0 false U q B := p.king mv r no

local macro "legG47" p:term : tactic =>
  `(tactic| exact (leg47 $p (by exact Or.inl ⟨rfl,by geo47,by geo47,by geo47,by geo47,by geo47⟩) (by exact ⟨by geo47,by geo47,by geo47,by geo47,Or.inr (centre_not_attacked (by geo47))⟩) (by geo47)))

theorem squeezeParent47 {n : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 12≤L) :
    Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) 2 0 0 false
      (loc45 L 1 (-1)) (checkQ43 L) (loc45 L 5 0) := by
  have zero : Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) 0 0 0 false
      (lowWhite43 L) (checkQ43 L) (westSeat43 L) := Tape41.nil
  have one : Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) 1 0 0 false
      (loc45 L 0 (-1)) (checkQ43 L) (loc45 L 4 1) := by legG47 zero
  legG47 one

theorem squeezePrefix47 {n : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 12≤L) :
    Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) 4 0 0 false
      (loc45 L 3 0) (checkQ43 L) (loc45 L 5 0) := by
  have p := squeezeParent47 board big
  have three : Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) 3 0 0 false
      (loc45 L 2 (-1)) (checkQ43 L) (loc45 L 5 1) := by legG47 p
  legG47 three

theorem avoidThird47 {n : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 12≤L) :
    Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) 3 0 0 false
      (loc45 L 2 (-1)) (checkQ43 L) (loc45 L 4 1) ∧ Five44 L (loc45 L 4 1) ∧
    ¬WMove n (loc45 L 2 (-1)) (checkQ43 L) (loc45 L 4 1) (loc45 L 3 0) (checkQ43 L) := by
  have p := squeezeParent47 board big
  refine ⟨by legG47 p, by simp [Five44] <;> omega,?_⟩
  intro h
  rcases h with k|q
  · exact k.2.2.2.2.2 (by geo47)
  · have e := q.1
    geo47

/-- After 4.K(3,0), there is no way to fix the bad third answer while
keeping the agreed East floor. The prior turn is the last safe turn
to change that line without already losing the physical floor. -/
theorem noLateSeat47 {n : ℕ} {L : ℤ} {b : P45}
    (rep : BMove n (loc45 L 3 0) (checkQ43 L) (loc45 L 5 1) b)
    (inside : b.1≤L+5) : b=loc45 L 5 0 := by
  have near := rep.2.1
  have dir : L+4≤b.1 ∧ L≤b.2 ∧ b.2≤L+2 := by geo47
  have noQ : b≠checkQ43 L := by geo47
  have safe := rep.2.2.2.2.resolve_left noQ
  have row : b.2≠L+2 := by
    intro h
    exact safe (rightRay47 (s:=0) (by decide) (by geo47) (by geo47) (by geo47))
  have x : b.1≠L+4 := by
    intro h
    apply rep.2.2.2.1
    geo47
  have y : b.2≠L+1 := by
    intro h
    apply near.1
    geo47
  geo47

theorem checkIn47 {n : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 12≤L) :
    WMove n (loc45 L 3 0) (checkQ43 L) (loc45 L 5 0) (loc45 L 3 0) (loc45 L 4 0) := by
  refine Or.inr ⟨rfl,by geo47,by geo47,by geo47,(1,-1),by decide,2,by decide,by geo47,?_⟩
  intro j pos lo blocked
  geo47

theorem forcedFirst47 {n : ℕ} {L : ℤ} {b : P45}
    (rep : BMove n (loc45 L 3 0) (loc45 L 4 0) (loc45 L 5 0) b) :
    ∃ s : ℤ, (s= -1 ∨ s=1) ∧ b=loc45 L 6 s := by
  have kn := rep.2.1
  have box : L+4≤b.1 ∧ b.1≤L+6 ∧ L-1≤b.2 ∧ b.2≤L+1 := by geo47
  have noWest : b.1≠L+4 := by intro h; exact rep.2.2.2.1 (by geo47)
  have noQueen : b≠loc45 L 4 0 := by geo47
  have free := rep.2.2.2.2.resolve_left noQueen
  have noCentre : b.1≠L+5 := by
    intro x
    have y : b.2-L= -1 ∨ b.2-L=1 := by geo47
    rcases y with yl|yr
    · exact free (rightRay47 (s:= -1) (by decide) (by geo47) (by geo47) (by geo47))
    · exact free (rightRay47 (s:=1) (by decide) (by geo47) (by geo47) (by geo47))
  have noRow : b.2≠L := by
    intro y
    exact free (rightRay47 (s:=0) (by decide) (by geo47) (by geo47) (by geo47))
  exact ⟨b.2-L,by omega,by geo47⟩

theorem bothFirst47 {n : ℕ} {L s : ℤ} (board : (n:ℤ)=2*L+1) (big : 12≤L)
    (sign : s= -1 ∨ s=1) :
    BMove n (loc45 L 3 0) (loc45 L 4 0) (loc45 L 5 0) (loc45 L 6 s) :=
  ⟨by geo47,by geo47,by geo47,by geo47,Or.inr (centre_not_attacked (by geo47))⟩

theorem followIn47 {n : ℕ} {L s : ℤ} (board : (n:ℤ)=2*L+1) (big : 12≤L)
    (sign : s= -1 ∨ s=1) :
    WMove n (loc45 L 3 0) (loc45 L 4 0) (loc45 L 6 s) (loc45 L 4 s) (loc45 L 4 0) :=
  Or.inl ⟨rfl,by geo47,by geo47,by geo47,by geo47,by geo47⟩

theorem forcedFollow47 {n : ℕ} {L s : ℤ} {b : P45} (sign : s= -1 ∨ s=1)
    (rep : BMove n (loc45 L 4 s) (loc45 L 4 0) (loc45 L 6 s) b) : b.1=L+7 := by
  have kn := rep.2.1
  have box : L+5≤b.1 ∧ b.1≤L+7 ∧ L+s-1≤b.2 ∧ b.2≤L+s+1 := by geo47
  have noWest : b.1≠L+5 := by intro h; exact rep.2.2.2.1 (by geo47)
  have noQueen : b≠loc45 L 4 0 := by geo47
  have free := rep.2.2.2.2.resolve_left noQueen
  have noCentre : b.1≠L+6 := by
    intro x
    have y : b.2=L ∨ b.2=L+2*s := by geo47
    rcases y with y|y
    · exact free (rightRay47 (s:=0) (by decide) (by geo47) (by geo47) (by geo47))
    · rcases sign with sm|sp
      · subst s
        exact free (rightRay47 (s:= -1) (by decide) (by geo47) (by geo47) (by geo47))
      · subst s
        exact free (rightRay47 (s:=1) (by decide) (by geo47) (by geo47) (by geo47))
  omega

theorem existsFollow47 {n : ℕ} {L s : ℤ} (board : (n:ℤ)=2*L+1) (big : 12≤L)
    (sign : s= -1 ∨ s=1) :
    BMove n (loc45 L 4 s) (loc45 L 4 0) (loc45 L 6 s) (loc45 L 7 s) :=
  ⟨by geo47,by geo47,by geo47,by geo47,Or.inr (centre_not_attacked (by geo47))⟩

/-- Same East candidate, actual first Q and forced Eastward King move.
Both charges are real, yet the intervening White lost time is zero.
The true-edge rail is unavailable at the second charge. -/
theorem squeezeDebit47 {n : ℕ} {L s : ℤ} {b : P45} (board : (n:ℤ)=2*L+1) (big : 12≤L)
    (sign : s= -1 ∨ s=1) (rep : BMove n (loc45 L 4 s) (loc45 L 4 0) (loc45 L 6 s) b) :
    let F : R45 := fun _ => L-5
    let F' := clipQueen45 n F (loc45 L 5 0)
    repair45 n F (loc45 L 5 0) .east=1 ∧ repair45 n F' b .east=1 ∧
       whiteCost47 n .east (loc45 L 3 0) (loc45 L 4 s)=0 ∧
       Eligible42 n (2*L-15).toNat (loc45 L 4 s) b .east ∧
       (∀ a, 2≤sideDist42 n a b) := by
  dsimp only
  have x := forcedFollow47 sign rep
  have y := rep.2.1
  have first : repair45 n (fun _=>L-5) (loc45 L 5 0) .east=1 := by
    apply (tightIff47 (by simp [sideDist42];omega)).2
    simp [sideDist42];omega
  have clip : clipQueen45 n (fun _=>L-5) (loc45 L 5 0) .east=L-7 := by
    rw [(clipSide45 n (fun _=> L-5) (loc45 L 5 0) .east).2 (by omega)]
    simp [afterQueen45,first];omega
  refine ⟨first,?_,?_,?_,?_⟩
  · apply (tightIff47 (by rw [clip]; simp [sideDist42];omega)).2
    rw [clip]; simp [sideDist42];omega
  · simp [whiteCost47,sideDist42]
    omega
  · have cast : ((2*L-15).toNat:ℤ)=2*L-15 := by omega
    simp [Eligible42,sideDist42,cast] <;> omega
  · intro a
    cases a <;> simp [sideDist42] <;> geo47

/-- The very same East candidate can be the only candidate throughout
the squeeze, and does NOT disappear even after the second charged
Queen. This is a necessary-side clock, not a Win assertion. -/
theorem unchangedCandidate47 {n : ℕ} {L s : ℤ} {b B : P45}
    (board : (n:ℤ)=2*L+1) (big : 12≤L) (sign : s= -1 ∨ s=1)
    (r : BMove n (loc45 L 4 s) (loc45 L 4 0) (loc45 L 6 s) b)
    (rep : BMove n (loc45 L 4 s) (loc45 L 3 0) b B) :
    Eligible42 n (L-2).toNat (loc45 L 3 0) (loc45 L 5 0) .east ∧
    Only46 n (L-2).toNat (loc45 L 3 0) (loc45 L 5 0) .east ∧
    Eligible42 n (L-4).toNat (loc45 L 4 s) b .east ∧
    Only46 n (L-4).toNat (loc45 L 4 s) b .east ∧
    Eligible42 n (L-5).toNat (loc45 L 4 s) B .east ∧
    Only46 n (L-5).toNat (loc45 L 4 s) B .east := by
  have x := forcedFollow47 sign r
  have hop := rep.2.1
  have ay : (n:ℤ)-1=2*L := by omega
  have c0 : ((L-2).toNat:ℤ)=L-2 := by omega
  have c1 : ((L-4).toNat:ℤ)=L-4 := by omega
  have c2 : ((L-5).toNat:ℤ)=L-5 := by omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [Eligible42,sideDist42,c0,ay] <;> omega
  · intro a e
    cases a <;> simp [Eligible42,sideDist42,c0,ay] at e ⊢ <;> omega
  · simp [Eligible42,sideDist42,c1,ay] <;> omega
  · intro a e
    cases a <;> simp [Eligible42,sideDist42,c1,ay] at e ⊢ <;> omega
  · simp [Eligible42,sideDist42,c2,ay] <;> geo47
  · intro a e
    cases a <;> simp [Eligible42,sideDist42,c2,ay] at e ⊢ <;> geo47

theorem secondLegal47 {n : ℕ} {L s : ℤ} {b : P45}
    (board : (n:ℤ)=2*L+1) (big : 12≤L) (sign : s= -1 ∨ s=1)
    (r : BMove n (loc45 L 4 s) (loc45 L 4 0) (loc45 L 6 s) b) :
    WMove n (loc45 L 4 s) (loc45 L 4 0) b (loc45 L 4 s) (loc45 L 3 0) ∧
      ∃ B, BMove n (loc45 L 4 s) (loc45 L 3 0) b B := by
  have x := forcedFollow47 sign r
  have hop := r.2.1
  have y : b.2≠L := by
    intro eq
    have nq : b≠loc45 L 4 0 := by geo47
    have safe := r.2.2.2.2.resolve_left nq
    exact safe (rightRay47 (s:=0) (by decide) (by geo47) (by geo47) (by geo47))
  refine ⟨?_,?_⟩
  · exact Or.inr ⟨rfl,by geo47,by geo47,by geo47,(-1,0),by decide,1,by decide,
      by geo47,by intro j lo hi;omega⟩
  · exact ⟨(L+8,b.2),by geo47,by geo47,by geo47,by geo47,
      Or.inr (centre_not_attacked (by geo47))⟩

#print axioms unchangedCandidate47
#print axioms secondLegal47
#print axioms squeezePrefix47
#print axioms avoidThird47
#print axioms noLateSeat47
#print axioms checkIn47
#print axioms forcedFirst47
#print axioms bothFirst47
#print axioms forcedFollow47
#print axioms existsFollow47
#print axioms squeezeDebit47
end OMA.S_oeis_a225551.SolLower47
