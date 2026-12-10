import ModeratePlan

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper110
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 14000000

inductive CrossPlan
  | hold (a : NorthPlan 2)
  | across (f : ℤ) (children : List (P × NorthPlan 2))

def crossCheck (w : P) (p : ℤ) (same : Bool) : CrossPlan → Bool
  | .hold a => same && modAudit 2 (15+2*p) w (2,p) a
  | .across f plans =>
      decide (f=-2 ∨ (f=2 ∧ same=false)) &&
      modAfterCheck w (f,p) fun d => modAudit 2 (15+2*p-1-2*d.2)
        (minus110 w d) (minus110 (f,p) d) (modNext plans d)

/-- The queen's old file is arbitrary, no template truncation in the ray.
Only the destination (left or right two files on its present rank)
and the exact black-response tree are finite. -/
theorem acrossMod {n : ℕ} {x y c p f : ℤ} {w : P}
    (room : modRoom n 3 x y) (wk : 2≤w.2) (below : -3≤p ∧ p≤-1)
    (fd : f=-2 ∨ f=2) (moves : c≠f) :
    WMove n (shift110 x y w) (shift110 x y (c,p)) (shift110 x y zero110)
      (shift110 x y w) (shift110 x y (f,p)) := by
  have qb : OnBoard n (shift110 x y (f,p)) := by
    simp only [modRoom] at room
    simp only [OnBoard,shift110,Prod.fst,Prod.snd]
    omega
  right
  refine ⟨rfl,qb,?_,?_,?_⟩
  · intro e
    have t := congrArg Prod.snd (shiftInj110.mp e)
    dsimp at t
    omega
  · intro e
    have t := congrArg Prod.snd (shiftInj110.mp e)
    simp [zero110] at t
    omega
  · by_cases dir : c<f
    · refine ⟨(1,0),by decide,(f-c).toNat,by omega,?_,?_⟩
      · simp [shift110,Prod.ext_iff] <;> omega
      · intro k lo hi
        simp [shift110,Prod.ext_iff,zero110]
        omega
    · refine ⟨(-1,0),by decide,(c-f).toNat,by omega,?_,?_⟩
      · simp [shift110,Prod.ext_iff] <;> omega
      · intro k lo hi
        simp [shift110,Prod.ext_iff,zero110]
        omega

theorem crossSound {n k : ℕ} {x y c p : ℤ} {w : P} {a : CrossPlan}
    (room : modRoom n 3 x y) (positive : 1≤c) (wk : 2≤w.2)
    (below : -3≤p ∧ p≤-1) (enough : 3≤k) (cap : k≤n-3)
    (clock : 2*y+15+2*p≤(k:ℤ)) (pass : crossCheck w p (decide (c=2)) a=true) :
    Win n k (shift110 x y w) (shift110 x y (c,p)) (shift110 x y zero110) := by
  cases a with
  | hold plan =>
    simp only [crossCheck,Bool.and_eq_true,decide_eq_true_eq] at pass
    rw [pass.1]
    have small : modRoom n 2 x y := by simp only [modRoom] at room ⊢;omega
    exact modPlanSound 2 small (by omega) cap (by omega) pass.2
  | across f cs =>
    simp only [crossCheck,Bool.and_eq_true,decide_eq_true_eq] at pass
    have ff : f=-2 ∨ f=2 := pass.1.imp id And.left
    have neq : c≠f := by
      rcases pass.1 with left|⟨pos,x⟩
      · omega
      · simp only [decide_eq_false_iff_not] at x
        omega
    cases k with
    | zero => omega
    | succ k =>
      refine ⟨_,_,acrossMod room wk below ff neq,modAfterSound room pass.2 ?_⟩
      intro d md ok
      have v := modPlanSound 2 (modChild room md) (by omega : 2≤k) (by omega)
        (by omega : 2*(y+d.2)+(15+2*p-1-2*d.2)≤(k:ℤ)) ok
      rw [linkShift110,linkShift110] at v
      convert v using 1 <;> simp [shift110,zero110]

#print axioms crossSound
end OMA.S_oeis_a225551.NearWestTrial
