import ModerateShift

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper110
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000

inductive FastNorthChoice
  | hold (p : NorthPlan 7)
  | across (f : ℤ) (steps : List (P × NorthPlan 7))

def checkNorthChoice (w : P) (p c C : ℤ) : FastNorthChoice → Bool
  | .hold q => decide (c<10) && modAudit 7 C w (c,p) q
  | .across f steps =>
    decide (-6≤f ∧ f≤6 ∧ f≠c) &&
      modAfterCheck w (f,p) fun z =>
        modAudit 7 (C-1-2*z.2) (minus110 w z) (minus110 (f,p) z) (modNext steps z)

theorem northQuickAcross {n : ℕ} {x y c p f : ℤ} {w : P}
    (room : modRoom n 8 x y) (wk : 2≤w.2) (below : -3≤p ∧ p≤-1)
    (fd : -6≤f ∧ f≤6) (moves : c≠f) :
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

theorem northChoiceSound {n k : ℕ} {x y c p C : ℤ} {w : P} {a : FastNorthChoice}
    (room : modRoom n 8 x y) (wk : 2≤w.2)
    (below : -3≤p ∧ p≤-1) (enough : 8≤k) (cap : k≤n-3)
    (clock : 2*y+C≤(k:ℤ)) (pass : checkNorthChoice w p (min c 10) C a=true) :
    Win n k (shift110 x y w) (shift110 x y (c,p)) (shift110 x y zero110) := by
  cases a with
  | hold q =>
    simp only [checkNorthChoice,Bool.and_eq_true,decide_eq_true_eq] at pass
    have mn : min c 10=c := min_eq_left (by omega)
    rw [mn] at pass
    have R : modRoom n 7 x y := by simp only [modRoom] at room ⊢;omega
    exact modPlanSound 7 R (by omega) cap clock pass.2
  | across f a =>
    simp only [checkNorthChoice,Bool.and_eq_true,decide_eq_true_eq] at pass
    have fn : c≠f := by
      intro f0
      have eq : min c 10=c := min_eq_left (by omega)
      exact pass.1.2.2 (eq.trans f0).symm
    cases k with
    | zero => omega
    | succ k =>
      refine ⟨_,_,northQuickAcross room wk below ⟨pass.1.1,pass.1.2.1⟩ fn,
        modAfterSound room pass.2 ?_⟩
      intro d md ok
      have v := modPlanSound 7 (modChild room md) (by omega : 7≤k) (by omega)
        (by omega : 2*(y+d.2)+(C-1-2*d.2)≤(k:ℤ)) ok
      rw [linkShift110,linkShift110] at v
      convert v using 1 <;> simp [shift110,zero110]

#print axioms northChoiceSound
end OMA.S_oeis_a225551.NearWestTrial
