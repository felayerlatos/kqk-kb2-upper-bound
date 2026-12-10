module
public import L11Trap
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower11
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10
set_option linter.unusedSimpArgs false

local macro "geo" : tactic =>
  `(tactic| (simp [west,north,south,Frame4.transpose,Frame4.mirror,Frame4.chain,Frame4.identity,
    coreFrame,DeepArrival.FileMirror.rot,tr,N,OnBoard,Edge,DefenseLine,SolLower10.Free,Apart,KAdj,abs_le,Prod.ext_iff] <;> omega))

/-- Minimal repair of the failed zero-cap obligation on this branch.
    The unique actual reply does carry a west pair, just one layer
    shallower with C=1. -/
theorem firstBreachRepaired {s : ℕ} (big : 2≤s) :
    Fence s (west s) ((s:ℤ)-1) 1 ((s:ℤ)-2) 5 3 (C2U s) (C2Q s) (C2F s) := by
  refine ⟨by omega,by omega,⟨(west s).toFun (C2B s),by geo⟩,by geo,?_⟩
  rw [shiftedDebt,show pathDebt (4,4) (1,9) 5=0 by decide]
  omega

private theorem afterBreachStart {s : ℕ} (big : 2≤s) :
    Start (N s) (C2U s) (C2Q s) (C2F s) := by
  refine ⟨by geo,by geo,by geo,by geo,by geo,by geo,by geo,centre_not_attacked ?_⟩
  geo

/-- A first king crossing back through the repaired west gate is
    compelled to reverse vertically as well. -/
theorem reverseShape {s : ℕ} {V : P}
    (m : WMove (N s) (C2U s) (C2Q s) (C2F s) V (C2Q s)) (out : V.1<(s:ℤ)+1) :
    V=place s (0,8) := by
  obtain ⟨move,_,away⟩ := sameQueenKing m
  simp [tr,KAdj,abs_le,Prod.ext_iff] at move away ⊢
  omega

/-- This is an actual reverse turn using the same generic hinge.
    Two units of new king debt allow losing one more layer AND
    lowering the cap from 1 to 0. -/
theorem reverseUsingHinge {s : ℕ} {V : P} (big : 3≤s)
    (m : WMove (N s) (C2U s) (C2Q s) (C2F s) V (C2Q s)) (out : V.1<(s:ℤ)+1) :
    ∃ f, BMove (N s) V (C2Q s) (C2F s) f ∧
      (f=C2Q s ∨ ∃ a : Axis4, Fence s (coreFrame (N s) a)
        ((coreFrame (N s) a).toFun (C2F s)).2 0 ((s:ℤ)-2-1) 6 3 V (C2Q s) f) := by
  obtain rfl := reverseShape m out
  apply hingeKing (firstBreachRepaired (s:=s) (by omega)) (by omega)
    (afterBreachStart (by omega)) m
  rw [shiftedDebt,shiftedDebt,
    show pathDebt (4,4) (0,8) 6=2 by decide,
    show pathDebt (4,4) (1,9) 5=0 by decide]
  omega

/-- A concrete non-capture implementation of the same reverse cut. -/
theorem reverseConcrete {s : ℕ} {V : P} (big : 3≤s)
    (m : WMove (N s) (C2U s) (C2Q s) (C2F s) V (C2Q s)) (out : V.1<(s:ℤ)+1) :
    BMove (N s) V (C2Q s) (C2F s) (place s (-1,11)) ∧
      Fence s (north s) ((s:ℤ)-2) 0 ((s:ℤ)-3) 6 3 V (C2Q s) (place s (-1,11)) := by
  obtain rfl := reverseShape m out
  refine ⟨replyOffRay (by geo) (by geo) (by geo) (by geo),
    ⟨by omega,by omega,⟨(north s).toFun (C2F s),by geo⟩,by geo,?_⟩⟩
  rw [shiftedDebt,show pathDebt (4,4) (0,8) 6=2 by decide]
  omega

/-- All actual next queen moves from the concrete repaired reverse.
    They do not start a new allowance of C=1. -/
theorem queenAfterReverse {s : ℕ} {Q : P} (big : 4≤s)
    (mv : WMove (N s) (place s (0,8)) (C2Q s) (place s (-1,11)) (place s (0,8)) Q) :
    ∃ f, BMove (N s) (place s (0,8)) Q (place s (-1,11)) f ∧
      (f=Q ∨ ∃ a : Axis4, Fence s (coreFrame (N s) a)
        ((coreFrame (N s) a).toFun (place s (-1,11))).2 0 ((s:ℤ)-3-1) 6 4
          (place s (0,8)) Q f) := by
  have km : WMove (N s) (C2U s) (C2Q s) (C2F s) (place s (0,8)) (C2Q s) :=
    Or.inl ⟨rfl,by geo,by geo,by geo,by geo,by geo⟩
  have start : Start (N s) (place s (0,8)) (C2Q s) (place s (-1,11)) := by
    refine ⟨by geo,by geo,by geo,by geo,by geo,by geo,by geo,centre_not_attacked ?_⟩
    geo
  exact hingeQueen (reverseConcrete (by omega) km (by geo)).2 (by omega) start mv

#print axioms firstBreachRepaired
#print axioms reverseUsingHinge
#print axioms reverseConcrete
#print axioms queenAfterReverse
end OMA.S_oeis_a225551.SolLower11
