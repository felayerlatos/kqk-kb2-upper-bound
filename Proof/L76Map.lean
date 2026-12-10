import L76Diag
import L76Extend

namespace OMA.S_oeis_a225551.SolLower76
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower57 SolLower68 SolLower74 SolLower75
open private legalOff57 from L57Vane
open private changed41 from L41Rebate
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1000000

/-- These are relative landing coordinates, after removing
deliberate immediate Queen captures as Black options. -/
def remainingSecond76 : List P45 :=
  [(-3,2),(-2,2),(-1,2),(0,2),(1,2),(4,2),
   (3,-4),(3,-3),(3,-2),(3,4),(3,5),
   (-1,6),(0,5),(1,4),(2,3),(4,1),(5,0),(6,-1),
   (-1,-2),(0,-1)]

local macro "map76" : tactic =>
  `(tactic| (simp [atL74,diagQueen76,add45,OnBoard,DefenseLine,close57,KAdj,abs_le,
    Prod.ext_iff,remainingSecond76] at * <;> omega))

private theorem secondRay76 {l : ℕ} {u v : ℤ}
    (m : WMove (2*l+1) (0,0) (qFirst74 l) (qSeed74 l) (0,0) (atL74 l (u,v))) :
    (u=3 ∨ v=2 ∨ u-v=1 ∨ u+v=5) ∧ (u≠3 ∨ v≠2) ∧ OnBoard (2*l+1) (atL74 l (u,v)) := by
  rcases m with K|Qc
  · exact (K.2.2.1.1 rfl).elim
  · have line : DefenseLine (qFirst74 l) (atL74 l (u,v)) := by
      by_contra off
      apply centre_not_attacked (w:=(0,0)) off
      obtain ⟨d,dd,k,hk,e,free⟩ := Qc.2.2.2.2
      exact ⟨d,dd,k,hk,e,fun j jl jh z => free j jl jh (Or.inl z)⟩
    have nq := changed41 Qc.2.2.2.2
    exact ⟨by map76,by map76,Qc.2.1⟩

private theorem remainingProof76 {u v : ℤ}
    (r : u=3 ∨ v=2 ∨ u-v=1 ∨ u+v=5) (neq : u≠3 ∨ v≠2)
    (nc : ¬ ((v=2 ∧ (u≤ -4 ∨ u=2 ∨ 5≤u)) ∨
        (u=3 ∧ (v≤ -5 ∨ v=3 ∨ 6≤v)) ∨
        (u+v=5 ∧ (u≤ -2 ∨ 7≤u))))
    (nd : ¬ (u-v=1 ∧ (v≤ -3 ∨ 3≤v)))
    (nt : ¬ ((u≠2 ∨ v≠0) ∧ 1≤u ∧ u≤3 ∧ -1≤v ∧ v≤1)) :
    (u,v)∈remainingSecond76 := by
  rcases r with hor|vert|plus|minus
  · subst u
    have notClear : ¬(v≤ -5 ∨ v=3 ∨ 6≤v) := fun h => nc (Or.inr (Or.inl ⟨rfl,h⟩))
    have away : ¬(-1≤v ∧ v≤1) := fun h => nt ⟨Or.inl (by decide),by decide,by decide,h⟩
    have small : v= -4 ∨ v= -3 ∨ v= -2 ∨ v=4 ∨ v=5 := by omega
    rcases small with rfl|rfl|rfl|rfl|rfl <;> decide
  · subst v
    have notClear : ¬(u≤ -4 ∨ u=2 ∨ 5≤u) := fun h => nc (Or.inl ⟨rfl,h⟩)
    have small : u= -3 ∨ u= -2 ∨ u= -1 ∨ u=0 ∨ u=1 ∨ u=4 := by omega
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · have h : u=v+1 := by omega
    subst u
    have band : -2≤v ∧ v≤2 := by omega
    have no1 : v≠0 := by intro e; apply nt; omega
    have no2 : v≠1 := by intro e; apply nt; omega
    have small : v= -2 ∨ v= -1 := by omega
    rcases small with rfl|rfl <;> decide
  · have h : v=5-u := by omega
    subst v
    have notClear : ¬(u≤ -2 ∨ 7≤u) := fun h => nc (Or.inr (Or.inr ⟨by omega,h⟩))
    have small : u= -1 ∨ u=0 ∨ u=1 ∨ u=2 ∨ u=4 ∨ u=5 ∨ u=6 := by omega
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem secondMap76 {l k : ℕ} {u v : ℤ} (big : 9≤l)
    (m : WMove (2*l+1) (0,0) (qFirst74 l) (qSeed74 l) (0,0) (atL74 l (u,v)))
    (all : ∀ f, BMove (2*l+1) (0,0) (atL74 l (u,v)) (qSeed74 l) f →
      f≠atL74 l (u,v) ∧ Win (2*l+1) k (0,0) (atL74 l (u,v)) f) :
    (u,v)∈remainingSecond76 ∨ 3*(l:ℤ)-6≤((k+2:ℕ):ℤ) ∨ Nonempty (NamedBill76 l (k+2)) := by
  have info := secondRay76 m
  by_cases c : ClearSix76 l (atL74 l (u,v))
  · have rep : BMove (2*l+1) (0,0) (atL74 l (u,v)) (qSeed74 l) (inwardSeat75 l) ∧
      inwardSeat75 l≠atL74 l (u,v) :=
      legalOff57 (by map76) (by map76) (by map76) (c (1,0) (by decide))
    exact Or.inr (clearSecond76 big m c (all _ rep.1).2)
  by_cases d : u-v=1 ∧ (v≤ -3 ∨ 3≤v)
  · have eq : u=v+1 := by omega
    subst u
    have r := diagReply76 big d.2
    have t := diagBill76 big d.2 (by have h := info.2.2; map76)
      (by have h := info.2.2; map76) (all _ r.1).2
    exact Or.inr t
  by_cases take : KAdj (qSeed74 l) (atL74 l (u,v))
  · have rep : BMove (2*l+1) (0,0) (atL74 l (u,v)) (qSeed74 l) (atL74 l (u,v)) :=
      ⟨info.2.2,take,by map76,by map76,Or.inl rfl⟩
    exact ((all _ rep).1 rfl).elim
  left
  have nc := mt ((clearRay76 info.1).mpr) c
  apply remainingProof76 info.1 info.2.1 nc d
  intro h
  apply take
  simp [KAdj,abs_le,atL74,add45,Prod.ext_iff]
  omega

#print axioms remainingProof76
#print axioms secondMap76
end OMA.S_oeis_a225551.SolLower76
