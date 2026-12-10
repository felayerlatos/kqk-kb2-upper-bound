import Timed
namespace OMA.S_oeis_a225551.TimedHandoff
open StraightTurn
/-- A legal prefix of the fixed-queen policy, with an actual black response
at every step. Coordinates are measured from the physical southwest corner. -/
inductive Chase (n c r : ℕ) : ℕ → (ℤ × ℤ) → (ℤ × ℤ) → Prop where
  | start : Chase n c r 0 ((c:ℤ),(c:ℤ)+3) ((c:ℤ)-2,(r:ℤ)-1)
  | step {t : ℕ} {i h x y I H f g : ℤ} :
    Chase n c r t (i,h) (x,y) → ¬(|i-x| ≤ 1 ∧ h=(r:ℤ)+1) →
    I=(if x+1 < i then i-1 else x) → H=max ((r:ℤ)+1) (h-1) →
    WMove n (i,h) (c,r) (x,y) (I,H) (c,r) →
    BMove n (I,H) (c,r) (x,y) (f,g) → Chase n c r (t+1) (I,H) (f,g)

private theorem down {n c r t : ℕ} {i h x y I f g : ℤ}
    (path : Chase n c r t (i,h) (x,y)) (cage : Cell c r x y) (next : Cell c r f g)
    (adj : KAdj (x,y) (f,g)) (high : (r:ℤ)+1 < h ∧ h < n)
    (old : c < n) (newfile : 0 ≤ I ∧ I < n ∧ |i-I| ≤ 1)
    (rule : I=if x+1 < i then i-1 else x) :
    Chase n c r (t+1) (I,h-1) (f,g) := by
  have cp := cage;unfold Cell at cp
  apply Chase.step path (by omega) rule (by omega)
  · left;exact ⟨rfl,by simp [OnBoard];omega,by simp [KAdj,Prod.ext_iff,abs_le] at *;omega,
      by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,by simp [KAdj,Prod.ext_iff,abs_le];omega⟩
  · exact (cage_move (by omega) (by omega) (by omega) cage).2 ⟨adj,next⟩

theorem cycle_prefix {n c r : ℕ} (rlo : 3 ≤ r) (space : c+3 < n) (height : r+1 ≤ c)
    (k : ℕ) (can : 2*k+r+1 ≤ c) :
    Chase n c r (3+2*k) ((c:ℤ)-2,(c:ℤ)-2*k) ((c:ℤ)-3,(r:ℤ)-2) := by
  have p : Cell c r ((c:ℤ)-2) ((r:ℤ)-1) := by unfold Cell;omega
  have q : Cell c r ((c:ℤ)-3) ((r:ℤ)-2) := by unfold Cell;omega
  have pq : KAdj ((c:ℤ)-2,(r:ℤ)-1) ((c:ℤ)-3,(r:ℤ)-2) := by simp [KAdj,Prod.ext_iff]
  have qp : KAdj ((c:ℤ)-3,(r:ℤ)-2) ((c:ℤ)-2,(r:ℤ)-1) := by simp [KAdj,Prod.ext_iff]
  induction k with
  | zero =>
    have a := down (I:=(c:ℤ)-1) (Chase.start (n:=n) (c:=c) (r:=r)) p q pq
      (by omega) (by omega) (by simp;omega) (by split_ifs <;> omega)
    have b := down (I:=(c:ℤ)-2) a q p qp (by omega) (by omega)
      (by simp;omega) (by split_ifs <;> omega)
    have d := down (I:=(c:ℤ)-2) b p q pq (by omega) (by omega)
      (by simp;omega) (by split_ifs <;> omega)
    convert d using 1 <;> simp <;> omega
  | succ k ih =>
    have a := down (I:=(c:ℤ)-3) (ih (by omega)) q p qp (by omega) (by omega)
      (by simp;omega) (by split_ifs <;> omega)
    have b := down (I:=(c:ℤ)-2) a p q pq (by omega) (by omega)
      (by simp;omega) (by split_ifs <;> omega)
    convert b using 1 <;> (first | omega | (simp [Prod.ext_iff] <;> omega))

theorem straight_start {n c r : ℕ} (hc : 3 ≤ c) (hr : 3 ≤ r) (height : r ≤ c+1) (space : c+3 < n) :
    Start n ((c:ℤ),(c:ℤ)+3) (c,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  refine ⟨by simp [OnBoard];omega,by simp [OnBoard];omega,by simp [OnBoard];omega,
    by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,
    by simp [KAdj,Prod.ext_iff,abs_le],?_⟩
  intro hit
  have := KnightRun.rayShape hit
  omega

theorem reachable_family (r : ℕ) (depth : 10 ≤ r) :
    let c := 5*r+1
    let n := 12*r+30
    let t := c+2-r
    Chase n c r t ((c:ℤ)-2,(r:ℤ)+1) ((c:ℤ)-3,(r:ℤ)-2) := by
  dsimp only
  have H := cycle_prefix (n:=12*r+30) (c:=5*r+1) (r:=r) (by omega) (by omega) (by omega)
    (2*r) (by omega)
  convert H using 1 <;> (first | omega | (simp [Prod.ext_iff] <;> omega))
#print axioms reachable_family
end OMA.S_oeis_a225551.TimedHandoff
