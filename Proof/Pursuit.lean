import SquareRoutes
import LandingBase
namespace OMA.S_oeis_a225551.SkewPursuit
open KnightRun StraightTurn
set_option maxHeartbeats 1500000
local macro "coord" : tactic => `(tactic| (simp [Prod.ext_iff,abs_le,OnBoard,KAdj] <;> omega))

/-- With the white king below every possible destination of the black king, all
three southwestern queen rays stay clear up to and including those destinations. -/
theorem below_cage {n : ℕ} {s L i j x y f g : ℤ} (hs : s<n) (hL : L<n)
    (low : j+3 ≤ y) (p : Cell s L x y) :
    BMove n (i,j) (s,L) (x,y) (f,g) ↔ KAdj (x,y) (f,g) ∧ Cell s L f g := by
  unfold Cell at *
  constructor
  · rintro ⟨on,adj,_,_,hit⟩
    have step := adj
    simp [KAdj,Prod.ext_iff,abs_le] at step
    have safe := hit.resolve_left (by simp [Prod.ext_iff];omega)
    have nf : f≠s := by
      rintro rfl;apply safe
      refine ⟨(0,-1),by decide,(L-g).toNat,by omega,by simp [Prod.ext_iff];omega,?_⟩
      intro k _ _;simp [Prod.ext_iff];omega
    have ng : g≠L := by
      rintro rfl;apply safe
      refine ⟨(-1,0),by decide,(s-f).toNat,by omega,by simp [Prod.ext_iff];omega,?_⟩
      intro k _ _;simp [Prod.ext_iff];omega
    have nd : s-f≠L-g := by
      intro eq;apply safe
      refine ⟨(-1,-1),by decide,(s-f).toNat,by omega,by simp [Prod.ext_iff];omega,?_⟩
      intro k _ _;simp [Prod.ext_iff];omega
    simp [OnBoard] at on
    exact ⟨adj,by omega⟩
  · rintro ⟨adj,cell⟩
    have step := adj
    simp [KAdj,Prod.ext_iff,abs_le] at step
    refine ⟨by coord,adj,by coord,by coord,Or.inr ?_⟩
    intro hit;have := rayShape hit;omega

/-- The stopping position carries the actual file, rank and time spent.
Every continuation raises the white rank by one even if Black runs north. -/
theorem chase {n : ℕ} {s L D : ℤ} (wide : s+40 ≤ L) (west : L-s+19 ≤ s)
    (board : 2*L+5 ≤ n) (reserve : 0 ≤ D)
    (finish : ∀ (k : ℕ) (i j x y : ℤ), 21 ≤ x → x< s → y+3<n →
      x+22 ≤ y → x+y+23 ≤ n → 2 ≤ y-j → y-j ≤ 3 → 1 ≤ i-x → i-x ≤ 3 →
      y<L → L<n → s<n → 3*s+5 ≤ k → Win n k (i,j) (s,L) (x,y))
    (k : ℕ) (t i j x y : ℤ) (clock : (k:ℤ)+t=2*s+L+1+D)
    (time : 0 ≤ t) (rank : j=s+1+t) (lag : 1 ≤ i-x ∧ i-x ≤ 3)
    (hist : s-2-t ≤ x ∧ L-2-t ≤ y) (sep : j+2 ≤ y) (cell : Cell s L x y) :
    Win n k (i,j) (s,L) (x,y) := by
  induction k generalizing t i j x y with
  | zero => unfold Cell at cell;omega
  | succ k ih =>
    have box := cell
    unfold Cell at box
    by_cases ready : y-j ≤ 3
    · apply finish <;> omega
    have leg : WMove n (i,j) (s,L) (x,y) (x+2,j+1) (s,L) := by
      left;exact ⟨rfl,by coord,by coord,by coord,by coord,by coord⟩
    have spec := fun f g => @below_cage n s L (x+2) (j+1) x y f g (by omega) (by omega) (by omega) cell
    obtain ⟨f,g,lg⟩ := cage_live (by omega) (by omega) cell
    refine ⟨_,_,leg,Or.inr ⟨(f,g),(spec f g).2 lg⟩,?_⟩
    rintro ⟨F,G⟩ mv
    obtain ⟨adj,cell'⟩ := (spec F G).1 mv
    simp [KAdj,Prod.ext_iff,abs_le] at adj
    refine ⟨by unfold Cell at cell';coord,ih (t+1) (x+2) (j+1) F G ?_ (by omega) (by omega)
      (by omega) (by omega) (by omega) cell'⟩
    omega
end OMA.S_oeis_a225551.SkewPursuit