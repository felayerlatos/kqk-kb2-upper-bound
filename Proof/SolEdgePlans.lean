module
public import SolLegacy04
@[expose] public section
namespace OMA.S_oeis_a225551.SouthD4
open StraightTurn EvenWindow KnightRun SolCert
open EdgeBridge (After tr)
private theorem edge0 {n : ℕ} (a : ℤ) (fit : Fits n a edgeBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (2,0)) :=
  liftBudget (edgeNode21 fit) (by decide : 8≤9)
private theorem edge1 {n : ℕ} (a : ℤ) (fit : Fits n a edgeBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (2,1)) :=
  edgeNode72 fit
private theorem edge2 {n : ℕ} (a : ℤ) (fit : Fits n a edgeBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (2,2)) :=
  edgeNode208 fit
private theorem edge3 {n : ℕ} (a : ℤ) (fit : Fits n a edgeBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (2,3)) :=
  edgeNode323 fit
private theorem edge4 {n : ℕ} (a : ℤ) (fit : Fits n a edgeBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (3,0)) :=
  liftBudget (edgeNode324 fit) (by decide : 5≤9)
private theorem edge5 {n : ℕ} (a : ℤ) (fit : Fits n a edgeBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (3,1)) :=
  liftBudget (edgeNode338 fit) (by decide : 7≤9)
private theorem edge6 {n : ℕ} (a : ℤ) (fit : Fits n a edgeBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (3,2)) :=
  edgeNode370 fit
private theorem edge7 {n : ℕ} (a : ℤ) (fit : Fits n a edgeBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (3,4)) :=
  edgeNode383 fit
private theorem edge8 {n : ℕ} (a : ℤ) (fit : Fits n a edgeBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (4,0)) :=
  liftBudget (edgeNode386 fit) (by decide : 5≤9)
private theorem edge9 {n : ℕ} (a : ℤ) (fit : Fits n a edgeBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (4,1)) :=
  liftBudget (edgeNode392 fit) (by decide : 8≤9)
private theorem edge10 {n : ℕ} (a : ℤ) (fit : Fits n a edgeBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (4,3)) :=
  liftBudget (edgeNode408 fit) (by decide : 7≤9)
private theorem edge11 {n : ℕ} (a : ℤ) (fit : Fits n a edgeBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (4,4)) :=
  edgeNode473 fit
private theorem edge12 {n : ℕ} (a : ℤ) (fit : Fits n a edgeBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (5,0)) :=
  liftBudget (edgeNode475 fit) (by decide : 5≤9)
private theorem edge13 {n : ℕ} (a : ℤ) (fit : Fits n a edgeBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (5,2)) :=
  liftBudget (edgeNode476 fit) (by decide : 6≤9)
private theorem edge14 {n : ℕ} (a : ℤ) (fit : Fits n a edgeBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (5,3)) :=
  edgeNode487 fit
private theorem edge15 {n : ℕ} (a : ℤ) (fit : Fits n a edgeBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (5,4)) :=
  edgeNode507 fit
private theorem edge16 {n : ℕ} (a : ℤ) (fit : Fits n a edgeBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (6,1)) :=
  liftBudget (edgeNode508 fit) (by decide : 4≤9)
private theorem edge17 {n : ℕ} (a : ℤ) (fit : Fits n a edgeBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (6,2)) :=
  liftBudget (edgeNode510 fit) (by decide : 5≤9)
private theorem edge18 {n : ℕ} (a : ℤ) (fit : Fits n a edgeBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (6,3)) :=
  edgeNode526 fit
private theorem edge19 {n : ℕ} (a : ℤ) (fit : Fits n a edgeBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (6,4)) :=
  edgeNode548 fit
theorem edgeBase {n : ℕ} (f y : ℤ) (big : 13<n) (cell : 2≤f ∧ f≤6 ∧ 0≤y ∧ y<5 ∧ f-1≠5-y) : Win n 9 (8,2) (1,5) (f,y) := by
  have fit : Fits n 0 edgeBox := by simp [Fits,edgeBox];omega
  obtain ⟨_,_,_,_,_⟩:=cell
  have ff : f=2 ∨ f=3 ∨ f=4 ∨ f=5 ∨ f=6 := by omega
  have yy : y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=4 := by omega
  rcases ff with rfl|rfl|rfl|rfl|rfl <;> rcases yy with rfl|rfl|rfl|rfl|rfl <;> first | omega | exact edge0 0 fit | exact edge1 0 fit | exact edge2 0 fit | exact edge3 0 fit | exact edge4 0 fit | exact edge5 0 fit | exact edge6 0 fit | exact edge7 0 fit | exact edge8 0 fit | exact edge9 0 fit | exact edge10 0 fit | exact edge11 0 fit | exact edge12 0 fit | exact edge13 0 fit | exact edge14 0 fit | exact edge15 0 fit | exact edge16 0 fit | exact edge17 0 fit | exact edge18 0 fit | exact edge19 0 fit
end OMA.S_oeis_a225551.SouthD4
