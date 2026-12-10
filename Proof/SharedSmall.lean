import FringeKernel
namespace OMA.S_oeis_a225551.Shared
open CornerFringe
def endRow : ℕ → Node
| 0 => ⟨⟨(0,2),(3,3),(1,0),(0,2),(1,1),1,[]⟩,9,9⟩
| 1 => ⟨⟨(1,2),(3,3),(1,0),(1,2),(1,1),1,[]⟩,9,9⟩
| 2 => ⟨⟨(0,2),(3,3),(2,0),(1,2),(3,3),2,[1]⟩,9,9⟩
| 3 => ⟨⟨(0,1),(3,3),(2,1),(0,2),(3,3),3,[0, 2]⟩,9,9⟩
| 4 => ⟨⟨(0,0),(3,3),(2,0),(0,1),(3,3),4,[3]⟩,9,9⟩
| 5 => ⟨⟨(2,2),(4,3),(2,0),(2,2),(2,1),1,[]⟩,9,9⟩
| 6 => ⟨⟨(1,1),(4,3),(3,0),(2,2),(4,3),2,[5]⟩,9,9⟩
| 7 => ⟨⟨(1,0),(4,3),(3,1),(1,1),(4,3),3,[6]⟩,9,9⟩
| 8 => ⟨⟨(0,0),(4,3),(3,0),(1,0),(4,3),4,[7]⟩,9,9⟩
| 9 => ⟨⟨(2,2),(6,1),(3,0),(2,2),(5,0),1,[]⟩,9,9⟩
| 10 => ⟨⟨(1,1),(6,1),(4,0),(2,2),(6,1),2,[9]⟩,9,9⟩
| 11 => ⟨⟨(0,0),(6,1),(3,0),(1,1),(6,1),3,[10]⟩,9,9⟩
| 12 => ⟨⟨(0,0),(4,3),(2,0),(0,0),(6,1),4,[11]⟩,9,9⟩
| 13 => ⟨⟨(3,2),(7,1),(4,0),(3,2),(6,0),1,[]⟩,9,9⟩
| 14 => ⟨⟨(2,1),(7,1),(5,0),(3,2),(7,1),2,[13]⟩,9,9⟩
| 15 => ⟨⟨(1,0),(7,1),(4,0),(2,1),(7,1),3,[14]⟩,9,9⟩
| 16 => ⟨⟨(0,0),(7,1),(5,0),(1,0),(7,1),4,[15]⟩,9,9⟩
| 17 => ⟨⟨(1,2),(5,1),(2,0),(1,2),(4,0),1,[]⟩,9,9⟩
| 18 => ⟨⟨(0,1),(5,1),(3,0),(1,2),(5,1),2,[17]⟩,9,9⟩
| 19 => ⟨⟨(0,0),(5,1),(2,0),(0,1),(5,1),3,[18]⟩,9,9⟩
| 20 => ⟨⟨(0,0),(7,1),(3,0),(0,0),(5,1),4,[19]⟩,9,9⟩
| 21 => ⟨⟨(0,0),(5,3),(4,0),(0,0),(7,1),5,[16, 20]⟩,9,9⟩
| 22 => ⟨⟨(0,0),(5,3),(3,0),(0,0),(5,1),4,[19]⟩,9,9⟩
| 23 => ⟨⟨(1,0),(8,1),(5,0),(1,0),(7,1),4,[15]⟩,9,9⟩
| 24 => ⟨⟨(0,0),(8,1),(6,0),(1,0),(8,1),5,[23]⟩,9,9⟩
| 25 => ⟨⟨(0,0),(8,1),(4,0),(0,0),(6,1),4,[11]⟩,9,9⟩
| 26 => ⟨⟨(0,0),(6,3),(5,0),(0,0),(8,1),6,[24, 25]⟩,9,9⟩
| 27 => ⟨⟨(0,0),(6,3),(4,0),(0,0),(6,1),4,[11]⟩,9,9⟩
| 28 => ⟨⟨(0,0),(5,2),(2,0),(0,0),(6,1),4,[11]⟩,9,9⟩
| 29 => ⟨⟨(0,0),(4,2),(3,0),(0,0),(5,1),4,[19]⟩,9,9⟩
| 30 => ⟨⟨(0,0),(6,2),(3,0),(0,0),(5,1),4,[19]⟩,9,9⟩
| 31 => ⟨⟨(0,0),(5,2),(4,0),(0,0),(6,1),4,[11]⟩,9,9⟩
| 32 => ⟨⟨(0,0),(7,2),(4,0),(0,0),(6,1),4,[11]⟩,9,9⟩
| 33 => ⟨⟨(0,0),(7,1),(4,0),(0,0),(6,1),4,[11]⟩,9,9⟩
| 34 => ⟨⟨(0,0),(6,2),(5,0),(0,0),(7,1),5,[33]⟩,9,9⟩
| 35 => ⟨⟨(0,0),(8,2),(5,0),(0,0),(7,1),5,[33]⟩,9,9⟩
| 36 => ⟨⟨(0,0),(8,1),(5,0),(0,0),(7,1),5,[33]⟩,9,9⟩
| 37 => ⟨⟨(0,0),(7,2),(6,0),(0,0),(8,1),6,[36]⟩,9,9⟩
| 38 => ⟨⟨(0,0),(9,2),(6,0),(0,0),(8,1),6,[36]⟩,9,9⟩
| 39 => ⟨⟨(2,2),(7,1),(4,0),(2,2),(6,1),2,[9]⟩,9,9⟩
| 40 => ⟨⟨(1,1),(7,1),(5,0),(2,2),(7,1),3,[39]⟩,9,9⟩
| 41 => ⟨⟨(1,1),(7,1),(3,0),(1,1),(6,1),3,[10]⟩,9,9⟩
| 42 => ⟨⟨(1,1),(5,3),(4,0),(1,1),(7,1),4,[40, 41]⟩,9,9⟩
| 43 => ⟨⟨(1,1),(7,1),(4,0),(2,1),(7,1),3,[14]⟩,9,9⟩
| 44 => ⟨⟨(1,1),(5,3),(3,0),(1,1),(7,1),4,[43]⟩,9,9⟩
| 45 => ⟨⟨(4,2),(6,3),(4,0),(4,2),(4,1),1,[]⟩,9,9⟩
| 46 => ⟨⟨(3,1),(6,3),(5,0),(4,2),(6,3),2,[45]⟩,9,9⟩
| 47 => ⟨⟨(2,2),(6,3),(5,1),(3,1),(6,3),3,[46]⟩,9,9⟩
| 48 => ⟨⟨(2,2),(6,3),(4,0),(2,2),(6,1),2,[9]⟩,9,9⟩
| 49 => ⟨⟨(1,1),(6,3),(5,0),(2,2),(6,3),4,[47, 48]⟩,9,9⟩
| 50 => ⟨⟨(2,2),(6,1),(2,0),(2,2),(5,0),1,[]⟩,9,9⟩
| 51 => ⟨⟨(3,2),(6,1),(3,0),(3,2),(5,0),1,[]⟩,9,9⟩
| 52 => ⟨⟨(2,2),(6,1),(4,0),(3,2),(6,1),2,[51]⟩,9,9⟩
| 53 => ⟨⟨(1,1),(6,1),(3,0),(2,2),(6,1),3,[50, 52]⟩,9,9⟩
| 54 => ⟨⟨(1,1),(6,3),(4,0),(1,1),(6,1),4,[53]⟩,9,9⟩
| 55 => ⟨⟨(1,1),(6,2),(3,0),(1,1),(6,1),3,[10]⟩,9,9⟩
| 56 => ⟨⟨(1,1),(5,2),(4,0),(1,1),(6,1),4,[53]⟩,9,9⟩
| 57 => ⟨⟨(1,1),(7,2),(4,0),(1,1),(6,1),4,[53]⟩,9,9⟩
| 58 => ⟨⟨(1,1),(6,2),(5,0),(1,1),(7,1),4,[43]⟩,9,9⟩
| 59 => ⟨⟨(1,1),(8,2),(5,0),(1,1),(7,1),4,[43]⟩,9,9⟩
| 60 => ⟨⟨(1,1),(8,1),(5,0),(1,1),(7,1),4,[43]⟩,9,9⟩
| 61 => ⟨⟨(1,1),(7,2),(6,0),(1,1),(8,1),5,[60]⟩,9,9⟩
| 62 => ⟨⟨(1,1),(9,2),(6,0),(1,1),(8,1),5,[60]⟩,9,9⟩
| _ => default
private theorem checked : ∀ i < 63, leafOK endRow 63 i=true := by
  intro i hi;interval_cases i <;> decide
private theorem root0 {n : ℕ} (big : 9<n) : Win n 4 (0,0) (3,3) (2,0) :=
  bottom endRow 63 checked 4 4 (by decide) (by decide) (by exact ⟨big,big⟩)
private theorem root1 {n : ℕ} (big : 9<n) : Win n 5 (0,0) (4,3) (3,0) :=
  bottom endRow 63 checked 5 8 (by decide) (by decide) (by exact ⟨big,big⟩)
private theorem root2 {n : ℕ} (big : 9<n) : Win n 5 (0,0) (4,3) (2,0) :=
  bottom endRow 63 checked 5 12 (by decide) (by decide) (by exact ⟨big,big⟩)
private theorem root3 {n : ℕ} (big : 9<n) : Win n 6 (0,0) (5,3) (4,0) :=
  bottom endRow 63 checked 6 21 (by decide) (by decide) (by exact ⟨big,big⟩)
private theorem root4 {n : ℕ} (big : 9<n) : Win n 6 (0,0) (5,3) (3,0) :=
  bottom endRow 63 checked 6 22 (by decide) (by decide) (by exact ⟨big,big⟩)
private theorem root5 {n : ℕ} (big : 9<n) : Win n 7 (0,0) (6,3) (5,0) :=
  bottom endRow 63 checked 7 26 (by decide) (by decide) (by exact ⟨big,big⟩)
private theorem root6 {n : ℕ} (big : 9<n) : Win n 7 (0,0) (6,3) (4,0) :=
  bottom endRow 63 checked 7 27 (by decide) (by decide) (by exact ⟨big,big⟩)
private theorem root7 {n : ℕ} (big : 9<n) : Win n 5 (0,0) (5,2) (2,0) :=
  bottom endRow 63 checked 5 28 (by decide) (by decide) (by exact ⟨big,big⟩)
private theorem root8 {n : ℕ} (big : 9<n) : Win n 4 (0,0) (4,2) (3,0) :=
  bottom endRow 63 checked 4 29 (by decide) (by decide) (by exact ⟨big,big⟩)
private theorem root9 {n : ℕ} (big : 9<n) : Win n 6 (0,0) (6,2) (3,0) :=
  bottom endRow 63 checked 6 30 (by decide) (by decide) (by exact ⟨big,big⟩)
private theorem root10 {n : ℕ} (big : 9<n) : Win n 5 (0,0) (5,2) (4,0) :=
  bottom endRow 63 checked 5 31 (by decide) (by decide) (by exact ⟨big,big⟩)
private theorem root11 {n : ℕ} (big : 9<n) : Win n 7 (0,0) (7,2) (4,0) :=
  bottom endRow 63 checked 7 32 (by decide) (by decide) (by exact ⟨big,big⟩)
private theorem root12 {n : ℕ} (big : 9<n) : Win n 6 (0,0) (6,2) (5,0) :=
  bottom endRow 63 checked 6 34 (by decide) (by decide) (by exact ⟨big,big⟩)
private theorem root13 {n : ℕ} (big : 9<n) : Win n 8 (0,0) (8,2) (5,0) :=
  bottom endRow 63 checked 8 35 (by decide) (by decide) (by exact ⟨big,big⟩)
private theorem root14 {n : ℕ} (big : 9<n) : Win n 7 (0,0) (7,2) (6,0) :=
  bottom endRow 63 checked 7 37 (by decide) (by decide) (by exact ⟨big,big⟩)
private theorem root15 {n : ℕ} (big : 9<n) : Win n 9 (0,0) (9,2) (6,0) :=
  bottom endRow 63 checked 9 38 (by decide) (by decide) (by exact ⟨big,big⟩)
private theorem root16 {n : ℕ} (big : 9<n) : Win n 4 (1,1) (4,3) (3,0) :=
  bottom endRow 63 checked 4 6 (by decide) (by decide) (by exact ⟨big,big⟩)
private theorem root17 {n : ℕ} (big : 9<n) : Win n 5 (1,1) (5,3) (4,0) :=
  bottom endRow 63 checked 5 42 (by decide) (by decide) (by exact ⟨big,big⟩)
private theorem root18 {n : ℕ} (big : 9<n) : Win n 5 (1,1) (5,3) (3,0) :=
  bottom endRow 63 checked 5 44 (by decide) (by decide) (by exact ⟨big,big⟩)
private theorem root19 {n : ℕ} (big : 9<n) : Win n 6 (1,1) (6,3) (5,0) :=
  bottom endRow 63 checked 6 49 (by decide) (by decide) (by exact ⟨big,big⟩)
private theorem root20 {n : ℕ} (big : 9<n) : Win n 6 (1,1) (6,3) (4,0) :=
  bottom endRow 63 checked 6 54 (by decide) (by decide) (by exact ⟨big,big⟩)
private theorem root21 {n : ℕ} (big : 9<n) : Win n 5 (1,1) (6,2) (3,0) :=
  bottom endRow 63 checked 5 55 (by decide) (by decide) (by exact ⟨big,big⟩)
private theorem root22 {n : ℕ} (big : 9<n) : Win n 4 (1,1) (5,2) (4,0) :=
  bottom endRow 63 checked 4 56 (by decide) (by decide) (by exact ⟨big,big⟩)
private theorem root23 {n : ℕ} (big : 9<n) : Win n 6 (1,1) (7,2) (4,0) :=
  bottom endRow 63 checked 6 57 (by decide) (by decide) (by exact ⟨big,big⟩)
private theorem root24 {n : ℕ} (big : 9<n) : Win n 5 (1,1) (6,2) (5,0) :=
  bottom endRow 63 checked 5 58 (by decide) (by decide) (by exact ⟨big,big⟩)
private theorem root25 {n : ℕ} (big : 9<n) : Win n 7 (1,1) (8,2) (5,0) :=
  bottom endRow 63 checked 7 59 (by decide) (by decide) (by exact ⟨big,big⟩)
private theorem root26 {n : ℕ} (big : 9<n) : Win n 6 (1,1) (7,2) (6,0) :=
  bottom endRow 63 checked 6 61 (by decide) (by decide) (by exact ⟨big,big⟩)
private theorem root27 {n : ℕ} (big : 9<n) : Win n 8 (1,1) (9,2) (6,0) :=
  bottom endRow 63 checked 8 62 (by decide) (by decide) (by exact ⟨big,big⟩)
theorem shortEnd {n : ℕ} {a u h b : ℤ} (king : a=0 ∨ a=1) (big : 9<n) (low : a+2≤b ∧ b≤6)
    (how : (h=3 ∧ u≤6 ∧ (b=u-1 ∨ b=u-2)) ∨ (h=2 ∧ (u=b+1 ∨ u=b+3) ∧ a+4≤u)) :
    Win n (if h=3 then (u+1-a).toNat else (u-a).toNat) (a,a) (u,h) (b,0) := by
  have A : 3≤u ∧ u≤9 := by omega
  have H : h=2 ∨ h=3 := by omega
  have bl : 2≤b := by omega
  have bh := low.2
  obtain ⟨lo,hi⟩:=A;rcases king with rfl|rfl <;> rcases H with rfl|rfl <;> interval_cases u <;> interval_cases b <;>
    first | omega | exact root0 big | exact root1 big | exact root2 big | exact root3 big | exact root4 big | exact root5 big | exact root6 big | exact root7 big | exact root8 big | exact root9 big | exact root10 big | exact root11 big | exact root12 big | exact root13 big | exact root14 big | exact root15 big | exact root16 big | exact root17 big | exact root18 big | exact root19 big | exact root20 big | exact root21 big | exact root22 big | exact root23 big | exact root24 big | exact root25 big | exact root26 big | exact root27 big
#print axioms shortEnd
end OMA.S_oeis_a225551.Shared
