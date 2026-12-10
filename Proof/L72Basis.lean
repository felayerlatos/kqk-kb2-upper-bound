import L71Join

namespace OMA.S_oeis_a225551.SolLower72
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71
set_option linter.unnecessarySeqFocus false

/-- At a fixed residual clock k, the other prices must really
fail Mount. A missing static pane or Stock at the first reply
does not suffice to call a price geometrically unavailable. -/
def Solo72 (n k : ℕ) (F : R45) (w Q b : P45) (a : Side42) : Prop :=
  Mount68 n k (dec68 F (some a)) w Q b ∧
  ¬Mount68 n k (dec68 F none) w Q b ∧
  ∀ c ≠ a, ¬Mount68 n k (dec68 F (some c)) w Q b

def Sat72 (R : R45) (z p : ℕ) (a : Side42) : Prop :=
  2*R a=(z:ℤ)-(p:ℤ)+1

def Block72 (n k z p : ℕ) (M F R : R45) (w q Q b : P45) (a : Side42) : Prop :=
  WMove n w q b w Q ∧ Bill68 M F R z p ∧
  Sat72 R z p a ∧ Solo72 n k F w Q b a

theorem paidSponsorIff72 {n k : ℕ} {F : R45} {w Q b : P45} :
    Mount68 n k (fun s => (F s-2)+1) w Q b ↔ Mount68 n k (dec68 F none) w Q b := by
  have eq : (fun s => (F s-2)+1)=dec68 F none := by
    funext s
    simp [dec68]
    omega
  rw [eq]

theorem blockNoSponsor72 {n k z p : ℕ} {M F R : R45} {w q Q b : P45} {a : Side42}
    (block : Block72 n k z p M F R w q Q b a) :
    ¬Mount68 n k (fun s => (F s-2)+1) w Q b ∧
    ¬Bill68 M (dec68 F (some a)) (bump68 R a) (z+1) p := by
  obtain ⟨_,bill,sat,_,no,_⟩ := block
  refine ⟨fun h => no (paidSponsorIff72.mp h),?_⟩
  intro h
  have c := (bumpBudgetIff71 bill).mp h
  unfold Sat72 at sat
  omega

theorem sponsorClears72 {R : R45} {z p : ℕ} {a : Side42}
    (sat : Sat72 R z p a) :
    2*R a≤((z+1:ℕ):ℤ)-(p:ℤ) ∧ ¬Sat72 R (z+1) p a := by
  unfold Sat72 at *
  omega

/-- Only bound saturation, not evaluate win/draw. Even when the first
ordinary mount is geometrically impossible, the four-face price
itself still leaves stock at the first seat. The equivalence above
is about KEEPING that spare layer along all future King moves. -/
theorem paidAlwaysMount72 {n k : ℕ} {F : R45} {w q b : P45}
    (deep : ∀ s, 2≤F s) (wide : width45 n F) (front : floors45 n F b)
    (ne : q≠b) (apart : Apart w b) :
    StockMount68 n k (fun s => F s-2) w q b :=
  payStock68 deep wide front ne apart

theorem weakenKeep72 {n k : ℕ} {A B : P45 → Prop} {q w b : P45}
    (inc : ∀ p, A p → B p) (hold : Keep45 n A q k w b) :
    Keep45 n B q k w b := by
  induction k generalizing w b with
  | zero => exact inc _ hold
  | succ i ih =>
    refine ⟨inc _ hold.1,?_⟩
    intro U step diff apart
    obtain ⟨f,r,h⟩ := hold.2 U step diff apart
    exact ⟨f,r,h.imp id (fun h => ih h)⟩

#print axioms paidSponsorIff72
#print axioms blockNoSponsor72
#print axioms sponsorClears72
#print axioms weakenKeep72
end OMA.S_oeis_a225551.SolLower72