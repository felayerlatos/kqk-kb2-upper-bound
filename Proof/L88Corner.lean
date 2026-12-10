import L88Game

namespace OMA.S_oeis_a225551.SolLower88
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower68 SolLower87

set_option linter.unusedSimpArgs false

/-- Immediately after ANY four-face remount, every physical
face must have one layer; it is not a selection assumption. -/
theorem paidStock88 {n : ℕ} {F : R45} {b f : P45}
    (old : floors45 n F b) (hop : KAdj b f) :
    Stock68 n (fun s=>F s-2) f := by
  intro s
  have v := old s
  have h := abs_le.mp (kingSide42 (n:=n) s hop)
  dsimp only
  omega

/-- If one King reply immediately after the payment uses up
all stock on a side, BOTH Black moves went outward on that
side, which was already cold before payment. -/
theorem coldOneAfterPaid88 {n : ℕ} {F : R45} {b f g : P45} {s : Side42}
    (old : floors45 n F b) (a : KAdj b f) (d : KAdj f g)
    (cold : sideDist42 n s g=F s-2) :
    sideDist42 n s b=F s ∧ sideDist42 n s f=F s-1 := by
  have h := abs_le.mp (kingSide42 (n:=n) s a)
  have j := abs_le.mp (kingSide42 (n:=n) s d)
  have cap := old s
  omega

theorem cornerOneAfterPaid88 {n : ℕ} {F : R45} {b f g : P45}
    (old : floors45 n F b) (a : KAdj b f) (d : KAdj f g)
    (west : sideDist42 n .west g=F .west-2)
    (south : sideDist42 n .south g=F .south-2) :
    f=(b.1-1,b.2-1) ∧ g=(b.1-2,b.2-2) ∧ b=(F .west,F .south) := by
  have h := coldOneAfterPaid88 old a d west
  have j := coldOneAfterPaid88 old a d south
  simp [sideDist42,Prod.ext_iff] at *
  omega

#print axioms paidStock88
#print axioms coldOneAfterPaid88
#print axioms cornerOneAfterPaid88
end OMA.S_oeis_a225551.SolLower88
