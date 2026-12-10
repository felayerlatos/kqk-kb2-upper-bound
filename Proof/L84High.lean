import L84Entry
import L83King

namespace OMA.S_oeis_a225551.SolLower84
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower68
  SolLower71 SolLower74 SolLower82 SolLower83

set_option linter.unusedSimpArgs false

/-- Keep the actual eligible face from the same funded continuation.
The other face, at which the black depth is low, need not be this one. -/
theorem fundedDirectional84 {n T : ℕ} {A Q B : P45} {M : R45} {m : ℤ}
    (depth : ∀ a, m≤M a) (r : FundedCut82 n T A Q B M) {s : Side42}
    (eligible : Eligible42 n r.cut.k r.cut.w r.cut.b s) :
    2*sideDist42 n s A + m - 2 ≤ 2*(T:ℤ) := by
  obtain ⟨a,thin⟩ := r.cut.thin
  have bill := r.cut.budget.2.2.2 a
  have nonneg (b : Side42) := (r.cut.budget.2.1 b).1
  have share : r.cut.R a≤total68 r.cut.R := by
    have w := nonneg .west
    have e := nonneg .east
    have s := nonneg .south
    have n := nonneg .north
    cases a <;> simp only [total68] <;> omega
  have timely := eligible.2
  have travel := r.cut.travel s
  have base := depth a
  have time := r.cut.time
  have payment := r.funded
  omega

/-- Exact shape of the pure-King high-route equality case.
There is one actual funded continuation with a nonempty eligible set,
and all eligible faces of that continuation satisfy the same clock. -/
theorem highEquality84 {l j k : ℕ} {w b : P45} (big : 9≤l)
    (cap : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ)) (sum : 2*(l:ℤ)≤w.1+w.2)
    (tight : 2*((j+k:ℕ):ℤ)≤5*(l:ℤ)-6)
    (hold : Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-3))) (1,0) k w b)
    (st : Start (2*l+1) w (1,0) b) (win : Win (2*l+1) k w (1,0) b) :
    ∃ r : FundedCut82 (2*l+1) k w (1,0) b (uf71 ((l:ℤ)-4)),
      (∃ s, Eligible42 (2*l+1) r.cut.k r.cut.w r.cut.b s) ∧
      ∀ s, Eligible42 (2*l+1) r.cut.k r.cut.w r.cut.b s →
        sideDist42 (2*l+1) s w=2*(l:ℤ)-(j:ℤ) ∧
        (match s with
          | .west => w.2=j ∧ w.1+w.2=2*(l:ℤ)
          | .east => w.1=j
          | .south => w.1=j ∧ w.1+w.2=2*(l:ℤ)
          | .north => w.2=j) := by
  let G := uf71 ((l:ℤ)-4)
  have eq : uf71 ((l:ℤ)-3)=(fun a => G a+1) := by
    funext a
    simp [G,uf71] <;> omega
  rw [eq] at hold
  obtain ⟨r⟩ := fundOne82 (M:=G) (by intro a; simp [G,uf71]; omega)
    (by simp [G,uf71,width45]; omega) hold st win
  have ex := hasEligible42 (by omega : 2≤2*l+1) r.cut.st r.cut.win
  refine ⟨r,ex,?_⟩
  intro s hs
  have x := fundedDirectional84 (m:=(l:ℤ)-4) (fun _ => le_rfl) r hs
  cases s <;> simp [sideDist42] at x ⊢ <;> omega

/-- In the first-King route through (0,1), the pre-crossing path
already has a real eastward tempo deficit. It is therefore impossible
for its high-route equality to charge the east or south face. -/
theorem highFromKa284 {l J k : ℕ} {f w b : P45} (big : 9≤l)
    (path : RootLine38 (2*l+1) (0,1) (1,0) f J 0 w (1,0) b)
    (sum : 2*(l:ℤ)≤w.1+w.2)
    (tight : 2*((1+J+k:ℕ):ℤ)≤5*(l:ℤ)-6)
    (hold : Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-3))) (1,0) k w b)
    (st : Start (2*l+1) w (1,0) b) (win : Win (2*l+1) k w (1,0) b) :
    ∃ r : FundedCut82 (2*l+1) k w (1,0) b (uf71 ((l:ℤ)-4)),
      (∃ s, Eligible42 (2*l+1) r.cut.k r.cut.w r.cut.b s) ∧
      ∀ s, Eligible42 (2*l+1) r.cut.k r.cut.w r.cut.b s →
        s=.north ∨ (s=.west ∧ w.1+w.2=2*(l:ℤ)) := by
  have cap := rootLineCaps38 path
  have x : w.1≤(J:ℤ) := by simpa using cap.1
  have pair : w.1≤((1+J:ℕ):ℤ) ∧ w.2≤((1+J:ℕ):ℤ) := by
    have y := cap.2.1
    simp only [Prod.snd] at y
    omega
  obtain ⟨r,ex,all⟩ := highEquality84 big pair sum tight hold st win
  refine ⟨r,ex,?_⟩
  intro s can
  have a := (all s can).2
  cases s <;> simp at a ⊢ <;> omega

#print axioms fundedDirectional84
#print axioms highEquality84
#print axioms highFromKa284
end OMA.S_oeis_a225551.SolLower84
