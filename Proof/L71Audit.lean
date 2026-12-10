import L71Geo

namespace OMA.S_oeis_a225551.SolLower71
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70
set_option linter.unnecessarySeqFocus false

def floor71 (m : ℤ) (z p : ℕ) : R45 := uf71 (m-(z:ℤ)-(p:ℤ))

def Fee71 (n : ℕ) (F : R45) (w q b : P45) : Prop :=
  ¬farK68 w b ∧ ¬Across68 w q b ∧ ¬ProtectedFree68 n F w q b ∧ ¬EastStock68 n F w q b

/-- An audited subset of lower68 play. Every explicitly selected
reply has its own Keep certificate. Each label matches the old fee
guard and the physical stock, and no move starts after thinning. -/
inductive Audit71 (n : ℕ) (m : ℤ) (A Q0 B0 : P45) :
    ℕ → ℕ → ℕ → Bool → P45 → P45 → P45 → Prop
  | nil : Stock68 n (floor71 m 0 0) B0 →
      (∀ k, Keep45 n (floors45 n (floor71 m 0 0)) Q0 k A B0) →
      Audit71 n m A Q0 B0 0 0 0 true A Q0 B0
  | king {j z p hot next w q b U f} : Audit71 n m A Q0 B0 j z p hot w q b →
      2≤m-(z:ℤ)-(p:ℤ) → WMove n w q b U q → BMove n U q b f → f≠q →
      (Stock68 n (floor71 m z p) f ↔ next=true) →
      (∀ k, Keep45 n (floors45 n (floor71 m z p)) q k U f) →
      Audit71 n m A Q0 B0 (j+1) z p next U q f
  | normal {j z p w q b Q f} : Audit71 n m A Q0 B0 j z p true w q b →
      2≤m-(z:ℤ)-(p:ℤ) → WMove n w q b w Q → Q≠q →
      BMove n w Q b f → f≠Q →
      Stock68 n (floor71 m (z+1) p) f →
      (∀ k, Keep45 n (floors45 n (floor71 m (z+1) p)) Q k w f) →
      Audit71 n m A Q0 B0 j (z+1) p true w Q f
  | paid {j z p w q b Q f} : Audit71 n m A Q0 B0 j z p false w q b →
      2≤m-(z:ℤ)-(p:ℤ) → Fee71 n (floor71 m z p) w Q b → WMove n w q b w Q → Q≠q →
      BMove n w Q b f → f≠Q →
      Stock68 n (floor71 m (z+1) (p+1)) f →
      (∀ k, Keep45 n (floors45 n (floor71 m (z+1) (p+1))) Q k w f) →
      Audit71 n m A Q0 B0 j (z+1) (p+1) true w Q f

theorem auditedBank71 {n j z p : ℕ} {m : ℤ} {h : Bool} {A Q0 B0 w q b : P45}
    (line : Audit71 n m A Q0 B0 j z p h w q b) :
    BankLine68 n A Q0 B0 j z p h w q b ∧ RootLine38 n A Q0 B0 j z w q b ∧ p≤z := by
  induction line with
  | nil _ _ => exact ⟨.nil,.nil,by omega⟩
  | king _ _ mv rep ne _ _ ih => exact ⟨ih.1.king mv rep ne,ih.2.1.king mv rep ne,ih.2.2⟩
  | normal _ _ mv ch rep ne _ _ ih => exact ⟨ih.1.armed mv ch rep ne,ih.2.1.queen mv ch rep ne,by omega⟩
  | paid _ _ fee mv ch rep ne _ _ ih => exact ⟨ih.1.paid fee.1 fee.2.1 mv ch rep ne,ih.2.1.queen mv ch rep ne,by omega⟩

theorem billAudit71 {n j z p : ℕ} {m : ℤ} {h : Bool} {A Q0 B0 w q b : P45}
    (line : Audit71 n m A Q0 B0 j z p h w q b) :
    Bill68 (uf71 m) (floor71 m z p) (fun _ => 0) z p := by
  have lo := (auditedBank71 line).2.2
  refine ⟨lo,fun _ => ⟨le_rfl,by change (0:ℤ)≤(z:ℤ)-(p:ℤ)+1; omega⟩,?_,?_⟩
  · simp [total68]
    omega
  · intro s
    simp [floor71,uf71]

theorem stockIff71 {l : ℕ} {m x y : ℤ} :
    Stock68 (2*l+1) (uf71 m) (pt71 l x y) ↔
      m+1≤(l:ℤ)+x ∧ m+1≤(l:ℤ)-x ∧ m+1≤(l:ℤ)+y ∧ m+1≤(l:ℤ)-y := by
  constructor
  · intro a
    have w := a .west
    have e := a .east
    have s := a .south
    have n := a .north
    simp [uf71,pt71,sideDist42] at *
    omega
  · intro H s
    cases s <;> simp [uf71,pt71,sideDist42] <;> omega

theorem noShield71 {l : ℕ} {F : R45} {w b : P45} {x y : ℤ} (hy : y≠-2) :
    ¬ProtectedFree68 (2*l+1) F w (pt71 l x y) b := by
  rintro ⟨L,board,_,_,_,_,q,_⟩
  have eq : L=(l:ℤ) := by omega
  simp [pt71,Prod.ext_iff] at q
  omega

#print axioms auditedBank71
#print axioms billAudit71
#print axioms stockIff71
end OMA.S_oeis_a225551.SolLower71