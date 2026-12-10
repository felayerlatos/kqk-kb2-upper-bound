import L69West

namespace OMA.S_oeis_a225551.SolLower70

open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower45 SolLower57 SolLower68 SolLower69

/-- No face is below the old floor. Only the face chosen in advance
may lack the extra physical layer. -/
def OneDebt70 (n : ℕ) (F : R45) (a : Side42) (b : P45) : Prop :=
  floors45 n F b ∧ ∀ s, s≠a → F s+1≤sideDist42 n s b

def Warm70 (n k : ℕ) (F : R45) (w q b : P45) : Prop :=
  Stock68 n F b ∧ Keep45 n (floors45 n F) q k w b

/-- Normal plus the preselected surcharge provides exactly the two
layers needed to remount. Thus this is a reply to EVERY legal queen
relocation, with no need to choose its price after seeing the ray. -/
theorem payChosen70 {n k : ℕ} {F : R45} {a : Side42} {w q b : P45}
    (deep : ∀ s, 2≤F s) (room : width45 n F)
    (debt : OneDebt70 n F a b) (nq : q≠b) (apart : Apart w b) :
    ∃ f, BMove n w q b f ∧
      (f=q ∨ Warm70 n k (dec68 F (some a)) w q f) := by
  let G := dec68 F (some a)
  have nn (s : Side42) : 0≤G s := by
    have v := deep s
    simp [G,dec68]
    split <;> omega
  have width : width45 n G := widthDown68 room (fun s => by
    simp [G,dec68]
    split <;> omega)
  have room2 : floors45 n (fun s => G s+2) b := by
    intro s
    by_cases e : a=s
    · subst s
      have h := debt.1 a
      simp [G,dec68]
      omega
    · have h := debt.2 s (Ne.symm e)
      simp [G,dec68,e]
      omega
  obtain ⟨f,rep,h⟩ := remount45 (k:=k) nn width room2 nq apart
  exact ⟨f,rep,h.imp id (fun hold => ⟨singleDebtRepayment69 rep.2.1 (debt.1 a) debt.2,hold⟩)⟩

#print axioms payChosen70

end OMA.S_oeis_a225551.SolLower70