import L87Connect

namespace OMA.S_oeis_a225551.SolLower87
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower68 SolLower70 SolLower84
open private totalBump68 from L68Ledger
open private changed41 from L41Rebate

set_option linter.unusedSimpArgs false

/-- The previous ordinary turn unsaturates each individual face,
not only one selected in anticipation. Any intervening King turns
leave this ledger exactly unchanged. -/
theorem singleAfterOrdinary87 {M F R : R45} {z p : ℕ} (bill : Bill68 M F R z p) (a : Side42) :
    Bill68 M (dec68 (dec68 F none) (some a)) (bump68 R a) ((z+1)+1) p := by
  obtain ⟨pz,faces,total,eq⟩ := bill
  refine ⟨by omega,?_,by rw [totalBump68];omega,?_⟩
  · intro s
    obtain ⟨nn,cap⟩ := faces s
    by_cases same : a=s <;> simp [bump68,same] <;> omega
  · intro s
    have before := eq s
    by_cases same : a=s <;> simp [dec68,bump68,same] <;> omega

/-- Rebuild full stock with one non-four-face debit. This covers
ALL legal Queen destinations with the SAME single face, even
at King distance two, on the actual inherited clock. -/
theorem reopenOneDebt87 {n k z p : ℕ} {M F R : R45} {x : Seat87} {a : Side42} {Q : P45}
    (old : Bill68 M F R z p)
    (keys : x.F=dec68 F none ∧ x.R=R ∧ x.z=z+1 ∧ x.p=p)
    (st : Start n x.w x.q x.b) (deep : ∀ s, 2≤x.F s) (room : width45 n x.F)
    (debt : OneDebt70 n x.F a x.b) (m : WMove n x.w x.q x.b x.w Q) :
    BMove n x.w Q x.b Q ∨
    ∃ f, Turn87 n M x x.w Q f (.face a) ∧
      Keep45 n (floors45 n (after87 x x.w Q f (.face a)).F) Q k x.w f ∧
      RunStock87 n (after87 x x.w Q f (.face a)).F x.w f := by
  obtain ⟨f,r,out⟩ := payChosen70 (k:=k) deep room debt (noBQueen84 m) (apartStart84 st)
  rcases out with rfl|⟨stock,keep⟩
  · exact Or.inl r
  · by_cases no : f≠Q
    · have diff : Q≠x.q := by
        intro eq
        subst Q
        rcases m with km|qm
        · exact km.2.2.1.1 rfl
        · exact changed41 qm.2.2.2.2 rfl
      refine Or.inr ⟨f,⟨m,r,no,⟨rfl,diff⟩,?_⟩,keep,Or.inl stock⟩
      simpa [after87,keys.1,keys.2.1,keys.2.2.1,keys.2.2.2] using singleAfterOrdinary87 old a
    · have eq : f=Q := by simpa using no
      exact Or.inl (eq ▸ r)

/-- All non-cold faces have t layers beyond the stock
requirement. On the actual Keep line this reserves t additional
King turns; no separate choice for the other faces is needed. -/
def DebtHalo87 (n : ℕ) (F : R45) (a : Side42) (t : ℕ) (b : P45) : Prop :=
  floors45 n F b ∧ ∀ s, s≠a → F s+(t:ℤ)+1≤sideDist42 n s b

theorem haloDebt87 {n t : ℕ} {F : R45} {a : Side42} {b : P45} (h : DebtHalo87 n F a t b) :
    OneDebt70 n F a b := by
  refine ⟨h.1,?_⟩
  intro s ne
  have k := h.2 s ne
  omega

theorem stepHalo87 {n t : ℕ} {F : R45} {a : Side42} {b f : P45}
    (h : DebtHalo87 n F a (t+1) b) (hop : KAdj b f) (inBox : floors45 n F f) :
    DebtHalo87 n F a t f := by
  refine ⟨inBox,?_⟩
  intro s ne
  have v := h.2 s ne
  have k := abs_le.mp (kingSide42 (n:=n) s hop)
  omega

#print axioms stepHalo87
#print axioms singleAfterOrdinary87
#print axioms reopenOneDebt87
end OMA.S_oeis_a225551.SolLower87
