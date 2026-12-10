import L46Join

namespace OMA.S_oeis_a225551.SolLower47
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower43 SolLower44 SolLower45 SolLower46
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def whiteCost47 (n : ℕ) (s : Side42) (w U : P45) : ℤ :=
  1+sideDist42 n s U-sideDist42 n s w

noncomputable def jointStep47 (n : ℕ) (s : Side42) (w U b B : P45) : ℤ :=
  if sideDist42 n s U+1=sideDist42 n s w ∧
     sideDist42 n s B+1=sideDist42 n s b then 1 else 0

theorem kingPays47 {n : ℕ} {s : Side42} {w q b U B : P45}
    (mv : WMove n w q b U q) (rep : BMove n U q b B) :
    0≤whiteCost47 n s w U ∧ 0≤jointStep47 n s w U b B ∧
      sideDist42 n s b-sideDist42 n s B≤whiteCost47 n s w U+jointStep47 n s w U b B := by
  have a := whiteSide42 s mv
  have z := (abs_le.mp (kingSide42 (n:=n) s rep.2.1)).2
  unfold whiteCost47 jointStep47
  split <;> omega

theorem tightIff47 {n : ℕ} {F : R45} {b : P45} {s : Side42} (front : F s≤sideDist42 n s b) :
    repair45 n F b s=1 ↔ sideDist42 n s b=F s := by
  unfold repair45
  split <;> omega

structure Node47 where
  w : P45
  q : P45
  b : P45
  f : ℤ

def stock47 (n : ℕ) (s : Side42) (X : Node47) : ℤ :=
  sideDist42 n s X.b-X.f

/-- The first charged Queen establishes one, two, or three true
layers of stock according to the very same Black response. -/
theorem firstStock47 {n : ℕ} {s : Side42} {F : R45} {w q b B : P45}
    (floor : F s≤sideDist42 n s b) (room : 2≤F s) (charged : repair45 n F b s=1)
    (rep : BMove n w q b B) :
    sideDist42 n s B-clipQueen45 n F b s=2+sideDist42 n s B-sideDist42 n s b ∧
    1≤sideDist42 n s B-clipQueen45 n F b s := by
  have tight := (tightIff47 floor).1 charged
  have step := (abs_le.mp (kingSide42 (n:=n) s rep.2.1)).2
  rw [(clipSide45 n F b s).2 room]
  unfold afterQueen45
  constructor <;> omega

/-- Neutralizing the first charged remount by one real sideways
or retreating answer rules out an immediate repeat separated
by one King round. No premise about the direction of that King. -/
theorem neutralGuardsNext47 {n : ℕ} {s : Side42} {F : R45} {w q b B U C : P45}
    (floor : F s≤sideDist42 n s b) (room : 2≤F s) (charged : repair45 n F b s=1)
    (rep : BMove n w q b B) (neutral : sideDist42 n s b≤sideDist42 n s B)
    (next : BMove n U q B C) : repair45 n (clipQueen45 n F b) C s=0 := by
  have a := (firstStock47 floor room charged rep).1
  have drop := (abs_le.mp (kingSide42 (n:=n) s next.2.1)).2
  exact noRepair45 (by omega)

/-- A gap contains no already-charged Queen round in this face.
k measures signed Black inward progress on King rounds only;
g measures the reserve gained on the ordinary Queen rounds. -/
inductive Gap47 (n : ℕ) (s : Side42) (S : Node47) :
    ℤ → ℤ → Node47 → Prop
  | nil : Gap47 n s S 0 0 S
  | king {k g : ℤ} {X : Node47} {U B : P45} :
      Gap47 n s S k g X → WMove n X.w X.q X.b U X.q → BMove n U X.q X.b B →
      Gap47 n s S (k+sideDist42 n s X.b-sideDist42 n s B) g ⟨U,X.q,B,X.f⟩
  | queen {k g : ℤ} {X : Node47} {Q B : P45} :
      Gap47 n s S k g X → WMove n X.w X.q X.b X.w Q → Q≠X.q → BMove n X.w Q X.b B →
      Gap47 n s S k (g+1+sideDist42 n s B-sideDist42 n s X.b) ⟨X.w,Q,B,X.f-1⟩

theorem gapBook47 {n : ℕ} {s : Side42} {S X : Node47} {k g : ℤ}
    (t : Gap47 n s S k g X) : stock47 n s X=stock47 n s S-k+g ∧ 0≤g := by
  induction t with
  | nil => simp
  | king _ _ _ ih =>
    rcases ih with ⟨eq,nonneg⟩
    refine ⟨?_,nonneg⟩
    simp [stock47] at eq ⊢
    omega
  | queen _ _ _ rep ih =>
    rcases ih with ⟨eq,nonneg⟩
    have z := (abs_le.mp (kingSide42 (n:=n) s rep.2.1)).2
    simp [stock47] at eq ⊢
    constructor <;> omega

theorem nextTight47 {n : ℕ} {s : Side42} {S X : Node47} {k g : ℤ}
    (t : Gap47 n s S k g X) (saved : 1≤stock47 n s S)
    (tight : stock47 n s X=0) : stock47 n s S+g=k ∧ 1≤k := by
  have h := gapBook47 t
  exact ⟨by omega,by omega⟩

/-- Account for a favorable initial reserve even if there is no
debit until the very end. The second clause is read just before the
last debit, not after forgetting its predecessor. -/
structure Book47 (initial F depth R D P : ℤ) : Prop where
  stock : R+initial≤depth-F+D+P
  last : R=0 ∨ R+initial≤1+D+P

theorem kingBook47 {n : ℕ} {s : Side42} {f R D P initial : ℤ} {w q b U B : P45}
    (mv : WMove n w q b U q) (rep : BMove n U q b B)
    (h : Book47 initial f (sideDist42 n s b) R D P) :
    Book47 initial f (sideDist42 n s B) R (D+whiteCost47 n s w U) (P+jointStep47 n s w U b B) := by
  obtain ⟨g,p,delta⟩ := kingPays47 (s:=s) mv rep
  refine ⟨?_,?_⟩
  · have z := h.stock
    omega
  · rcases h.last with z|z
    · exact Or.inl z
    · exact Or.inr (by omega)

theorem queenBook47 {n : ℕ} {s : Side42} {F : R45} {R D P initial : ℤ} {w q b B : P45}
    (front : F s≤sideDist42 n s b) (live : 2≤F s) (rep : BMove n w q b B)
    (h : Book47 initial (F s) (sideDist42 n s b) R D P) :
    Book47 initial (clipQueen45 n F b s) (sideDist42 n s B)
      (R+repair45 n F b s) D P := by
  have nstep := (abs_le.mp (kingSide42 (n:=n) s rep.2.1)).2
  have eq := (clipSide45 n F b s).2 live
  have a := h.stock
  have qRange := repairRange45 n F b s
  rw [eq]
  refine ⟨?_,?_⟩
  · unfold afterQueen45
    omega
  · by_cases zero : repair45 n F b s=0
    · simpa [zero] using h.last
    · have eps : repair45 n F b s=1 := by omega
      have isTight := (tightIff47 front).1 eps
      exact Or.inr (by omega)

abbrev Round47 := P45 × P45 × P45

/-- The joint counters carry the actual moves in reverse order.
The list, rather than an identity of proofs of Tape41, identifies
the history used by both books. -/
inductive Tags47 (n : ℕ) (A Q C : P45) :
    {j z d : ℕ} → {last : Bool} → {w q b : P45} →
    Tape41 n A Q C j z d last w q b → List Round47 → R45 → R45 → Prop
  | nil : Tags47 n A Q C (Tape41.nil : Tape41 n A Q C 0 0 0 false A Q C)
      [] (fun _=>0) (fun _=>0)
  | king {j z d : ℕ} {last : Bool} {w q b U B : P45} {D P : R45} {hist : List Round47}
      {t : Tape41 n A Q C j z d last w q b} {mv : WMove n w q b U q}
      {r : BMove n U q b B} {noc : B≠q} :
      Tags47 n A Q C t hist D P → Tags47 n A Q C (t.king mv r noc)
        ((U,q,B)::hist) (fun s=>D s+whiteCost47 n s w U) (fun s=>P s+jointStep47 n s w U b B)
  | queen {j z d : ℕ} {last : Bool} {w q b V B : P45} {D P : R45} {hist : List Round47}
      {t : Tape41 n A Q C j z d last w q b} {mv : WMove n w q b w V} {change : V≠q}
      {r : BMove n w V b B} {noc : B≠V} :
      Tags47 n A Q C t hist D P → Tags47 n A Q C (t.queen mv change r noc) ((w,V,B)::hist) D P

theorem taggedCost47 {n j z d : ℕ} {last : Bool} {A Q C w q b : P45}
    {t : Tape41 n A Q C j z d last w q b} {D P : R45} {hist : List Round47}
    (tag : Tags47 n A Q C t hist D P) (s : Side42) :
    D s=kingCredit45 n A w j s := by
  induction tag with
  | nil => simp [kingCredit45]
  | king _ ih => simp [kingCredit45,whiteCost47] at ih ⊢; omega
  | queen _ ih => exact ih

theorem taggedLength47 {n j z d : ℕ} {last : Bool} {A Q C w q b : P45}
    {t : Tape41 n A Q C j z d last w q b} {D P : R45} {hist : List Round47}
    (tag : Tags47 n A Q C t hist D P) : hist.length=j+z := by
  induction tag with
  | nil => simp
  | king _ ih => simp [ih]; omega
  | queen _ ih => simp [ih,Nat.add_assoc]

#print axioms taggedLength47
#print axioms kingPays47
#print axioms firstStock47
#print axioms neutralGuardsNext47
#print axioms gapBook47
#print axioms nextTight47
#print axioms queenBook47
#print axioms taggedCost47
end OMA.S_oeis_a225551.SolLower47
