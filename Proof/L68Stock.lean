import L68Root

namespace OMA.S_oeis_a225551.SolLower68
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61
open private fitLarge68 from L68Moves
set_option linter.unnecessarySeqFocus false

def Stock68 (n : ℕ) (F : R45) (b : P45) : Prop :=
  ∀ s, F s+1≤sideDist42 n s b

def StockMount68 (n k : ℕ) (G : R45) (w q b : P45) : Prop :=
  ∃ f, BMove n w q b f ∧ (f=q ∨ Keep45 n (floors45 n G) q k w f ∧ Stock68 n G f)

theorem reuseStock68 {n k : ℕ} {F : R45} {w q b : P45}
    (deep : ∀ s, 2≤F s) (room : width45 n F) (front : floors45 n F b)
    (nq : q≠b) (apart : Apart w b) (stock : Stock68 n F b) :
    StockMount68 n k (dec68 F none) w q b := by
  have eq : afterQueen45 n F b=dec68 F none := by
    funext s
    simp [afterQueen45,dec68,noRepair45 (stock s)]
  rw [←eq]
  exact queenFrame45 deep room front nq apart

theorem payStock68 {n k : ℕ} {F : R45} {w q b : P45}
    (deep : ∀ s, 2≤F s) (room : width45 n F) (front : floors45 n F b)
    (nq : q≠b) (apart : Apart w b) :
    StockMount68 n k (fun s => F s-2) w q b := by
  obtain ⟨f,r,h⟩ := closeMount68 (k:=k) deep room front nq apart
  refine ⟨f,r,h.imp id (fun keep => ⟨keep,?_⟩)⟩
  intro s
  have old := front s
  have step := (abs_le.mp (kingSide42 (n:=n) s r.2.1)).2
  dsimp only
  omega

/-- Safe eastern remount on the near counterexample's same geometry.
One actual reply both buys the radius-3 extension from its physical
edge buffer and makes the kings far for the next move. -/
def EastStock68 (n : ℕ) (F : R45) (w q b : P45) : Prop :=
  w.1+2≤b.1 ∧ sub45 b q=(0,2) ∧ F .east+2≤sideDist42 n .east b

theorem eastStock68 {n k : ℕ} {F : R45} {w q b : P45}
    (deep : ∀ s, 2≤F s) (front : floors45 n F b)
    (condition : EastStock68 n F w q b) :
    ∃ f, BMove n w q b f ∧ f≠q ∧ farK68 w f ∧
       Keep45 n (floors45 n (dec68 F none)) q k w f := by
  let a := axvu.b
  have lead : a.lead=(1,-1) := rfl
  have dir : a.dir=.east := rfl
  have good : SeatGood68 (sub45 b q) 3 a := by
    rw [condition.2.1]
    exact seatSound68 axOkvu.2.1
  have away : ¬close57 (add45 b a.lead) w := by
    have h := condition.1
    simp [lead,close57,add45,abs_le]
    omega
  have fit (z : P45) (h : box68 a.dir 3 z) : floors45 n (dec68 F none) (add45 b z) :=
    fitLarge68 front (by simpa only [dir] using condition.2.2) h
  obtain ⟨r,no,keep⟩ := playSeatAt68 (k:=k) away (by intro s; have h := deep s; simp [dec68]; omega) good fit
  refine ⟨_,r,no,Or.inl ?_,keep⟩
  have h := condition.1
  simp [lead,add45]
  omega

theorem eastReference68 {n k : ℕ} {L : ℤ} {w q b : P45}
    (board : (n:ℤ)=2*L+1) (size : 4≤L) (inner : b.1≤L)
    (W : w.1+2≤b.1) (Q : sub45 b q=(0,2))
    (start : floors45 n (fun _ => L-2) b) :
    ∃ f, BMove n w q b f ∧ f≠q ∧ farK68 w f ∧
      Keep45 n (floors45 n (fun _ => L-3)) q k w f := by
  have c : EastStock68 n (fun _ => L-2) w q b := by
    refine ⟨W,Q,?_⟩
    simp [sideDist42]
    omega
  obtain ⟨f,r,no,gap,hold⟩ := eastStock68 (k:=k) (fun _ => by omega) start c
  have id : dec68 (fun _ => L-2) none=(fun _ => L-3) := by
    funext s
    simp [dec68]
    omega
  exact ⟨f,r,no,gap,id ▸ hold⟩

/-- Only the new tile needs packing width. A physically stocked
old floor may be one layer wider than the generic width sufficient
condition used by the broader induction. -/
theorem reuseTightStock68 {n k : ℕ} {F : R45} {w q b : P45}
    (deep : ∀ s, 2≤F s) (post : width45 n (dec68 F none))
    (nq : q≠b) (apart : Apart w b) (stock : Stock68 n F b) :
    StockMount68 n k (dec68 F none) w q b := by
  have nn (s : Side42) : 0≤dec68 F none s := by
    have old := deep s
    simp [dec68]
    omega
  have front (s : Side42) : dec68 F none s+2≤sideDist42 n s b := by
    have old := stock s
    simp [dec68]
    omega
  obtain ⟨f,rep,reserve⟩ := remount45 (k:=k) nn post front nq apart
  refine ⟨f,rep,reserve.imp id (fun h => ⟨h,?_⟩)⟩
  intro s
  have old := stock s
  have step := (abs_le.mp (kingSide42 (n:=n) s rep.2.1)).2
  simp [dec68]
  omega

#print axioms reuseTightStock68

#print axioms reuseStock68
#print axioms payStock68
#print axioms eastReference68
end OMA.S_oeis_a225551.SolLower68