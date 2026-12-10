import L68Moves

namespace OMA.S_oeis_a225551.SolLower68
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower45
open private apart41 changed41 from L41Rebate
set_option linter.unnecessarySeqFocus false

def total68 (R : R45) : ℤ := R .west+R .east+R .south+R .north

def bump68 (R : R45) (a : Side42) : R45 :=
  fun s => R s + (if a=s then 1 else 0)

def Bill68 (M F R : R45) (z c : ℕ) : Prop :=
  c≤z ∧ (∀ s, 0≤R s ∧ 2*R s≤(z:ℤ)-(c:ℤ)+1) ∧ total68 R≤(z:ℤ)-(c:ℤ) ∧
    (∀ s, F s=M s-(z:ℤ)-(c:ℤ)-R s)

private theorem twoBill68 {R : R45} {a b : Side42} (diff : a≠b)
    (nn : ∀ s, 0≤R s) : R a+R b≤total68 R := by
  have w := nn .west
  have e := nn .east
  have s := nn .south
  have n := nn .north
  cases a <;> cases b <;> simp only [total68] <;> (first | contradiction | omega)

private theorem totalBump68 (R : R45) (a : Side42) :
    total68 (bump68 R a)=total68 R+1 := by
  cases a <;> simp [total68,bump68] <;> omega

theorem billFree68 {M F R : R45} {z c : ℕ} (h : Bill68 M F R z c) :
    Bill68 M (dec68 F none) R (z+1) c := by
  obtain ⟨cz,rr,tot,book⟩ := h
  refine ⟨by omega,fun s => ⟨(rr s).1,?_⟩,by omega,?_⟩
  · have old := (rr s).2
    omega
  · intro s
    have old := book s
    simp [dec68]
    omega

theorem billClose68 {M F R : R45} {z c : ℕ} (h : Bill68 M F R z c) :
    Bill68 M (fun s => F s-2) R (z+1) (c+1) := by
  obtain ⟨cz,rr,tot,book⟩ := h
  refine ⟨by omega,fun s => ⟨(rr s).1,?_⟩,by omega,?_⟩
  · have old := (rr s).2
    omega
  · intro s
    have old := book s
    dsimp only
    omega

theorem billBump68 {M F R : R45} {z c : ℕ} {a b : Side42} (h : Bill68 M F R z c)
    (diff : a≠b) (cheap : R a≤R b) :
    Bill68 M (dec68 F (some a)) (bump68 R a) (z+1) c := by
  obtain ⟨cz,rr,tot,book⟩ := h
  have two := twoBill68 diff (fun s => (rr s).1)
  refine ⟨by omega,?_,by rw [totalBump68]; omega,?_⟩
  · intro s
    have old := rr s
    by_cases e : a=s
    · subst s
      simp [bump68]
      omega
    · simp [bump68,e]
      omega
  · intro s
    have old := book s
    by_cases e : a=s <;> simp [bump68,dec68,e] <;> omega

def nearFee68 (w b : P45) : ℕ := if farK68 w b then 0 else 1

/-- Near Queen placements are counted at the original two kings' squares.
The prefix records the actual white moves and the very same black replies
used to keep each of the four floors. -/
inductive Plays68 (n : ℕ) (A P C : P45) :
    ℕ → ℕ → ℕ → P45 → P45 → P45 → Prop
  | nil : Plays68 n A P C 0 0 0 A P C
  | king {j z p w q b U f} : Plays68 n A P C j z p w q b →
      WMove n w q b U q → BMove n U q b f → f≠q →
      Plays68 n A P C (j+1) z p U q f
  | queen {j z p w q b Q f} : Plays68 n A P C j z p w q b →
      WMove n w q b w Q → Q≠q → BMove n w Q b f → f≠Q →
      Plays68 n A P C j (z+1) (p+nearFee68 w b) w Q f

structure Cut68 (n T : ℕ) (A P C : P45) (M : R45) where
  j : ℕ
  z : ℕ
  p : ℕ
  k : ℕ
  w : P45
  q : P45
  b : P45
  F : R45
  R : R45
  trace : Plays68 n A P C j z p w q b
  time : j+z+k=T
  budget : Bill68 M F R z p
  travel : ∀ s, sideDist42 n s A-(j:ℤ)≤sideDist42 n s w
  cell : floors45 n F b
  thin : ∃ s, F s≤1
  st : Start n w q b
  win : Win n k w q b

private theorem follow68 {n j z p k : ℕ} {A P C w q b : P45} {M F R : R45}
    (path : Plays68 n A P C j z p w q b) (bill : Bill68 M F R z p)
    (travel : ∀ s, sideDist42 n s A-(j:ℤ)≤sideDist42 n s w)
    (room : width45 n F) (hold : Keep45 n (floors45 n F) q k w b)
    (st : Start n w q b) (win : Win n k w q b) :
    Nonempty (Cut68 n (j+z+k) A P C M) := by
  induction k generalizing j z p w q b F R with
  | zero => exact win.elim
  | succ k ih =>
    by_cases thin : ∃ s, F s≤1
    · exact ⟨⟨j,z,p,k+1,w,q,b,F,R,path,rfl,bill,travel,keepAt45 hold,thin,st,win⟩⟩
    have deep (s : Side42) : 2≤F s := by by_contra! h; exact thin ⟨s,by omega⟩
    obtain ⟨U,Q,m,_,all⟩ := win
    rcases m with km|qm
    · have e := km.1; subst Q
      have mv : WMove n w q b U q := Or.inl km
      obtain ⟨f,r,h⟩ := keepKing45 hold km.2.2.1 km.2.2.2.1
        (apart41 km.2.2.2.2.1 km.2.2.2.2.2)
      obtain ⟨noc,tail⟩ := all f r
      have subtravel (s : Side42) : sideDist42 n s A-((j+1:ℕ):ℤ)≤sideDist42 n s U := by
        have g := travel s
        have v := whiteSide42 s mv
        omega
      have run := ih (path.king mv r noc) bill subtravel room
        (h.resolve_left noc) (stepStart st mv r noc) tail
      have time : (j+1)+z+k=j+z+(k+1) := by omega
      exact time ▸ run
    · have e := qm.1; subst U
      have mv : WMove n w q b w Q := Or.inr qm
      have next (G S : R45)
          (books : Bill68 M G S (z+1) (p+nearFee68 w b))
          (less : ∀ s, G s≤F s) (entry : Mount68 n k G w Q b) :
          Nonempty (Cut68 n (j+z+(k+1)) A P C M) := by
        obtain ⟨f,rep,keep⟩ := entry
        obtain ⟨noc,tail⟩ := all f rep
        have run := ih (path.queen mv (changed41 qm.2.2.2.2) rep noc) books
          travel (widthDown68 room less) (keep.resolve_left noc) (stepStart st mv rep noc) tail
        have time : j+(z+1)+k=j+z+(k+1) := by omega
        exact time ▸ run
      have one (s : Option Side42) (a : Side42) : dec68 F s a≤F a := by
        unfold dec68
        split <;> omega
      have front : floors45 n F b := keepAt45 hold
      by_cases far : farK68 w b
      · have fee : nearFee68 w b=0 := by simp [nearFee68,far]
        rcases farMount68 (k:=k) far deep room front qm.2.2.2.1 with none|⟨a,c,ne,ar,cr⟩
        · exact next _ _ (by simpa [fee] using billFree68 bill) (one Option.none) none
        · by_cases choose : R a≤R c
          · exact next _ _ (by simpa [fee] using billBump68 bill ne choose) (one (some a)) ar
          · exact next _ _ (by simpa [fee] using billBump68 bill (Ne.symm ne) (by omega : R c≤R a))
              (one (some c)) cr
      · have fee : nearFee68 w b=1 := by simp [nearFee68,far]
        have move := closeMount68 (k:=k) deep room front qm.2.2.2.1
          (apart41 st.2.2.2.2.2.1 st.2.2.2.2.2.2.1)
        exact next _ _ (by simpa [fee] using billClose68 bill) (fun _ => by simp) move

theorem trace68 {n k : ℕ} {w q b : P45} {M : R45}
    (room : width45 n M) (keep : Keep45 n (floors45 n M) q k w b)
    (st : Start n w q b) (win : Win n k w q b) :
    Nonempty (Cut68 n k w q b M) := by
  have zero : Bill68 M M (fun _ => 0) 0 0 := by simp [Bill68,total68]
  simpa only [Nat.zero_add] using follow68 (Plays68.nil : Plays68 n w q b 0 0 0 w q b)
    zero (by simp) room keep st win

/-- No choice of a target edge is fixed at the start. M pays the
actually thinned face; e pays the actually eligible mate face.
Both facts are on the same cutoff of the same trace. -/
theorem cutClock68 {n T : ℕ} {A P C : P45} {M : R45} {e m : ℤ}
    (nn : 2≤n) (W : ∀ s, e≤sideDist42 n s A) (depth : ∀ s, m≤M s)
    (c : Cut68 n T A P C M) :
    3*e+2*m-6≤3*(T:ℤ)+(c.p:ℤ) := by
  obtain ⟨a,thin⟩ := c.thin
  obtain ⟨s,eligible⟩ := hasEligible42 nn c.st c.win
  have w := W s
  have travel := c.travel s
  have arrive := eligible.2
  have base := depth a
  have pay := c.budget.2.2.2 a
  have fair := (c.budget.2.1 a).2
  have clock := c.time
  omega

#print axioms billBump68
#print axioms trace68
#print axioms cutClock68
end OMA.S_oeis_a225551.SolLower68