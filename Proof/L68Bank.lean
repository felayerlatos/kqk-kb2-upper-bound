import L68Rescue

namespace OMA.S_oeis_a225551.SolLower68
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower45
open private apart41 changed41 from L41Rebate
set_option linter.unnecessarySeqFocus false

/-- The Boolean records whether a Queen run is already backed by
physical one-layer stock. A King move can reset it, or preserve it if the actual reply has the stock.
A paid constructor records a near Queen move, and cannot be used again
in that run. East escape is a legal untaxed near alternative. -/
inductive BankLine68 (n : ℕ) (A P C : P45) :
    ℕ → ℕ → ℕ → Bool → P45 → P45 → P45 → Prop
  | nil : BankLine68 n A P C 0 0 0 true A P C
  | king {j z p hot next w q b U f} : BankLine68 n A P C j z p hot w q b →
      WMove n w q b U q → BMove n U q b f → f≠q →
      BankLine68 n A P C (j+1) z p next U q f
  | unarmed {j z p w q b Q f} : BankLine68 n A P C j z p false w q b →
      (farK68 w b ∨ farK68 w f ∨ Across68 w Q b) → WMove n w q b w Q → Q≠q →
      BMove n w Q b f → f≠Q → BankLine68 n A P C j (z+1) p false w Q f
  | armed {j z p w q b Q f} : BankLine68 n A P C j z p true w q b →
      WMove n w q b w Q → Q≠q → BMove n w Q b f → f≠Q →
      BankLine68 n A P C j (z+1) p true w Q f
  | earned {j z p w q b Q f} : BankLine68 n A P C j z p false w q b →
      farK68 w f → WMove n w q b w Q → Q≠q → BMove n w Q b f → f≠Q →
      BankLine68 n A P C j (z+1) p true w Q f
  | paid {j z p w q b Q f} : BankLine68 n A P C j z p false w q b →
      ¬farK68 w b → ¬Across68 w Q b → WMove n w q b w Q → Q≠q → BMove n w Q b f → f≠Q →
      BankLine68 n A P C j (z+1) (p+1) true w Q f

theorem countBank68 {n j z p : ℕ} {A P C w q b : P45} {hot : Bool}
    (h : BankLine68 n A P C j z p hot w q b) : p≤j ∧ (hot=false → p<j) := by
  induction h with
  | nil => simp
  | king _ _ _ _ ih => exact ⟨by omega,fun _ => by omega⟩
  | unarmed _ _ _ _ _ _ ih => exact ih
  | armed _ _ _ _ _ ih => exact ih
  | earned _ _ _ _ _ _ ih => exact ⟨ih.1,by simp⟩
  | paid _ _ _ _ _ _ _ ih => have h := ih.2 rfl; exact ⟨by omega,by simp⟩

structure BankCut68 (n T : ℕ) (A P C : P45) (M : R45) where
  j : ℕ
  z : ℕ
  p : ℕ
  k : ℕ
  hot : Bool
  w : P45
  q : P45
  b : P45
  F : R45
  R : R45
  line : BankLine68 n A P C j z p hot w q b
  time : j+z+k=T
  budget : Bill68 M F R z p
  travel : ∀ s, sideDist42 n s A-(j:ℤ)≤sideDist42 n s w
  cell : floors45 n F b
  thin : ∃ s, F s≤1
  st : Start n w q b
  win : Win n k w q b

private theorem followBank68 {n j z p k : ℕ} {A P C w q b : P45} {M F R : R45} {hot : Bool}
    (path : BankLine68 n A P C j z p hot w q b) (bill : Bill68 M F R z p)
    (travel : ∀ s, sideDist42 n s A-(j:ℤ)≤sideDist42 n s w)
    (room : width45 n F) (hold : Keep45 n (floors45 n F) q k w b)
    (stock : hot=true → Stock68 n F b) (st : Start n w q b) (win : Win n k w q b) :
    Nonempty (BankCut68 n (j+z+k) A P C M) := by
  induction k generalizing j z p w q b F R hot with
  | zero => exact win.elim
  | succ k ih =>
    by_cases thin : ∃ s, F s≤1
    · exact ⟨⟨j,z,p,k+1,hot,w,q,b,F,R,path,rfl,bill,travel,keepAt45 hold,thin,st,win⟩⟩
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
      have time : (j+1)+z+k=j+z+(k+1) := by omega
      classical
      by_cases full : Stock68 n F f
      · have run := ih (path.king (next:=true) mv r noc) bill subtravel room
          (h.resolve_left noc) (fun _ => full) (stepStart st mv r noc) tail
        exact time ▸ run
      · have run := ih (path.king (next:=false) mv r noc) bill subtravel room
          (h.resolve_left noc) (by simp) (stepStart st mv r noc) tail
        exact time ▸ run
    · have e := qm.1; subst U
      have mv : WMove n w q b w Q := Or.inr qm
      have unQ := changed41 qm.2.2.2.2
      have prior : Apart w b := apart41 st.2.2.2.2.2.1 st.2.2.2.2.2.2.1
      have front : floors45 n F b := keepAt45 hold
      have resume {G S : R45} {hot' : Bool} {p' : ℕ} {f : P45} (rep : BMove n w Q b f)
          (books : Bill68 M G S (z+1) p') (less : ∀ s, G s≤F s)
          (hs : Q≠f → Keep45 n (floors45 n G) Q k w f)
          (lots : f≠Q → hot'=true → Stock68 n G f)
          (record : f≠Q → BankLine68 n A P C j (z+1) p' hot' w Q f) :
          Nonempty (BankCut68 n (j+z+(k+1)) A P C M) := by
        obtain ⟨noc,tail⟩ := all f rep
        have run := ih (record noc) books travel (widthDown68 room less)
          (hs (Ne.symm noc)) (lots noc) (stepStart st mv rep noc) tail
        have time : j+(z+1)+k=j+z+(k+1) := by omega
        exact time ▸ run
      have one (s : Option Side42) (a : Side42) : dec68 F s a≤F a := by
        unfold dec68
        split <;> omega
      cases hot with
      | true =>
        obtain ⟨f,r,h⟩ := reuseStock68 (k:=k) deep room front qm.2.2.2.1 prior (stock rfl)
        exact resume r (billFree68 bill) (one none) (fun noc => (h.resolve_left (Ne.symm noc)).1)
          (fun noc _ => (h.resolve_left noc).2) (fun noc => path.armed mv unQ r noc)
      | false =>
        have farTurn (far : farK68 w b) (G S : R45) (books : Bill68 M G S (z+1) p)
            (less : ∀ s, G s≤F s) (entry : Mount68 n k G w Q b) :
            Nonempty (BankCut68 n (j+z+(k+1)) A P C M) := by
          obtain ⟨f,r,h⟩ := entry
          exact resume r books less (fun noc => h.resolve_left (Ne.symm noc)) (by simp)
            (fun noc => path.unarmed (Or.inl far) mv unQ r noc)
        by_cases far : farK68 w b
        · rcases farMount68 (k:=k) far deep room front qm.2.2.2.1 with free|⟨a,c,ne,ar,cr⟩
          · exact farTurn far _ _ (billFree68 bill) (one none) free
          · by_cases cheap : R a≤R c
            · exact farTurn far _ _ (billBump68 bill ne cheap) (one (some a)) ar
            · exact farTurn far _ _ (billBump68 bill (Ne.symm ne) (by omega : R c≤R a)) (one (some c)) cr
        · classical
          by_cases across : Across68 w Q b
          · obtain ⟨f,r,h⟩ := acrossMount68 (k:=k) deep room front across
            exact resume r (billFree68 bill) (one none) (fun noc => h.resolve_left (Ne.symm noc)) (by simp)
              (fun noc => path.unarmed (Or.inr (Or.inr across)) mv unQ r noc)
          · by_cases shield : ProtectedFree68 n F w Q b
            · obtain ⟨f,r,_,wide,keep,stock2⟩ := protectedFree68 (k:=k) deep shield
              have rearm (s : Side42) : dec68 F none s+1≤sideDist42 n s f := by
                have v := stock2 s
                omega
              exact resume r (billFree68 bill) (one none) (fun _ => keep) (fun _ _ => rearm)
                (fun noc => path.earned wide mv unQ r noc)
            · by_cases east : EastStock68 n F w Q b
              · obtain ⟨f,r,_,wide,keep⟩ := eastStock68 (k:=k) deep front east
                exact resume r (billFree68 bill) (one none) (fun _ => keep) (by simp)
                  (fun noc => path.unarmed (Or.inr (Or.inl wide)) mv unQ r noc)
              · obtain ⟨f,r,h⟩ := payStock68 (k:=k) deep room front qm.2.2.2.1 prior
                exact resume r (billClose68 bill) (fun _ => by simp) (fun noc => (h.resolve_left (Ne.symm noc)).1)
                  (fun noc _ => (h.resolve_left noc).2) (fun noc => path.paid far across mv unQ r noc)

theorem traceBank68 {n k : ℕ} {w q b : P45} {M : R45}
    (room : width45 n M) (keep : Keep45 n (floors45 n M) q k w b)
    (stock : Stock68 n M b) (st : Start n w q b) (win : Win n k w q b) :
    Nonempty (BankCut68 n k w q b M) := by
  have zero : Bill68 M M (fun _ => 0) 0 0 := by simp [Bill68,total68]
  simpa only [Nat.zero_add] using followBank68
    (BankLine68.nil : BankLine68 n w q b 0 0 0 true w q b)
    zero (by simp) room keep (fun _ => stock) st win

theorem bankClock68 {n T : ℕ} {A P C : P45} {M : R45} {e m : ℤ}
    (nn : 2≤n) (W : ∀ s, e≤sideDist42 n s A) (depth : ∀ s, m≤M s)
    (c : BankCut68 n T A P C M) :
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

/-- Free remounts on at least a quarter of the actual Queen steps
suffice for a strict slope gain. The constant offset C is explicit. -/
theorem bankQuarter68 {n T : ℕ} {A P C0 : P45} {M : R45} {e m C : ℤ}
    (nn : 2≤n) (W : ∀ s, e≤sideDist42 n s A) (depth : ∀ s, m≤M s)
    (c : BankCut68 n T A P C0 M) (independent : 4*(c.p:ℤ)≤3*(c.z:ℤ)+C) :
    15*e+8*m-27≤15*(T:ℤ)+C := by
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

#print axioms bankQuarter68

#print axioms countBank68
#print axioms traceBank68
#print axioms bankClock68
end OMA.S_oeis_a225551.SolLower68