import L72Early

namespace OMA.S_oeis_a225551.SolLower72
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71
set_option linter.unnecessarySeqFocus false

/-- A wide King separation precludes an intrinsically unique
one-face fee (one real free mount or two distinct fee directions). -/
theorem farNoSolo72 {n k : ℕ} {F : R45} {w Q b : P45} {a : Side42}
    (far : farK68 w b) (deep : ∀ s, 2≤F s)
    (wide : width45 n F) (hold : floors45 n F b) (nq : Q≠b) :
    ¬Solo72 n k F w Q b a := by
  intro solo
  rcases farMount68 (k:=k) far deep wide hold nq with free|⟨u,v,ne,one,two⟩
  · exact solo.2.1 free
  · by_cases eq : u=a
    · subst u
      exact solo.2.2 v (Ne.symm ne) two
    · exact solo.2.2 u eq one

/-- One deficient face before a one-face remount cannot make the
newly billed face the only candidate for an IMMEDIATE next Queen
move. If the billed face was the old deficient face, the reply
has physical stock. If a different face was billed, the one
old deficient face still has a price available geometrically. -/
theorem noImmediateSolo72 {n k : ℕ} {F : R45} {w Q b f : P45} {cold fee : Side42}
    (deep : ∀ s, 2≤dec68 F (some fee) s)
    (wide : width45 n F) (old : OneDebt70 n F cold b) (hop : KAdj b f)
    (apart : Apart w f) (nq : Q≠f) :
    ¬Solo72 n k (dec68 F (some fee)) w Q f fee := by
  let G := dec68 F (some fee)
  have room : width45 n G := widthDown68 wide (fun s => by
    simp [G,dec68]
    split <;> omega)
  have new : OneDebt70 n G cold f := by
    constructor
    · intro s
      have margin := old.1 s
      have h := (abs_le.mp (kingSide42 (n:=n) s hop)).2
      simp [G,dec68]
      split <;> omega
    · intro s ne
      have margin := old.2 s ne
      have h := (abs_le.mp (kingSide42 (n:=n) s hop)).2
      simp [G,dec68]
      split <;> omega
  intro solo
  by_cases eq : fee=cold
  · have stock : Stock68 n G f := by
      intro s
      by_cases h : s=cold
      · subst s
        have margin := old.1 cold
        have bound := (abs_le.mp (kingSide42 (n:=n) cold hop)).2
        simp [G,dec68,eq]
        omega
      · exact new.2 s h
    obtain ⟨g,rep,res⟩ := reuseStock68 (k:=k) deep room new.1 nq apart stock
    exact solo.2.1 ⟨g,rep,res.imp id (fun h => h.1)⟩
  · obtain ⟨g,rep,res⟩ := payChosen70 (k:=k) deep room new nq apart
    exact solo.2.2 cold (Ne.symm eq) ⟨g,rep,res.imp id (fun h => h.2)⟩

/-- The warm six-seat shelf around the one-face sale, relative to
the relocated White queen. The sideways reflection is included;
the actual absolute margin test is outside the certificate. -/
def tiltSeats72 (right : Bool) : List P45 :=
  if right then [(3,-2),(3,-1),(2,-3),(2,-1),(1,-3),(1,-2)]
  else [(-3,-2),(-3,-1),(-2,-3),(-2,-1),(-1,-3),(-1,-2)]

theorem tiltSponsor72 {l k : ℕ} {w b : P45} {x : ℤ}
    (size : 9≤l) (right : Bool)
    (low : (if right then -5 else -1)≤x) (high : x≤(if right then 1 else 5))
    (hb : b∈tiltSeats72 right) :
    Keep45 (2*l+1) (floors45 (2*l+1) (fun s => frame172 l s+1))
      (loc72 l (x,-2)) k w (add45 (loc72 l (x,-2)) b) := by
  have pane : Static61 (0,0) (tiltSeats72 right) := by
    apply reserveCertified69
    cases right <;> decide
  have fit (p : P45) (hp : p∈tiltSeats72 right) :
      floors45 (2*l+1) (fun s => frame172 l s+1) (add45 (loc72 l (x,-2)) p) := by
    cases right <;> simp [tiltSeats72] at hp low high <;>
      (rcases hp with rfl|rfl|rfl|rfl|rfl|rfl) <;>
      intro s <;> cases s <;> simp [loc72,diagC69,add45,sideDist42,uf71,dec68] <;> omega
  have nz (s : Side42) : 0≤frame172 l s+1 := by
    cases s <;> simp [uf71,dec68] <;> omega
  exact (by simpa [add45] using
    keepTranslated71 (k:=k) (w:=w) (O:=loc72 l (x,-2)) nz pane fit hb)

theorem twoOtherShelves72 {l k : ℕ} {w : P45} (size : 9≤l) :
    Keep45 (2*l+1) (floors45 (2*l+1) (fun s => frame172 l s+1))
      (loc72 l (-1,-2)) k w (loc72 l (0,-5)) ∧
    Keep45 (2*l+1) (floors45 (2*l+1) (fun s => frame172 l s+1))
      (loc72 l (3,-2)) k w (loc72 l (1,-5)) := by
  have x := tiltSponsor72 (k:=k) (w:=w) (b:=(1,-3)) (x:=(-1)) size true (by decide) (by decide) (by decide)
  have y := tiltSponsor72 (k:=k) (w:=w) (b:=(-2,-3)) (x:=3) size false (by decide) (by decide) (by decide)
  exact ⟨by simpa [loc72,add45,add_assoc] using x,by simpa [loc72,add45,add_assoc] using y⟩

#print axioms tiltSponsor72
#print axioms twoOtherShelves72
#print axioms farNoSolo72
#print axioms noImmediateSolo72
end OMA.S_oeis_a225551.SolLower72