import U105Edges
import U105Port000

namespace OMA.S_oeis_a225551.SolUpper105
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-- These are relative portals, all at the inherited 2s clock.
No height is fixed in the theorem. -/
def centreMenu105 (X Y d : ℤ) : Prop :=
  ((X,Y)=(1,-1) ∧ d=0) ∨
  ((X,Y)=(1,-1) ∧ d=-1) ∨
  ((X,Y)=(1,-1) ∧ d=1) ∨
  ((X,Y)=(0,-1) ∧ d=0) ∨
  ((X,Y)=(0,-1) ∧ d=-1) ∨
  ((X,Y)=(0,-2) ∧ d=0) ∨
  ((X,Y)=(0,-2) ∧ d=-1) ∨
  ((X,Y)=(0,-2) ∧ d=1) ∨
  ((X,Y)=(-1,-1) ∧ d=0) ∨
  ((X,Y)=(-1,-1) ∧ d=-1) ∨
  ((X,Y)=(-1,-1) ∧ d=1) ∨
  ((X,Y)=(-1,-2) ∧ d=0) ∨
  ((X,Y)=(-1,-2) ∧ d=-1) ∨
  ((X,Y)=(-1,-2) ∧ d=1) ∨
  ((X,Y)=(2,-2) ∧ d=0) ∨
  ((X,Y)=(2,-2) ∧ d=-1) ∨
  ((X,Y)=(2,-2) ∧ d=1)

theorem centreReceivers105 {n : ℕ} {s X Y d : ℤ} (size : 14≤s) (board : (n:ℤ)=2*s+3)
    (portal : centreMenu105 X Y d) :
    Win n (2*s).toNat (s+X+d,s+1) (s+3,s) (s+X,s+Y) := by
  unfold centreMenu105 at portal
  rcases portal with ⟨eq,rfl⟩|⟨eq,rfl⟩|⟨eq,rfl⟩|⟨eq,rfl⟩|⟨eq,rfl⟩|⟨eq,rfl⟩|⟨eq,rfl⟩|⟨eq,rfl⟩|⟨eq,rfl⟩|⟨eq,rfl⟩|⟨eq,rfl⟩|⟨eq,rfl⟩|⟨eq,rfl⟩|⟨eq,rfl⟩|⟨eq,rfl⟩|⟨eq,rfl⟩|⟨eq,rfl⟩
  · simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    convert port105_408 size board using 1 <;> simp [Prod.ext_iff] <;> omega
  · simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    convert port105_406 size board using 1 <;> simp [Prod.ext_iff] <;> omega
  · simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    convert port105_410 size board using 1 <;> simp [Prod.ext_iff] <;> omega
  · simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    convert port105_405 size board using 1 <;> simp [Prod.ext_iff] <;> omega
  · simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    convert port105_401 size board using 1 <;> simp [Prod.ext_iff] <;> omega
  · simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    convert port105_404 size board using 1 <;> simp [Prod.ext_iff] <;> omega
  · simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    convert port105_400 size board using 1 <;> simp [Prod.ext_iff] <;> omega
  · simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    convert port105_407 size board using 1 <;> simp [Prod.ext_iff] <;> omega
  · simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    convert port105_399 size board using 1 <;> simp [Prod.ext_iff] <;> omega
  · simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    convert port105_397 size board using 1 <;> simp [Prod.ext_iff] <;> omega
  · simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    convert port105_403 size board using 1 <;> simp [Prod.ext_iff] <;> omega
  · simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    convert port105_398 size board using 1 <;> simp [Prod.ext_iff] <;> omega
  · simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    convert port105_396 size board using 1 <;> simp [Prod.ext_iff] <;> omega
  · simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    convert port105_402 size board using 1 <;> simp [Prod.ext_iff] <;> omega
  · simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    convert port105_411 size board using 1 <;> simp [Prod.ext_iff] <;> omega
  · simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    convert port105_409 size board using 1 <;> simp [Prod.ext_iff] <;> omega
  · simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    convert port105_412 size board using 1 <;> simp [Prod.ext_iff] <;> omega

#print axioms centreReceivers105

end OMA.S_oeis_a225551.SolUpper105
