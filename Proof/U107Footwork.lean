import U107Route

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolLower45 SolUpper100 SolUpper102 SolUpper106
set_option maxHeartbeats 11500000
set_option linter.unnecessarySeqFocus false

def heelWidth107 (r : ℤ) : ℤ := min 14 (r+8)

def tinyNorth107 : Prop :=
  ∀ {n k : ℕ} {r j c f g : ℤ},
    21≤n → 26≤k → 3≤r → r≤10 →
    heelWidth107 r≤f → heelWidth107 r≤(n:ℤ)-1-f →
    sw100 n c r f g → |j+2-c|≤1 → 1≤c-f → c-f≤3 →
    Win n k (j,r+1) (c,r) (f,g)

/-- A single shallow-board compression, after which the bounded
alignment can cost at most five turns because its starting lag
is at most three. The corridor expands by D+3 files, not D+6. -/
theorem shallowStep107 {n k : ℕ} {r a j c f g A B : ℤ}
    (wall : 3≤c ∧ c+3<n ∧ r+1<n) (W : OnBoard n (j,r+1))
    (old : sw100 n c r f g) (deep : 3≤a ∧ a<r ∧ g≤a-2)
    (near : |j-f|≤2) (span : span107 A B j f)
    (safe : 6≤A-(r-a+1) ∧ B+(r-a+1)+6<n)
    (tail : ∀ i u x y, OnBoard n (i,a+1) → sw100 n u a x y →
      span107 (A-(r-a+3)) (B+(r-a+3)) i x → |i-x|≤2 →
      |i+2-u|≤1 → 1≤u-x ∧ u-x≤3 → Win n k (i,a+1) (u,a) (x,y)) :
    Win n (k+(r-a).toNat+6) (j,r+1) (c,r) (f,g) := by
  rw [show k+(r-a).toNat+6=(k+5)+(r-a).toNat+1 by omega]
  apply dropCycle107 (A:=A) (B:=B) (L:=2) wall W (Or.inl old) deep
    ⟨by decide,near⟩ span
  intro i x y w box frame lag
  have enough : (|i-x|).toNat+2≤5 := by omega
  have hk : k+(|i-x|).toNat+2≤k+5 := by omega
  apply liftBudget (l:=k+5) _ hk
  refine align107 (A:=A-(r-a+1)) (B:=B+(r-a+1))
    ⟨safe.1,safe.2,deep.1,by omega⟩ w box frame ?_
  intro I U F G ww sw s0 ll lq lqf
  exact tail I U F G ww sw (by rcases s0 with ⟨p,q,u,v⟩;exact ⟨by omega,by omega,by omega,by omega⟩)
    ll lq lqf

/-- The possibly large family with g≤9 does NOT require a table for
all roofs up to sixteen. Another drop puts it at eleven or below.
At eleven, the two top contacts use the old large-board North dock.
All other replies can be lowered to ten, with enough actual room
remaining for the bounded genuine-edge shelf. -/
theorem lowViaTiny107 (shelf : tinyNorth107) : lowReceiver107 := by
  intro n k r j c f g W old bank near aligned cLo cHi lip low
  rcases bank with ⟨N,R,H,top,C,j0,f0,j1,f1⟩
  have Ln : 2≤lag107 j f := lagNonneg107
  by_cases small : r≤10
  · exact shelf (by omega) (by omega) R small
      (le_trans (min_le_right ..) (by omega)) (le_trans (min_le_right ..) (by omega))
      old aligned cLo cHi
  by_cases touching : r≤g+2
  · have y0 := old.2.2.1
    have bridge : bridgeFit102 n k (f,g) 9 9 10 14 := by simp [bridgeFit102];omega
    exact northFlank106 bridge (by simp [abs_le] at near ⊢;omega) ⟨cLo,by omega⟩ (by omega)
  let a := max 3 (g+2)
  have alg : 3≤a ∧ a≤11 ∧ a<r ∧ g≤a-2 := by
    dsimp [a];simp [max_def];split <;> omega
  let A := min j f
  let B := max j f
  have Al : 3*r+16≤2*A := by dsimp [A];simp [min_def];split <;> omega
  have Br : 3*r+16≤2*((n:ℤ)-1-B) := by dsimp [B];simp [max_def];split <;> omega
  let first := k-((r-a).toNat+6)
  have cash : (first:ℤ)=(k:ℤ)-(r-a+6) := by dsimp [first];omega
  rw [show k=first+(r-a).toNat+6 by dsimp [first];omega]
  apply shallowStep107 (A:=A) (B:=B) (a:=a) (by omega) W old
    ⟨alg.1,alg.2.2.1,alg.2.2.2⟩ near
    ⟨min_le_left ..,min_le_right ..,le_max_left ..,le_max_right ..⟩ (by omega)
  intro i u x y w b frame lag fits dh
  obtain ⟨h1,h2,h3,h4⟩ := frame
  by_cases under : a≤10
  · exact shelf (by omega) (by omega) alg.1 under
      (le_trans (min_le_left ..) (by omega)) (le_trans (min_le_left ..) (by omega))
      b fits dh.1 dh.2
  have a11 : a=11 := by omega
  by_cases tall : 9≤y
  · have y0 := b.2.2.1
    have bridge : bridgeFit102 n first (x,y) 9 9 10 14 := by simp [bridgeFit102];omega
    exact northFlank106 bridge (by simp [abs_le] at lag ⊢;omega) ⟨dh.1,by omega⟩ (by omega)
  let fe := max 3 (y+2)
  have d2 : 3≤fe ∧ fe≤10 ∧ fe<a ∧ y≤fe-2 := by dsimp [fe];simp [max_def];split <;> omega
  let last := first-((a-fe).toNat+6)
  have c2 : (last:ℤ)=(first:ℤ)-(a-fe+6) := by dsimp [last];omega
  rw [show first=last+(a-fe).toNat+6 by dsimp [last];omega]
  apply shallowStep107 (A:=A-(r-a+3)) (B:=B+(r-a+3)) (a:=fe) (by omega)
    w b ⟨d2.1,d2.2.2.1,d2.2.2.2⟩ lag ⟨h1,h2,h3,h4⟩ (by omega)
  intro I U X Y ww B0 ends close lock C0
  obtain ⟨h5,h6,h7,h8⟩ := ends
  exact shelf (by omega) (by omega) d2.1 d2.2.1
    (le_trans (min_le_right ..) (by omega)) (le_trans (min_le_right ..) (by omega))
    B0 lock C0.1 C0.2

#print axioms shallowStep107
#print axioms lowViaTiny107
end OMA.S_oeis_a225551.SolUpper107
