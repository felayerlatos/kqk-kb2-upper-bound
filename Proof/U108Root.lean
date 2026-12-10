import U108Entry
import U107Final

namespace OMA.S_oeis_a225551.SolUpper108
open KnightRun Shared SolLower45 SolUpper98 SolUpper100 SolUpper106 SolUpper107

def wingM108 (r j f g : ℤ) : ℕ :=
  (max (max j (r+1)) (max (f+g+1-j) (f+g-r))).toNat

/-- The old bank is not required. On these states the distance saved
by immediately deciding the edge pays for the queen hook. Short
entries use the actual orientation rather than an overestimate. -/
def hookReady108 (n k : ℕ) (r j c f g : ℤ) : Prop :=
  let M := wingM108 r j f g
  4≤j ∧ 3≤r ∧ 2≤f ∧ 2≤g ∧ 1≤c-f ∧ c-f≤4 ∧ g+3≤r ∧
  f+g+4<n ∧ f+g+5<j+r+1 ∧
  ((c=f+1 ∧ 2*f+g+M+1≤(k:ℤ)) ∨
   (c=f+2 ∧ f+2*g+M+1≤(k:ℤ)) ∨
   (2*f+g+M+4≤(k:ℤ) ∧ f+2*g+M+4≤(k:ℤ)))

theorem wingWin108 {n k : ℕ} {r j c f g : ℤ}
    (openBoard : OnBoard n (j,r+1)) (ready : hookReady108 n k r j c f g) :
    Win n k (j,r+1) (c,r) (f,g) := by
  obtain ⟨j0,r0,f0,g0,cl,ch,d,w,h,pay⟩ := ready
  let M := wingM108 r j f g
  have A : j≤(M:ℤ) := by
    dsimp [M,wingM108]
    have q : j≤max (max j (r+1)) (max (f+g+1-j) (f+g-r)) :=
      le_trans (le_max_left ..) (le_max_left ..)
    omega
  have B : r+1≤(M:ℤ) := by
    dsimp [M,wingM108]
    have q : r+1≤max (max j (r+1)) (max (f+g+1-j) (f+g-r)) :=
      le_trans (le_max_right ..) (le_max_left ..)
    omega
  have C : f+g+1-j≤(M:ℤ) := by
    dsimp [M,wingM108]
    have q : f+g+1-j≤max (max j (r+1)) (max (f+g+1-j) (f+g-r)) :=
      le_trans (le_max_left ..) (le_max_right ..)
    omega
  have D : f+g-r≤(M:ℤ) := by
    dsimp [M,wingM108]
    have q : f+g-r≤max (max j (r+1)) (max (f+g+1-j) (f+g-r)) :=
      le_trans (le_max_right ..) (le_max_right ..)
    omega
  have rail : railRoom108 n M (f+g+1) j (r+1) :=
    ⟨openBoard,j0,by omega,by omega,by omega,A,B,C,by omega⟩
  rcases pay with ⟨eq,bill⟩|⟨eq,bill⟩|⟨bill₁,bill₂⟩
  · exact directHook108 true rail ⟨by omega,by omega,by omega⟩
      (by simp [hookQueen108,eq]) (by simp [hookQueen108];omega)
      (by simpa [M,hookClock108] using bill)
  · exact directHook108 false rail ⟨by omega,by omega,by omega⟩
      (by simp [hookQueen108,eq]) (by simp [hookQueen108];omega)
      (by simpa [M,hookClock108] using bill)
  · exact enterHooks108 rail (by omega) ⟨bill₂,bill₁⟩

/-- The U107 root interface restricted further by the geometry of
a true North OR a true West hook. No new unconditional root claim. -/
def afterHooksRemaining108 (t : ℕ) : Prop :=
  ∀ y : ℤ, 1≤y → y≤(t:ℤ)-5 → ∀ j c f g : ℤ,
    OnBoard (board98 t) (j,y+3) → 3≤c → c<(board98 t:ℤ) →
    1≤c-f → c-f≤4 → |j-f|≤3 → sw100 (board98 t) c (y+2) f g →
    2≤f → (g≠0 ∨ y+2≤6) → ¬ northReady106 t y f g →
    ¬ diagReady106 t y j c f g →
    (t:ℤ)-4-y≤(((t:ℤ)-2+y).toNat:ℤ)-2*g →
    ¬ pivotReady107 (board98 t) ((t:ℤ)-2+y).toNat (y+2) j f g →
    ¬ hookReady108 (board98 t) ((t:ℤ)-2+y).toNat (y+2) j c f g →
    Win (board98 t) ((t:ℤ)-2+y).toNat (j,y+3) (c,y+2) (f,g)

theorem rootLeftWithHooks108 {t : ℕ} (large : 16≤t) (finish : afterHooksRemaining108 t) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (-1,0)) := by
  apply rootLeftResidual107 large
  intro y lo hi j c f g W qc qc' dif dif' lag old f2 g0 north dia clock pivot
  by_cases yes : hookReady108 (board98 t) ((t:ℤ)-2+y).toNat (y+2) j c f g
  · have h : y+2+1=y+3 := by omega
    simpa only [h] using wingWin108 (by rwa [h]) yes
  · exact finish y lo hi j c f g W qc qc' dif dif' lag old f2 g0 north dia clock pivot yes

#print axioms wingWin108
#print axioms rootLeftWithHooks108
end OMA.S_oeis_a225551.SolUpper108
