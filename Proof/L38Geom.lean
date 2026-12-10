module
public import L1Clock
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower38
open KnightRun Shared SolLower1
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def Cap38 (m : ℤ) (p : Pt) := p.1≤m ∧ p.2≤m
def Pair38 (n : ℕ) (D m : ℤ) (q b : Pt) := ∃ v, OnBoard n v ∧ KAdj b v ∧
  ¬DefenseLine q b ∧ ¬DefenseLine q v ∧ D≤b.1+b.2 ∧ D≤v.1+v.2 ∧ Cap38 m b ∧ Cap38 m v
def Far38 (w b : Pt) : Prop := w.1+4≤b.1 ∨ b.1+4≤w.1 ∨ w.2+4≤b.2 ∨ b.2+4≤w.2
abbrev High38 (n : ℕ) (b : Pt) := b.1=(n:ℤ)-1 ∨ b.2=(n:ℤ)-1

/-- Transport the old diagonal local geometry to the light rule
kernel. The two safe squares belong to ONE pair, both keeping score. -/
private theorem diagonalCases38 (x y : ℤ) (hfar : x ≤ -2 ∨ 2 ≤ x ∨ y ≤ -2 ∨ 2 ≤ y) :
  (¬ DefenseLine (x,y) ((-1), 1) ∧ ¬ DefenseLine (x,y) (0, 0)) ∨
  (¬ DefenseLine (x,y) (1, (-1)) ∧ ¬ DefenseLine (x,y) (1, 0)) ∨
  (¬ DefenseLine (x,y) (0, 1) ∧ ¬ DefenseLine (x,y) (1, 1)) ∨
  (¬ DefenseLine (x,y) (1, (-1)) ∧ ¬ DefenseLine (x,y) (0, 0)) ∨
  (¬ DefenseLine (x,y) ((-1), 1) ∧ ¬ DefenseLine (x,y) (0, 1)) ∨
  (¬ DefenseLine (x,y) (0, 1) ∧ ¬ DefenseLine (x,y) (0, 0)) ∨
  (¬ DefenseLine (x,y) (1, 0) ∧ ¬ DefenseLine (x,y) (0, 0)) ∨
  (¬ DefenseLine (x,y) (1, 0) ∧ ¬ DefenseLine (x,y) (1, 1)) := by
  by_cases h0 : x-y = -1
  · exact (Or.inl (by simp only [DefenseLine]; omega))
  · by_cases h1 : x-y = 0
    · exact (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))
    · by_cases h2 : x-y = 1
      · exact (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))))
      · by_cases h3 : x+y = 0
        · exact (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega))))
        · by_cases h4 : x = 1
          · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))))))
          · by_cases h5 : y = 1
            · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega))))))))
            · by_cases h6 : x = 0
              · by_cases h7 : x-y = -2
                · exact (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))
                · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp only [DefenseLine]; omega))))))))
              · by_cases h7 : x-y = -2
                · exact (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega))))
                · by_cases h8 : y = 0
                  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega))))))
                  · by_cases h9 : x+y = 1
                    · by_cases h10 : x = -1
                      · exact (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))))
                      · exact (Or.inl (by simp only [DefenseLine]; omega))
                    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))))))

theorem separate38 {D : ℤ} {w b u s : Pt} (mode : w.1+w.2+5 ≤ D ∨ Far38 w b)
    (score : w.1+w.2+5 ≤ D → u.1+u.2+3 ≤ s.1+s.2)
    (ux : |u.1-w.1| ≤ 1) (uy : |u.2-w.2| ≤ 1) (sx : |s.1-b.1| ≤ 1) (sy : |s.2-b.2| ≤ 1) :
    s≠u ∧ ¬KAdj s u := by
  rcases mode with low|far
  · have c := score low
    simp [Prod.ext_iff,KAdj,abs_le] at *
    omega
  · unfold Far38 at far
    simp [Prod.ext_iff,KAdj,abs_le] at *
    omega

private theorem diagonalTranslate38 {x y qx qy a b : ℤ} (h : ¬DefenseLine (qx-x,qy-y) (a,b)) :
    ¬DefenseLine (qx,qy) (x+a,y+b) := by simp only [DefenseLine] at *;omega

theorem pairReset38 {n : ℕ} {q b w : Pt} {D m : ℤ} (hq : OnBoard n q) (ne : q≠b)
    (bx : 1≤b.1 ∧ b.1+1<n) (by_ : 1≤b.2 ∧ b.2+1<n)
    (cap : Cap38 m b) (score : D≤b.1+b.2) (apart : w.1+w.2+5≤D ∨ Far38 w b) :
    BMove n w q b q ∨ ∃ s, BMove n w q b s ∧ Pair38 n D (m+1) q s := by
  obtain ⟨x,y⟩ := b
  obtain ⟨qx,qy⟩ := q
  dsimp at bx by_ score
  by_cases adj : KAdj (x,y) (qx,qy)
  · have aa := adj
    simp only [KAdj,abs_le] at aa
    obtain ⟨nw,far⟩ := separate38 (u:=w) (s:=(qx,qy)) apart
      (by dsimp at *;omega) (by simp) (by simp)
      (by dsimp;rw [abs_le];omega) (by dsimp;rw [abs_le];omega)
    exact Or.inl ⟨hq,adj,nw,far,Or.inl rfl⟩
  right
  have choice (a b c d : ℤ) (da : -1≤a ∧ a≤1 ∧ -1≤b ∧ b≤1 ∧ (a≠0 ∨ b≠0) ∧ 0≤a+b)
      (dc : -1≤c ∧ c≤1 ∧ -1≤d ∧ d≤1 ∧ 0≤c+d) (link : KAdj (a,b) (c,d))
      (safe : ¬DefenseLine (qx-x,qy-y) (a,b) ∧ ¬DefenseLine (qx-x,qy-y) (c,d)) :
      ∃ s, BMove n w (qx,qy) (x,y) s ∧ Pair38 n D (m+1) (qx,qy) s := by
    have hs:=diagonalTranslate38 safe.1
    have hu:=diagonalTranslate38 safe.2
    have cut:=separate38 (u:=w) (s:=(x+a,y+b)) apart (by dsimp;omega)
      (by simp) (by simp) (by dsimp;rw [abs_le];omega) (by dsimp;rw [abs_le];omega)
    refine ⟨(x+a,y+b),⟨by simp [OnBoard];omega,by simp [KAdj,abs_le,Prod.ext_iff];omega,
      cut.1,cut.2,Or.inr (centre_not_attacked hs)⟩,(x+c,y+d),by simp [OnBoard];omega,
      by simp [KAdj,abs_le,Prod.ext_iff] at link ⊢;omega,hs,hu,by dsimp;omega,by dsimp;omega,?_,?_⟩ <;>
      simp [Cap38] at cap ⊢ <;> omega
  have far : qx-x≤-2 ∨ 2≤qx-x ∨ qy-y≤-2 ∨ 2≤qy-y := by
    simp [KAdj,abs_le,Prod.ext_iff] at adj ne
    omega
  rcases diagonalCases38 (qx-x) (qy-y) far with h|h|h|h|h|h|h|h <;>
    exact choice _ _ _ _ (by decide) (by decide) (by simp [KAdj];decide) h

/-- Exact old interiorCapped interface on the light rule edition. -/
def InteriorAt38 (n : ℕ) : Prop :=
  ∀ {k : ℕ} {w q b : Pt} {e g : ℤ}, 5≤n → 2*g+2≤(n:ℤ) →
    Edge n e w → Edge n g b → OnBoard n b → OnBoard n q →
    q≠b → Apart w b → ¬Attacked w q b → Win n k w q b →
    2*e+g-5≤2*(k:ℤ)

def Above38 (l b : Pt) : Prop := l.1≤b.1 ∧ l.2≤b.2
def WallReserve38 (n : ℕ) (q b l : Pt) : Prop :=
  ∃ u, OnBoard n u ∧ KAdj b u ∧ ¬DefenseLine q b ∧ ¬DefenseLine q u ∧ Above38 l b ∧ Above38 l u
def WallGap38 (w l : Pt) (r : ℕ) : Prop :=
  w.1+(r:ℤ)+2≤l.1 ∨ w.2+(r:ℤ)+2≤l.2

/-- Exact old CentreBudget.centre_reserve_no_win interface. Loading
the archival full Mathlib environment is separated from this check. -/
def HighWallAt38 (n : ℕ) : Prop :=
  ∀ {r : ℕ} {w q b l : Pt}, 5≤n → OnBoard n b → l.1≤(n:ℤ)-3 → l.2≤(n:ℤ)-3 →
    WallReserve38 n q b l → WallGap38 w l r → ¬Win n r w q b

#print axioms separate38
#print axioms pairReset38
end OMA.S_oeis_a225551.SolLower38
