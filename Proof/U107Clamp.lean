import U107Geometry

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolLower45 SolUpper100 SolUpper103 SolUpper105
open EdgeBridge (After)
set_option maxHeartbeats 10500000
set_option linter.unnecessarySeqFocus false

def span107 (a b j f : ℤ) : Prop := a≤j ∧ a≤f ∧ j≤b ∧ f≤b

local macro "cl107" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,DefenseLine,abs_le,Prod.ext_iff,
       sw100,se100,box107,span107] at * <;> omega))

theorem setRight107 {n k : ℕ} {i c r x y : ℤ}
    (room : 1≤x ∧ x+5<n ∧ 3≤r ∧ r+1<n)
    (old : box107 n c r x y)
    (tail : ∀ f g, |x-f|≤1 → |y-g|≤1 → sw100 n (x+2) r f g →
      Win n k (i,r+1) (x+2,r) (f,g)) :
    Win n (k+1) (i,r+1) (c,r) (x,y) := by
  by_cases eq : c=x+2
  · subst c
    have ready : sw100 n (x+2) r x y := by rcases old with a|a <;> cl107
    exact liftBudget (tail x y (by simp) (by simp) ready) (by omega)
  have F := boxInside107 old
  have move := slideRank103 (n:=n) (i:=i) (h:=r+1) (x:=x) (y:=y) (u:=c) (v:=r) (z:=x+2)
    (by cl107) (by omega) F.2.2 eq
  refine ⟨_,_,move,startSw105 (by omega) (by omega) ⟨F.1,by omega,F.2.2⟩ (Or.inl (by omega)) ?_⟩
  intro f g adj b
  exact tail f g (by cl107) (by cl107) b

theorem setLeft107 {n k : ℕ} {i c r x y : ℤ}
    (room : 5≤x ∧ x+1<n ∧ 3≤r ∧ r+1<n)
    (old : box107 n c r x y)
    (tail : ∀ f g, |x-f|≤1 → |y-g|≤1 → se100 n (x-2) r f g →
      Win n k (i,r+1) (x-2,r) (f,g)) :
    Win n (k+1) (i,r+1) (c,r) (x,y) := by
  by_cases eq : c=x-2
  · subst c
    have ready : se100 n (x-2) r x y := by rcases old with a|a <;> cl107
    exact liftBudget (tail x y (by simp) (by simp) ready) (by omega)
  have F := boxInside107 old
  have move := slideRank103 (n:=n) (i:=i) (h:=r+1) (x:=x) (y:=y) (u:=c) (v:=r) (z:=x-2)
    (by cl107) (by omega) F.2.2 eq
  refine ⟨_,_,move,startSe107 (by omega) (by omega) ⟨F.1,by omega,F.2.2⟩ (Or.inl (by omega)) ?_⟩
  intro f g adj b
  exact tail f g (by cl107) (by cl107) b

/-- The king follows from the west. The queen at u (ahead of Black)
prevents fleeing horizontally faster than the exact initial distance. -/
theorem chaseRight107 {n k : ℕ} {u r A B : ℤ}
    (room : 3≤u ∧ u+3<n ∧ 3≤r ∧ r+1<n) (fence : u≤B+2)
    (tail : ∀ j f g, OnBoard n (j,r+1) → sw100 n u r f g →
      span107 (A-1) (B+1) j f → |j-f|≤1 → Win n k (j,r+1) (u,r) (f,g))
    (m : ℕ) {i x y : ℤ} (wo : OnBoard n (i,r+1))
    (place : A≤i ∧ i≤u-2) (rel : i≤x+1) (budget : u-2-i≤(m:ℤ))
    (old : sw100 n u r x y) :
    Win n (k+m) (i,r+1) (u,r) (x,y) := by
  induction m generalizing i x y with
  | zero =>
    exact liftBudget (tail i x y wo old (by cl107) (by cl107)) (by omega)
  | succ m ih =>
    by_cases close : x≤i+1
    · exact liftBudget (tail i x y wo old (by cl107) (by cl107)) (by omega)
    let j := i+1
    have B0 : OnBoard n (j,r+1) := by dsimp [j];cl107
    have king : WMove n (i,r+1) (u,r) (x,y) (j,r+1) (u,r) := by
      left
      dsimp [j]
      cl107
    obtain ⟨f0,g0,live⟩ := swLive100 (by omega) old
    refine ⟨_,_,king,Or.inr ⟨(f0,g0),(swReplies100 (by omega) old).2 live⟩,?_⟩
    rintro ⟨f,g⟩ m
    obtain ⟨adj,nx⟩ := (swReplies100 (by omega) old).1 m
    exact ⟨by cl107,ih B0 (by dsimp [j];cl107) (by dsimp [j];cl107) (by dsimp [j];omega) nx⟩

theorem chaseLeft107 {n k : ℕ} {u r A B : ℤ}
    (room : 3≤u ∧ u+3<n ∧ 3≤r ∧ r+1<n) (fence : A-2≤u)
    (tail : ∀ j f g, OnBoard n (j,r+1) → se100 n u r f g →
      span107 (A-1) (B+1) j f → |j-f|≤1 → Win n k (j,r+1) (u,r) (f,g))
    (m : ℕ) {i x y : ℤ} (wo : OnBoard n (i,r+1))
    (place : u+2≤i ∧ i≤B) (rel : x≤i+1) (budget : i-(u+2)≤(m:ℤ))
    (old : se100 n u r x y) :
    Win n (k+m) (i,r+1) (u,r) (x,y) := by
  induction m generalizing i x y with
  | zero =>
    exact liftBudget (tail i x y wo old (by cl107) (by cl107)) (by omega)
  | succ m ih =>
    by_cases close : i≤x+1
    · exact liftBudget (tail i x y wo old (by cl107) (by cl107)) (by omega)
    let j := i-1
    have B0 : OnBoard n (j,r+1) := by dsimp [j];cl107
    have king : WMove n (i,r+1) (u,r) (x,y) (j,r+1) (u,r) := by
      left
      dsimp [j]
      cl107
    obtain ⟨f0,g0,live⟩ := seLive100 (by omega) old
    refine ⟨_,_,king,Or.inr ⟨(f0,g0),(seReplies100 (by omega) old).2 live⟩,?_⟩
    rintro ⟨f,g⟩ m
    obtain ⟨adj,nx⟩ := (seReplies100 (by omega) old).1 m
    exact ⟨by cl107,ih B0 (by dsimp [j];cl107) (by dsimp [j];cl107) (by dsimp [j];omega) nx⟩

/-- The first recut chooses the side away from White's approach. At
the end we restore a canonical right queen. Black may retreat during
the whole process. The covered hull expands by only two files on
each side, even if the royal horizontal pursuit is long. -/
theorem align107 {n k : ℕ} {c r i f g A B : ℤ}
    (room : 6≤A ∧ B+6<n ∧ 3≤r ∧ r+1<n)
    (W : OnBoard n (i,r+1)) (old : box107 n c r f g)
    (span : span107 A B i f)
    (tail : ∀ j u x y, OnBoard n (j,r+1) → sw100 n u r x y →
      span107 (A-2) (B+2) j x → |j-x|≤2 → |j+2-u|≤1 → 1≤u-x ∧ u-x≤3 →
      Win n k (j,r+1) (u,r) (x,y)) :
    Win n (k+(|i-f|).toNat+2) (i,r+1) (c,r) (f,g) := by
  have final (j u x y : ℤ) (wo : OnBoard n (j,r+1)) (b : box107 n u r x y)
      (s : span107 (A-1) (B+1) j x) (l : |j-x|≤1) :
      Win n (k+1) (j,r+1) (u,r) (x,y) := by
    apply setRight107 (by cl107) b
    intro f g dx dy pos
    exact tail j (x+2) f g wo pos (by cl107) (by cl107) (by cl107) (by cl107)
  let m := (|i-f|).toNat
  change Win n (k+m+2) (i,r+1) (c,r) (f,g)
  rw [show k+m+2=(k+1)+m+1 by omega]
  by_cases ord : i≤f
  · have fuel : (m:ℤ)=f-i := by
      dsimp [m]
      rw [abs_of_nonpos (by omega : i-f≤0)]
      omega
    apply setRight107 (by cl107) old
    intro x y dx dy nb
    exact chaseRight107 (u:=f+2) (A:=A) (B:=B) (by cl107) (by cl107)
      (fun j x y w b s l=>final j (f+2) x y w (Or.inl b) s l)
      m W (by cl107) (by cl107) (by omega) nb
  · have fuel : (m:ℤ)=i-f := by
      dsimp [m]
      rw [abs_of_nonneg (by omega : 0≤i-f)]
      omega
    apply setLeft107 (by cl107) old
    intro x y dx dy nb
    exact chaseLeft107 (u:=f-2) (A:=A) (B:=B) (by cl107) (by cl107)
      (fun j x y w b s l=>final j (f-2) x y w (Or.inr b) s l)
      m W (by cl107) (by cl107) (by omega) nb

#print axioms chaseRight107
#print axioms chaseLeft107
#print axioms align107
end OMA.S_oeis_a225551.SolUpper107
