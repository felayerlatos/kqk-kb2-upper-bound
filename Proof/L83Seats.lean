import L82Ranks

namespace OMA.S_oeis_a225551.SolLower83
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower74 SolLower75 SolLower76 SolLower82
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1400000

local macro "g83s" : tactic =>
  `(tactic| (simp [loc72,pt71,diagC69,add45,sub45,OnBoard,KAdj,Apart,close57,abs_le,
     Prod.ext_iff,DefenseLine,sideDist42,uf71,floors45,below74,Cap38,orig38,width45] at * <;> omega))

abbrev q83 (l : ℕ) := loc72 l (3,2)
abbrev a83 (l : ℕ) := loc72 l (2,0)
abbrev b83 (l : ℕ) := loc72 l (1,1)
abbrev c83 (l : ℕ) := loc72 l (0,1)
abbrev xq83 (l : ℕ) := loc72 l (4,1)
abbrev d83 (l : ℕ) := loc72 l (3,-1)

def normal83 (l : ℕ) (w b : P45) : Prop :=
  (b=a83 l ∧ w.1+w.2≠2*(l:ℤ)-2) ∨ b=b83 l ∨
  (b=c83 l ∧ w.1+w.2=2*(l:ℤ)-2)
def exception83 (l : ℕ) (b : P45) : Prop := b=a83 l ∨ b=d83 l

theorem apartSum83 {u f : P45} (h : u.1+u.2+3≤f.1+f.2) : ¬close57 f u := by
  g83s

theorem replyLocal83 {l : ℕ} {w a q f : P45}
    (board : OnBoard (2*l+1) (loc72 l f)) (hop : KAdj a f)
    (sep : ¬close57 (loc72 l f) w) (off : ¬DefenseLine q f) :
    BMove (2*l+1) w (loc72 l q) (loc72 l a) (loc72 l f) ∧ loc72 l f≠loc72 l q := by
  have n : ¬DefenseLine (loc72 l q) (loc72 l f) := by g83s
  have h : KAdj (loc72 l a) (loc72 l f) := by g83s
  have no : loc72 l f≠loc72 l q := by
    intro z
    rw [z] at n
    simp [DefenseLine] at n
  exact ⟨⟨board,h,by g83s,by g83s,Or.inr (centre_not_attacked n)⟩,no⟩

theorem normalAdvance83 {l : ℕ} {w U b : P45} (big : 9≤l) (m : normal83 l w b)
    (next : U.1+U.2≤2*(l:ℤ)-1) :
    ∃ f, BMove (2*l+1) U (q83 l) b f ∧ f≠q83 l ∧ normal83 l U f := by
  rcases m with ⟨rfl,old⟩|rfl|⟨rfl,old⟩
  · have rr := replyLocal83 (l:=l) (a:=(2,0)) (f:=(1,1)) (q:=(3,2)) (w:=U)
      (by g83s) (by decide) (apartSum83 (by g83s)) (by decide)
    exact ⟨_,rr.1,rr.2,Or.inr (Or.inl rfl)⟩
  · by_cases same : U.1+U.2=2*(l:ℤ)-2
    · have rr := replyLocal83 (l:=l) (a:=(1,1)) (f:=(0,1)) (q:=(3,2)) (w:=U)
        (by g83s) (by decide) (apartSum83 (by g83s)) (by decide)
      exact ⟨_,rr.1,rr.2,Or.inr (Or.inr ⟨rfl,same⟩)⟩
    · have rr := replyLocal83 (l:=l) (a:=(1,1)) (f:=(2,0)) (q:=(3,2)) (w:=U)
        (by g83s) (by decide) (apartSum83 (by g83s)) (by decide)
      exact ⟨_,rr.1,rr.2,Or.inl ⟨rfl,same⟩⟩
  · have rr := replyLocal83 (l:=l) (a:=(0,1)) (f:=(1,1)) (q:=(3,2)) (w:=U)
      (by g83s) (by decide) (apartSum83 (by g83s)) (by decide)
    exact ⟨_,rr.1,rr.2,Or.inr (Or.inl rfl)⟩

theorem exceptionalAdvance83 {l : ℕ} {U b : P45} (big : 9≤l) (m : exception83 l b)
    (next : U.1+U.2≤2*(l:ℤ)-1) :
    ∃ f, BMove (2*l+1) U (xq83 l) b f ∧ f≠xq83 l ∧ exception83 l f := by
  rcases m with rfl|rfl
  · have rr := replyLocal83 (l:=l) (a:=(2,0)) (f:=(3,-1)) (q:=(4,1)) (w:=U)
      (by g83s) (by decide) (apartSum83 (by g83s)) (by decide)
    exact ⟨_,rr.1,rr.2,Or.inr rfl⟩
  · have rr := replyLocal83 (l:=l) (a:=(3,-1)) (f:=(2,0)) (q:=(4,1)) (w:=U)
      (by g83s) (by decide) (apartSum83 (by g83s)) (by decide)
    exact ⟨_,rr.1,rr.2,Or.inl rfl⟩

def mainPane83 : List P45 := [(1,-1),(1,-2),(2,-2),(2,-1),(-1,1),(0,1),(1,1),(-2,0),(-2,1),(2,0),(-3,0),(-3,1),(1,-3),(2,-3),(0,0),(-1,0)]
def exceptionPane83 : List P45 := [(1,-1),(1,0),(2,-2),(2,0),(3,-2),(3,-1),(2,-3),(3,-3)]

theorem mainHot83 {l k : ℕ} {w v : P45} (big : 9≤l) (mem : v∈mainPane83) :
    Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-3))) (q83 l) k w (loc72 l v) := by
  have fits (a : P45) (m : a∈mainPane83) : floors45 (2*l+1) (uf71 ((l:ℤ)-3)) (loc72 l a) := by
    simp [mainPane83] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> g83s
  exact keepTranslated71 (by intro s; g83s)
    (reserveCertified69 (by decide : reserveCheck69 (3,2) mainPane83=true)) fits mem

theorem exHot83 {l k : ℕ} {w v : P45} (big : 9≤l) (mem : v∈exceptionPane83) :
    Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-3))) (xq83 l) k w (loc72 l v) := by
  have fits (a : P45) (m : a∈exceptionPane83) : floors45 (2*l+1) (uf71 ((l:ℤ)-3)) (loc72 l a) := by
    simp [exceptionPane83] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> g83s
  exact keepTranslated71 (by intro s; g83s)
    (reserveCertified69 (by decide : reserveCheck69 (4,1) exceptionPane83=true)) fits mem

/-- If White moves from a sum at most 2L-1 to the later band,
only the actual two arrival rows 2L and 2L+1 have to be covered.
Black's selected off-ray reply enters a verified static region. -/
theorem mainCross83 {l k : ℕ} {w U b : P45} (big : 9≤l) (m : normal83 l w b)
    (near : 2*(l:ℤ)≤U.1+U.2 ∧ U.1+U.2≤2*(l:ℤ)+1) (apart : Apart U b) :
    ∃ f, BMove (2*l+1) U (q83 l) b f ∧ f≠q83 l ∧
      Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-3))) (q83 l) k U f := by
  have use {a f : P45} (mem : f∈mainPane83) (hop : KAdj a f) (off : ¬DefenseLine (3,2) f)
      (gap : ¬close57 (loc72 l f) U) :
      ∃ z, BMove (2*l+1) U (q83 l) (loc72 l a) z ∧ z≠q83 l ∧
        Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-3))) (q83 l) k U z := by
    have floors := keepAt45 (mainHot83 (k:=0) (w:=U) big mem)
    have on : OnBoard (2*l+1) (loc72 l f) := by
      have A := floors .west
      have B := floors .east
      have C := floors .south
      have D := floors .north
      g83s
    have r := replyLocal83 on hop gap off
    exact ⟨_,r.1,r.2,mainHot83 big mem⟩
  rcases m with ⟨rfl,_⟩|rfl|⟨rfl,_⟩
  · have covered : ¬close57 (loc72 l (1,-1)) U ∨ ¬close57 (loc72 l (1,1)) U ∨ ¬close57 (loc72 l (2,-1)) U := by g83s
    rcases covered with h|h|h
    · exact use (a:=(2,0)) (f:=(1,-1)) (by decide) (by decide) (by decide) h
    · exact use (a:=(2,0)) (f:=(1,1)) (by decide) (by decide) (by decide) h
    · exact use (a:=(2,0)) (f:=(2,-1)) (by decide) (by decide) (by decide) h
  · have covered : ¬close57 (loc72 l (0,0)) U ∨ ¬close57 (loc72 l (0,1)) U ∨ ¬close57 (loc72 l (2,0)) U := by g83s
    rcases covered with h|h|h
    · exact use (a:=(1,1)) (f:=(0,0)) (by decide) (by decide) (by decide) h
    · exact use (a:=(1,1)) (f:=(0,1)) (by decide) (by decide) (by decide) h
    · exact use (a:=(1,1)) (f:=(2,0)) (by decide) (by decide) (by decide) h
  · have covered : ¬close57 (loc72 l (-1,0)) U := by g83s
    exact use (a:=(0,1)) (f:=(-1,0)) (by decide) (by decide) (by decide) covered

theorem exceptionCross83 {l k : ℕ} {U b : P45} (big : 9≤l) (m : exception83 l b)
    (near : 2*(l:ℤ)≤U.1+U.2 ∧ U.1+U.2≤2*(l:ℤ)+1) (apart : Apart U b) :
    ∃ f, BMove (2*l+1) U (xq83 l) b f ∧ f≠xq83 l ∧
      Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-3))) (xq83 l) k U f := by
  have use {a f : P45} (mem : f∈exceptionPane83) (hop : KAdj a f) (off : ¬DefenseLine (4,1) f)
      (gap : ¬close57 (loc72 l f) U) :
      ∃ z, BMove (2*l+1) U (xq83 l) (loc72 l a) z ∧ z≠xq83 l ∧
        Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-3))) (xq83 l) k U z := by
    have floors := keepAt45 (exHot83 (k:=0) (w:=U) big mem)
    have on : OnBoard (2*l+1) (loc72 l f) := by
      have A := floors .west
      have B := floors .east
      have C := floors .south
      have D := floors .north
      g83s
    have r := replyLocal83 on hop gap off
    exact ⟨_,r.1,r.2,exHot83 big mem⟩
  rcases m with rfl|rfl
  · have covered : ¬close57 (loc72 l (1,-1)) U ∨ ¬close57 (loc72 l (1,0)) U ∨ ¬close57 (loc72 l (3,-1)) U := by g83s
    rcases covered with h|h|h
    · exact use (a:=(2,0)) (f:=(1,-1)) (by decide) (by decide) (by decide) h
    · exact use (a:=(2,0)) (f:=(1,0)) (by decide) (by decide) (by decide) h
    · exact use (a:=(2,0)) (f:=(3,-1)) (by decide) (by decide) (by decide) h
  · have covered : ¬close57 (loc72 l (2,-2)) U ∨ ¬close57 (loc72 l (2,0)) U ∨ ¬close57 (loc72 l (3,-2)) U := by g83s
    rcases covered with h|h|h
    · exact use (a:=(3,-1)) (f:=(2,-2)) (by decide) (by decide) (by decide) h
    · exact use (a:=(3,-1)) (f:=(2,0)) (by decide) (by decide) (by decide) h
    · exact use (a:=(3,-1)) (f:=(3,-2)) (by decide) (by decide) (by decide) h

#print axioms normalAdvance83
#print axioms exceptionalAdvance83
#print axioms mainCross83
#print axioms exceptionCross83
end OMA.S_oeis_a225551.SolLower83
