import L73Rotate

namespace OMA.S_oeis_a225551.SolLower74
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1400000

abbrev hot74 (L h : ℤ) : R45 := uf71 (L-h-1)
abbrev frame74 (L h : ℤ) : R45 := uf71 (L-h-2)

def pairPoint74 (L d h : ℤ) (b : P45) : Prop :=
  b.1≤L+h ∧ b.2≤L+h ∧ 2*L+d≤b.1+b.2

/-- The only exception to the early shelf that the OLD score cap
does not rule out: short knight offset aimed inward from EAST
or NORTH on a capped column or row. -/
def cold74 (L h : ℤ) (q b : P45) : Prop :=
  (b.1=L+h ∧ q.1+1=b.1 ∧ (q.2+2=b.2 ∨ b.2+2=q.2)) ∨
  (b.2=L+h ∧ q.2+1=b.2 ∧ (q.1+2=b.1 ∨ b.1+2=q.1))

def knight74 (q : P45) : Prop :=
  ((q.1=-1 ∨ q.1=1) ∧ (q.2=-2 ∨ q.2=2)) ∨
  ((q.1=-2 ∨ q.1=2) ∧ (q.2=-1 ∨ q.2=1))

def square74 (x y : ℤ) : List P45 := [(0,0),(x,0),(0,y),(x,y)]

def clean74 (q : P45) (x y : ℤ) : Prop :=
  ¬DefenseLine q (x,0) ∧ ¬DefenseLine q (0,y) ∧ ¬DefenseLine q (x,y)

local macro "geo74" : tactic =>
  `(tactic| (simp [pairPoint74,hot74,frame74,uf71,cold74,knight74,clean74,sideDist42,add45,sub45,
    KAdj,Apart,DefenseLine,OnBoard,abs_le,Prod.ext_iff] at * <;> omega))

/-- Place the square opposite the two signs of the Queen. If its
short diagonal is hit, reverse just the smaller component, unless
the Queen is precisely a knight away. This is symbolic, not an atlas
of possible board widths or Queen coordinates. -/
theorem cleanSquare74 {q : P45} (off : ¬DefenseLine q (0,0)) (notKnight : ¬knight74 q) :
    ∃ x y : ℤ, (x=-1 ∨ x=1) ∧ (y=-1 ∨ y=1) ∧ clean74 q x y := by
  obtain ⟨a,b⟩ := q
  by_cases A : 0<a <;> by_cases B : 0<b
  · by_cases C : a<b
    · by_cases D : b=a+1
      · exact ⟨1,-1,by decide,by decide,by geo74⟩
      · exact ⟨-1,-1,by decide,by decide,by geo74⟩
    · by_cases D : a=b+1
      · exact ⟨-1,1,by decide,by decide,by geo74⟩
      · exact ⟨-1,-1,by decide,by decide,by geo74⟩
  · by_cases C : a < -b
    · by_cases D : -b=a+1
      · exact ⟨1,1,by decide,by decide,by geo74⟩
      · exact ⟨-1,1,by decide,by decide,by geo74⟩
    · by_cases D : a=-b+1
      · exact ⟨-1,-1,by decide,by decide,by geo74⟩
      · exact ⟨-1,1,by decide,by decide,by geo74⟩
  · by_cases C : -a<b
    · by_cases D : b=-a+1
      · exact ⟨-1,-1,by decide,by decide,by geo74⟩
      · exact ⟨1,-1,by decide,by decide,by geo74⟩
    · by_cases D : -a=b+1
      · exact ⟨1,1,by decide,by decide,by geo74⟩
      · exact ⟨1,-1,by decide,by decide,by geo74⟩
  · by_cases C : -a < -b
    · by_cases D : -b=-a+1
      · exact ⟨-1,1,by decide,by decide,by geo74⟩
      · exact ⟨1,1,by decide,by decide,by geo74⟩
    · by_cases D : -a=-b+1
      · exact ⟨1,-1,by decide,by decide,by geo74⟩
      · exact ⟨1,1,by decide,by decide,by geo74⟩

theorem squareStatic74 {q : P45} {x y : ℤ} (xt : x=-1 ∨ x=1) (yt : y=-1 ∨ y=1)
    (off : ¬DefenseLine q (0,0)) (clean : clean74 q x y) : Static61 q (square74 x y) := by
  have geometry : Static61 (20,13) (square74 x y) := by
    rcases xt with rfl|rfl <;> rcases yt with rfl|rfl <;> exact reserveCertified69 (by decide)
  refine ⟨?_,geometry.2⟩
  intro p hp
  simp [square74] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact off
  · exact clean.1
  · exact clean.2.1
  · exact clean.2.2

theorem staticHot74 {n k : ℕ} {L h : ℤ} {w q b : P45} {R : List P45}
    (depth : 1≤L-h) (shape : Static61 (sub45 b q) R)
    (fit : ∀ f∈R, floors45 n (hot74 L h) (add45 b f)) (mem : (0,0)∈R) :
    Keep45 n (floors45 n (hot74 L h)) q k w b := by
  have here : add45 b (0,0)=b := by simp [add45]
  have hot := keepTranslated71 (k:=k) (O:=b) (w:=w) (by intro s; geo74) shape fit mem
  simpa only [addSub61,here] using hot

private theorem knightMenu74 {q : P45} (h : knight74 q) :
    q=(-1,-2) ∨ q=(-1,2) ∨ q=(1,-2) ∨ q=(1,2) ∨
    q=(-2,-1) ∨ q=(2,-1) ∨ q=(-2,1) ∨ q=(2,1) := by
  simp [knight74,Prod.ext_iff] at *
  omega

/-- Either the non-knight 2×2 or a six-seat knight shelf. In the
knight case it needs two squares in just ONE outward direction.
The old high-diagonal pair guarantees the low-face slack. -/
theorem warmInner74 {n k : ℕ} {L d h : ℤ} {w q b : P45}
    (board : (n:ℤ)=2*L+1) (dd : 2≤d) (depth : 1≤L-h)
    (seat : pairPoint74 L d h b) (off : ¬DefenseLine q b) (good : ¬cold74 L h q b) :
    Keep45 n (floors45 n (hot74 L h)) q k w b := by
  have off' : ¬DefenseLine (sub45 b q) (0,0) := by geo74
  by_cases nk : knight74 (sub45 b q)
  · rcases knightMenu74 nk with e|e|e|e|e|e|e|e
    · apply staticHot74 (R:=[(0,0),(0,1),(1,-1),(1,1),(2,-1),(2,0)]) depth (reserveCertified69 ?_) ?_ (by decide)
      · rw [e]; decide
      · intro p hp s
        simp at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> cases s <;> geo74
    · apply staticHot74 (R:=[(0,0),(0,-1),(1,1),(1,-1),(2,1),(2,0)]) depth (reserveCertified69 ?_) ?_ (by decide)
      · rw [e]; decide
      · intro p hp s
        simp at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> cases s <;> geo74
    · apply staticHot74 (R:=[(0,0),(0,1),(-1,-1),(-1,1),(-2,-1),(-2,0)]) depth (reserveCertified69 ?_) ?_ (by decide)
      · rw [e]; decide
      · intro p hp s
        simp at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> cases s <;> geo74
    · apply staticHot74 (R:=[(0,0),(0,-1),(-1,1),(-1,-1),(-2,1),(-2,0)]) depth (reserveCertified69 ?_) ?_ (by decide)
      · rw [e]; decide
      · intro p hp s
        simp at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> cases s <;> geo74
    · apply staticHot74 (R:=[(0,0),(1,0),(-1,1),(1,1),(-1,2),(0,2)]) depth (reserveCertified69 ?_) ?_ (by decide)
      · rw [e]; decide
      · intro p hp s
        simp at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> cases s <;> geo74
    · apply staticHot74 (R:=[(0,0),(-1,0),(1,1),(-1,1),(1,2),(0,2)]) depth (reserveCertified69 ?_) ?_ (by decide)
      · rw [e]; decide
      · intro p hp s
        simp at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> cases s <;> geo74
    · apply staticHot74 (R:=[(0,0),(1,0),(-1,-1),(1,-1),(-1,-2),(0,-2)]) depth (reserveCertified69 ?_) ?_ (by decide)
      · rw [e]; decide
      · intro p hp s
        simp at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> cases s <;> geo74
    · apply staticHot74 (R:=[(0,0),(-1,0),(1,-1),(-1,-1),(1,-2),(0,-2)]) depth (reserveCertified69 ?_) ?_ (by decide)
      · rw [e]; decide
      · intro p hp s
        simp at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> cases s <;> geo74

  · obtain ⟨x,y,xt,yt,clean⟩ := cleanSquare74 off' nk
    apply staticHot74 (R:=square74 x y) depth (squareStatic74 xt yt off' clean) ?_ (by simp [square74])
    intro p hp s
    simp [square74] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> rcases xt with rfl|rfl <;> rcases yt with rfl|rfl <;> cases s <;> geo74

#print axioms cleanSquare74
#print axioms warmInner74
end OMA.S_oeis_a225551.SolLower74
