import L71Repair
import L71Root

namespace OMA.S_oeis_a225551.SolLower71
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70
open private totalBump68 twoBill68 from L68Ledger
set_option linter.unnecessarySeqFocus false

local macro "num71" : tactic =>
  `(tactic| (simp [pt71,uf71,add45,sub45,OnBoard,KAdj,Apart,close57,abs_le,Edge,Cap38,
    Prod.ext_iff,DefenseLine,farK68,Across68,EastStock68,sideDist42,dec68] at * <;> omega))
local macro "stock71" : tactic =>
  `(tactic| (simp [stockIff71,floor71] <;> omega))

/-- With one named candidate fee instead of two, the exact condition
is half the ordinary-turn count. It is not an unconditional rebate. -/
theorem bumpBudgetIff71 {M F R : R45} {z p : ℕ} {a : Side42} (old : Bill68 M F R z p) :
    Bill68 M (dec68 F (some a)) (bump68 R a) (z+1) p ↔
      2*R a≤(z:ℤ)-(p:ℤ) := by
  constructor
  · intro next
    have h := (next.2.1 a).2
    simp [bump68] at h
    omega
  · intro cheap
    obtain ⟨pz,non,all,book⟩ := old
    refine ⟨by omega,?_,by rw [totalBump68]; omega,?_⟩
    · intro s
      have base := non s
      by_cases e : a=s
      · subst s
        simp only [bump68]
        omega
      · simp only [bump68,if_neg e,add_zero]
        omega
    · intro s
      have h := book s
      by_cases e : a=s <;> simp [bump68,dec68,e] <;> omega

/-- At most one face can be unaffordable. With two actual
different surcharge offers the current ledger always accepts one. -/
theorem twoPrices71 {M F R : R45} {z p : ℕ} {a b : Side42}
    (old : Bill68 M F R z p) (ne : a≠b) :
    Bill68 M (dec68 F (some a)) (bump68 R a) (z+1) p ∨
    Bill68 M (dec68 F (some b)) (bump68 R b) (z+1) p := by
  have non (s : Side42) := (old.2.1 s).1
  have sum := twoBill68 ne non
  have limit := old.2.2.1
  by_cases left : 2*R a≤(z:ℤ)-(p:ℤ)
  · exact Or.inl ((bumpBudgetIff71 old).mpr left)
  · exact Or.inr ((bumpBudgetIff71 old).mpr (by omega))

/-- A genuine boundary of ordinary inward remounting. The queen
sets a check on the old black file; every legal reply is one file
outward, regardless of the board width. -/
theorem fileReplies71 {l : ℕ} {x : ℤ} {f : P45}
    (rep : BMove (2*l+1) (pt71 l (x-2) (-1)) (pt71 l x 2) (pt71 l x 0) f) :
    (f=pt71 l (x+1) (-1) ∨ f=pt71 l (x+1) 0) ∧
    ¬Stock68 (2*l+1) (dec68 (uf71 ((l:ℤ)-x)) none) f := by
  let O := pt71 l x 0
  have tr : BMove (2*l+1) (add45 O (-2,-1)) (add45 O (0,2)) (add45 O (0,0)) f := by
    simpa [O,add45,pt71,sub_eq_add_neg,add_assoc] using rep
  have menu := classifyLocal69
    (by decide : replies69 (-2,-1) (0,2) (0,0) [(1,-1),(1,0)]=true) tr
  simp at menu
  have choices : f=pt71 l (x+1) (-1) ∨ f=pt71 l (x+1) 0 := by
    rcases menu with lo|hi
    · have h := congrArg (add45 O) lo
      rw [addSub61] at h
      exact Or.inl (by simpa [O,add45,pt71,add_assoc] using h)
    · have h := congrArg (add45 O) hi
      rw [addSub61] at h
      exact Or.inr (by simpa [O,add45,pt71,add_assoc] using h)
  refine ⟨choices,?_⟩
  intro hot
  have stop := hot .east
  rcases choices with rfl|rfl <;> num71

theorem fileRay71 {l : ℕ} {x : ℤ} (hx : 5≤x) (hl : x+3≤(l:ℤ)) :
    WMove (2*l+1) (pt71 l (x-2) (-1)) (pt71 l (x+3) 2) (pt71 l x 0)
      (pt71 l (x-2) (-1)) (pt71 l x 2) := by
  refine Or.inr ⟨rfl,by num71,by num71,by num71,(-1,0),by decide,3,by decide,by num71,?_⟩
  intro j _ _ h
  rcases h with h|h <;> num71

/-- The actual file exception is coverable with only one face charged,
so it need not enter P when the current East ledger has a slot. -/
theorem fileEast71 {l k z p : ℕ} {M R : R45} {x : ℤ} (hx : 5≤x) (hl : x+2≤(l:ℤ))
    (old : Bill68 M (uf71 ((l:ℤ)-x)) R z p)
    (cheap : 2*R .east≤(z:ℤ)-(p:ℤ)) :
    let G := dec68 (uf71 ((l:ℤ)-x)) (some .east)
    let w := pt71 l (x-2) (-1)
    let q := pt71 l x 2
    ∃ f, BMove (2*l+1) w q (pt71 l x 0) f ∧ f≠q ∧ Warm70 (2*l+1) k G w q f ∧
      Bill68 M G (bump68 R .east) (z+1) p := by
  dsimp only
  have deep : ∀ s, 2≤uf71 ((l:ℤ)-x) s := by intro s; num71
  have wide : width45 (2*l+1) (uf71 ((l:ℤ)-x)) := by unfold width45; num71
  have debt : OneDebt70 (2*l+1) (uf71 ((l:ℤ)-x)) .east (pt71 l x 0) := by
    constructor
    · intro s
      cases s <;> num71
    · intro s ne
      cases s <;> (first | contradiction | num71)
  obtain ⟨f,rep,h⟩ := payChosen70 (k:=k) deep wide debt (w:=pt71 l (x-2) (-1)) (q:=pt71 l x 2)
    (by num71) (by num71)
  have nc : f≠pt71 l x 2 := by
    obtain ⟨u|u,_⟩ := fileReplies71 rep <;> rw [u] <;> num71
  exact ⟨f,rep,nc,h.resolve_left nc,(bumpBudgetIff71 old).mpr cheap⟩

def earlyBox71 : List P45 := [(0,0),(0,1),(1,0),(1,1)]

/-- Intercept the cold family before the four named King moves:
the first ordinary Q's actual reply at (3,0) already belongs to a
bank of hot cells. Choosing this Keep does not need the next White
move, or require that a later White King pursue in the old direction. -/
theorem beforeCold71 {l k : ℕ} (size : 8≤l) :
    Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-4))) (pt71 l 8 2) k (cyW71 l) (pt71 l 3 0) := by
  have base := reserveCertified69 (by decide : reserveCheck69 (5,2) earlyBox71=true)
  have fit (a : P45) (ha : a∈earlyBox71) :
      floors45 (2*l+1) (uf71 ((l:ℤ)-4)) (add45 (pt71 l 3 0) a) := by
    simp [earlyBox71] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> num71
  have h := keepTranslated71 (k:=k) (O:=pt71 l 3 0) (w:=cyW71 l) (by intro s; num71)
    base fit (by decide : ((0,0):P45)∈earlyBox71)
  simpa [pt71,add45,add_assoc] using h

theorem beyondCold71 {l T : ℕ} (size : 8≤l)
    (st : Start (2*l+1) (cyW71 l) (pt71 l 8 2) (pt71 l 3 0))
    (win : Win (2*l+1) T (cyW71 l) (pt71 l 8 2) (pt71 l 3 0)) :
    Nonempty (DonorExit71 (2*l+1) T (cyW71 l) (pt71 l 8 2) (pt71 l 3 0) (uf71 ((l:ℤ)-4))
      (uf71 ((l:ℤ)-5)) (fun _ => 0) 1 0) := by
  have eq : (fun s => uf71 ((l:ℤ)-5) s+1)=uf71 ((l:ℤ)-4) := by
    funext s
    simp [uf71]
    omega
  apply sponsorExit71 _ _ (by rw [eq]; exact beforeCold71 size) _ st win
  · intro s
    num71
  · unfold width45
    num71
  · refine ⟨by decide,fun _ => ⟨le_rfl,by change (0:ℤ)≤2; decide⟩,by decide,?_⟩
    intro s
    simp [uf71]
    omega

#print axioms bumpBudgetIff71
#print axioms twoPrices71
#print axioms fileReplies71
#print axioms fileRay71
#print axioms fileEast71
#print axioms beforeCold71
#print axioms beyondCold71
end OMA.S_oeis_a225551.SolLower71