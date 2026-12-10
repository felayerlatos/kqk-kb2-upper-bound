import L84West
import L83Diameter

namespace OMA.S_oeis_a225551.SolLower84
open KnightRun Shared SolLower1 SolLower38 SolLower39 SolLower40 SolLower41 SolLower42 SolLower45
  SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower73 SolLower74
  SolLower82 SolLower83
open private prefixStart68 from L68Root
open private least39 isLeast39 depths39 boundDepth39 from L39Scope

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1300000

local macro "g84e" : tactic =>
  `(tactic| (simp [loc72,pt71,diagC69,add45,sub45,OnBoard,KAdj,Apart,close57,abs_le,
     Prod.ext_iff,DefenseLine,sideDist42,uf71,floors45,orig38,width45] at * <;> omega))

def westMenu84 (y : ℤ) : List P45 :=
  if y= -1 then [(-1,1),(-1,3),(0,3)] else [(-1,3),(0,3)]

theorem exactWestMenu84 {l : ℕ} {y : ℤ} (big : 9≤l) (ok : y= -1 ∨ y=0 ∨ y=1) :
    WMove (2*l+1) (dropW83 l) (dropQ83 l) (dropB83 l) (loc72 l (-2,y)) (dropQ83 l) ∧
    ∀ f, BMove (2*l+1) (loc72 l (-2,y)) (dropQ83 l) (dropB83 l) f ↔
      ∃ p∈westMenu84 y, f=loc72 l p := by
  have cert : replies69 (-2,y) (1,0) (0,2) (westMenu84 y)=true := by
    rcases ok with rfl|rfl|rfl <;> decide
  refine ⟨?_,?_⟩
  · refine Or.inl ⟨rfl,?_,?_,?_,?_,?_⟩ <;> g84e
  · intro f
    constructor
    · intro r
      have p := classifyLocal69 (O:=diagC69 l) cert r
      exact ⟨_,p,(addSub61 _ _).symm⟩
    · rintro ⟨p,mem,rfl⟩
      have inside : OnBoard (2*l+1) (loc72 l p) := by
        rcases ok with rfl|rfl|rfl <;> simp [westMenu84] at mem
        · rcases mem with rfl|rfl|rfl <;> g84e
        · rcases mem with rfl|rfl <;> g84e
        · rcases mem with rfl|rfl <;> g84e
      exact (allowedLocal69 cert mem inside).1

theorem strongerDropBound84 {l k : ℕ} (big : 9≤l)
    (st : Start (2*l+1) (dropW83 l) (dropQ83 l) (dropB83 l))
    (win : Win (2*l+1) k (dropW83 l) (dropQ83 l) (dropB83 l)) :
    3*(l:ℤ)-7≤2*(k:ℤ) := by
  by_contra! h
  exact tightDropClosed84 big (by omega) st win

/-- The selected inward seat is legal after the named actual
White Queen move from the original first-King line. -/
theorem realDropReply84 {l : ℕ} (big : 9≤l) :
    BMove (2*l+1) (dropW83 l) (dropQ83 l) (loc72 l (1,2)) (dropB83 l) ∧
      dropB83 l≠dropQ83 l :=
  replyLocal83 (l:=l) (w:=dropW83 l) (a:=(1,2)) (q:=(1,0)) (f:=(0,2))
    (by g84e) (by decide) (by g84e) (by decide)

theorem evenTiming84 {m T : ℕ} (big : 5≤m) :
    (2*(T:ℤ)<5*((2*m:ℕ):ℤ)-5) ↔ T≤5*m-3 := by omega

theorem tightRemainder84 {m : ℕ} (big : 5≤m) :
    (5*m-3)-(2*m+1)=3*m-4 ∧ (3*m-4)-1=3*m-5 := by omega

/-- This root connection is intentionally conditional on the
specified actual sequence of passed turns, not a root strategy.
Both first King destinations are allowed. All Kings of the
real prefix and every real Queen ply count against the budget. -/
theorem namedRootArm84 {m J Z k : ℕ} {U f0 : P45} (mb : 5≤m)
    (which : U=(0,1) ∨ U=(1,1))
    (m0 : WMove (2*(2*m)+1) (0,0) (1,0) (orig38 (((2*m):ℕ):ℤ)) U (1,0))
    (r0 : BMove (2*(2*m)+1) U (1,0) (orig38 (((2*m):ℕ):ℤ)) f0) (no0 : f0≠(1,0))
    (path : RootLine38 (2*(2*m)+1) U (1,0) f0 J Z (dropW83 (2*m)) (1,0) (loc72 (2*m) (1,2)))
    (budget : 1+J+Z+1+k≤5*m-3)
    (all : ∀ f, BMove (2*(2*m)+1) (dropW83 (2*m)) (dropQ83 (2*m)) (loc72 (2*m) (1,2)) f →
      f≠dropQ83 (2*m) ∧ Win (2*(2*m)+1) k (dropW83 (2*m)) (dropQ83 (2*m)) f) : False := by
  have half : 9≤2*m := by omega
  have u : U.2=1 := by rcases which with rfl|rfl <;> rfl
  have cap := (rootLineCaps38 path).2.1
  have walked : 2*m≤1+J := by g84e
  have original := originalStart74 (n:=2*(2*m)+1) (L:=(((2*m):ℕ):ℤ)) (by omega) (by omega)
  have source := prefixStart68 (stepStart original m0 r0 no0) path
  have mv := (kingEarlyFee82 (k:=1) half (by decide)).1
  obtain ⟨rep,no⟩ := realDropReply84 half
  have ready := stepStart source mv rep no
  have tail := (all _ rep).2
  exact tightDropClosed84 half (by omega) ready tail

/-- This is the exact sufficient global missing premise for
raising the old lower bound on the 4m+1 residue by one. -/
theorem evenDiameterFromRoot84 (m : ℕ) (big : 5≤m)
    (deny : ¬Win (4*m+1) (5*m-3) (0,0) (1,0) (fixedBlack39 (4*m+1))) :
    5*m-2≤a (4*m+1) := by
  let n := 4*m+1
  have nsize : 9≤n := by dsimp [n]; omega
  have nodd : n%2=1 := by dsimp [n]; omega
  have wins : ∃ k, Win n k (0,0) (1,0) (fixedBlack39 n) :=
    ⟨_,rootWin40 n nsize nodd⟩
  let k := least39 n (0,0) (1,0) (fixedBlack39 n)
  have z := isLeast39 wins
  have witness : k∈depths39 n := ⟨_,_,_,rootLegal39 n nsize nodd,z⟩
  have up := le_csSup (boundDepth39 n) witness
  change k≤a n at up
  have sameBoard : 2*(2*m)+1=n := by dsimp [n]; omega
  have sameBlack : fixedBlack39 n=orig38 (((2*m):ℕ):ℤ) := by
    simp [fixedBlack39,orig38,Prod.ext_iff,n] <;> omega
  have wr : Win (2*(2*m)+1) k (0,0) (1,0) (orig38 (((2*m):ℕ):ℤ)) := by
    rw [sameBoard,←sameBlack]
    exact z.1
  have lower := rootClock83 (l:=2*m) (by omega) wr
  have notEqual : k≠5*m-3 := fun e => deny (e ▸ z.1)
  change 5*m-2≤a n
  omega

#print axioms exactWestMenu84
#print axioms strongerDropBound84
#print axioms evenTiming84
#print axioms tightRemainder84
#print axioms namedRootArm84
#print axioms evenDiameterFromRoot84
end OMA.S_oeis_a225551.SolLower84
