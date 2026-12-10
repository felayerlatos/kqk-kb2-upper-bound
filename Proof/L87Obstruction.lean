import L87Reopen

namespace OMA.S_oeis_a225551.SolLower87
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69
  SolLower70 SolLower81 SolLower86

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1900000

local macro "g87x" : tactic =>
  `(tactic| (simp [Mouth81,Room81,Window81,OnBoard,KAdj,Apart,abs_le,close57,Prod.ext_iff,
    shapeQ81,add45,sub45,sideDist42,floors45,width45,farK68,DefenseLine,Stock68,dec68,
    shortWhite86,shortBlack86,EntryStock87,OneDebt70] at * <;> omega))

theorem onlyRefuge87 {n : ℕ} {O f : P45} {e : ℤ} (sign : e= -1 ∨ e=1)
    (rep : BMove n (add45 O (2*e,0)) (add45 O (0,-4)) (add45 O (e,-2)) f) :
    f=add45 O (2*e,-3) := by
  rcases sign with rfl|rfl
  · have v := classifyLocal69 (by decide :
      replies69 (-2,0) (0,-4) (-1,-2) [(-2,-3)]=true) (by simpa using rep)
    simp at v
    simp only [show (-2:ℤ)=2*(-1) by decide] at v
    rw [←v,addSub61]
  · have v := classifyLocal69 (by decide :
      replies69 (2,0) (0,-4) (1,-2) [(2,-3)]=true) (by simpa using rep)
    simp at v
    simp
    rw [←v,addSub61]

theorem onlySide87 {n : ℕ} {O f : P45} {e : ℤ} (sign : e= -1 ∨ e=1)
    (rep : BMove n (add45 O (2*e,-1)) (add45 O (0,-4)) (add45 O (2*e,-3)) f) :
    f=add45 O (3*e,-3) := by
  rcases sign with rfl|rfl
  · have v := classifyLocal69 (by decide :
      replies69 (-2,-1) (0,-4) (-2,-3) [(-3,-3)]=true) (by simpa using rep)
    simp at v
    have w : f=add45 O (-3,-3) := by rw [←v,addSub61]
    simpa using w
  · have v := classifyLocal69 (by decide :
      replies69 (2,-1) (0,-4) (2,-3) [(3,-3)]=true) (by simpa using rep)
    simp at v
    simp
    rw [←v,addSub61]

/-- On this actually reachable near seating, the fixed stock/away
interface fails after the first King turn following a paid-free
Queen move. Both reply menus are singletons even before Keep
filtering. But South depth is intact and the previous Queen has
already funded the gap: this is NOT a consecutive-fast counterexample. -/
theorem quietExitObstruction87 {n r : ℕ} {O : P45} {F : R45} {e : ℤ}
    (pos : 1≤r) (room : Mouth81 n r O F) (sign : e= -1 ∨ e=1) :
    let W := add45 O (2*e,0)
    let B := add45 O (e,-2)
    let Q := add45 O (0,-4)
    let U := add45 O (2*e,-1)
    QuietSeed87 n F W (add45 O shapeQ81) B ∧
    WMove n W (add45 O shapeQ81) B W Q ∧
    ∀ f,BMove n W Q B f →
      f=add45 O (2*e,-3) ∧ f≠Q ∧ WMove n W Q f U Q ∧
      ∀ g, BMove n U Q f g →
        g=add45 O (3*e,-3) ∧ g≠Q ∧
        floors45 n (dec68 F none) g ∧
        ¬RunStock87 n (dec68 F none) U g := by
  dsimp only
  have ri := mouthRoom81 pos room
  have ready : ReadyOrd86 n F (add45 O (2*e,0)) (add45 O shapeQ81) (add45 O (e,-2)) :=
    fun k Q m=>mouthNearMount86 pos room sign m
  have ent : EntryStock87 n F (add45 O (2*e,0)) (add45 O (e,-2)) := by
    simpa using twoDeepMouth87 (i:=1) room sign (Or.inl rfl) (w:=add45 O (2*e,0)) (by g87x)
  refine ⟨ordinarySeeds87 ent ready,?_⟩
  have Qon := onRoom81 ri (by decide : Window81 (0,-4))
  have move : WMove n (add45 O (2*e,0)) (add45 O shapeQ81) (add45 O (e,-2))
      (add45 O (2*e,0)) (add45 O (0,-4)) := by
    refine Or.inr ⟨rfl,Qon,by g87x,by g87x,(0,-1),by decide,5,by decide,by g87x,?_⟩
    intro j lo hi h
    rcases h with h|h <;> rcases sign with rfl|rfl <;> g87x
  refine ⟨move,?_⟩
  intro f ans
  have f0 := onlyRefuge87 sign ans
  subst f
  refine ⟨rfl,by g87x,?_,?_⟩
  · refine Or.inl ⟨rfl,onRoom81 ri (by rcases sign with rfl|rfl <;> decide),?_,?_,?_,?_⟩ <;> g87x
  · intro g reply
    have g0 := onlySide87 sign reply
    subst g
    refine ⟨rfl,by g87x,?_⟩
    constructor
    · intro a
      rcases sign with rfl|rfl <;> cases a <;> g87x
    · rintro (all|⟨a,d,away⟩)
      · have s := all .south
        g87x
      · by_cases eq : a=.south
        · subst a
          g87x
        · have s := d.2 .south (Ne.symm eq)
          g87x

/-- Every one of the three replayed failure endpoints is in
this strip. Its transverse/north stock survives one more
arbitrary legal same-floor King reply, not just a nominated seat. -/
theorem southExitHalo87 {n r : ℕ} {O b : P45} {F : R45}
    (room : Mouth81 n r O F) (row : b.2=O.2-3) (side : |b.1-O.1|≤3) :
    DebtHalo87 n (dec68 F none) .south 1 b := by
  constructor
  · intro a
    cases a <;> g87x
  · intro a ne
    cases a <;> (first | contradiction | g87x)

/-- At the bad exit the missing stock is confined to South.
The old ordinary receipt supplies an all-ray, all-horizon
single-face reopening, even though RunStock was false. -/
theorem repairQuietExit87 {n r k z p j : ℕ} {O Q : P45} {F M R : R45} {e : ℤ}
    (pos : 1≤r) (room : Mouth81 n r O F) (sign : e= -1 ∨ e=1)
    (bill : Bill68 M F R z p)
    (start : Start n (add45 O (2*e,-1)) (add45 O (0,-4)) (add45 O (3*e,-3)))
    (move : WMove n (add45 O (2*e,-1)) (add45 O (0,-4)) (add45 O (3*e,-3)) (add45 O (2*e,-1)) Q) :
    let x : Seat87 := ⟨add45 O (2*e,-1),add45 O (0,-4),add45 O (3*e,-3),
      dec68 F none,R,j,z+1,p⟩
    BMove n x.w Q x.b Q ∨
    ∃ f,Turn87 n M x x.w Q f (.face .south) ∧
      Keep45 n (floors45 n (after87 x x.w Q f (.face .south)).F) Q k x.w f ∧
      RunStock87 n (after87 x x.w Q f (.face .south)).F x.w f := by
  dsimp only
  let x : Seat87 := ⟨add45 O (2*e,-1),add45 O (0,-4),add45 O (3*e,-3),dec68 F none,R,j,z+1,p⟩
  refine reopenOneDebt87 (x:=x) (k:=k) (a:=.south) bill ⟨rfl,rfl,rfl,rfl⟩ start ?_ ?_ ?_ move
  · intro a
    have st := room.2.2.2.2 a
    simp [x,dec68]
    omega
  · simp only [x]
    g87x
  · change OneDebt70 n (dec68 F none) .south (add45 O (3*e,-3))
    apply haloDebt87 (southExitHalo87 room (by g87x) ?_)
    rcases sign with rfl|rfl <;> g87x

#print axioms southExitHalo87
#print axioms onlyRefuge87
#print axioms repairQuietExit87
#print axioms quietExitObstruction87
end OMA.S_oeis_a225551.SolLower87
