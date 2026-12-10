import L85Rays
import L81Root

namespace OMA.S_oeis_a225551.SolLower86
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower57 SolLower61
  SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower73 SolLower81 SolLower82 SolLower84 SolLower85
open private boardFrom45 from L45Rect
open private legalOff57 from L57Vane

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 17000
set_option maxHeartbeats 9000000

def inside86 (v : P45) : Prop := -5≤v.1 ∧ v.1≤5 ∧ -3≤v.2 ∧ v.2≤5
instance (v : P45) : Decidable (inside86 v) := by unfold inside86;infer_instance

def shortWhite86 (e : ℤ) : P45 := (2*e,0)
def shortBlack86 (e : ℤ) : P45 := (e,-2)
def shortCheck86 (e : ℤ) : P45 := (2*e,-1)

def shortTake86 (e : ℤ) (q : P45) : Prop :=
  KAdj (shortBlack86 e) q ∧ ¬close57 q (shortWhite86 e)
instance (e : ℤ) (q : P45) : Decidable (shortTake86 e q) := by unfold shortTake86;infer_instance

def shortSkip86 (e : ℤ) (q : P45) : Prop :=
  q=shortBlack86 e ∨ q=shortWhite86 e ∨ q=shortCheck86 e ∨ shortTake86 e q
instance (e : ℤ) (q : P45) : Decidable (shortSkip86 e q) := by unfold shortSkip86;infer_instance

def shortTiles86 (e : ℤ) : List LateTile85 :=
  if e=1 then [((0,-3),[(0,-3),(0,-2),(1,-3),(1,-1),(2,-2),(2,-1)]),
    ((1,-3),[(1,-3),(1,-2),(2,-3),(2,-2)]),
    ((0,-1),[(0,-1),(0,0),(1,-1),(1,1),(2,0),(2,2),(3,1),(3,3),(4,2),(4,4),(5,3),(5,4)]),
    ((0,-3),[(0,-3),(0,-2),(1,-3),(1,-2)]),
    ((0,-3),[(-1,-3),(-1,-2),(0,-3),(0,-1),(1,-2),(1,0),(2,-1),(2,0)]),
    ((1,-3),[(1,-3),(1,-2),(2,-3),(2,-1),(3,-2),(3,-1)]),
    ((2,-3),[(1,-2),(1,-1),(2,-3),(2,0),(3,-3),(3,1),(4,-2),(4,1),(5,-1),(5,0)]),
    ((2,-2),[(2,-2),(2,-1),(3,-3),(3,0),(4,-3),(4,0),(5,-2),(5,-1)]),
    ((0,-3),[(-2,-2),(-2,-1),(-1,-3),(-1,-1),(0,-3),(0,-2)]),
    ((0,-1),[(0,-1),(0,0),(1,-1),(1,1),(2,0),(2,1)]),
    ((0,-2),[(0,-2),(0,-1),(1,-3),(1,0),(2,-3),(2,0),(3,-2),(3,-1)]),
    ((0,-3),[(-1,-3),(-1,-2),(0,-3),(0,-2)])] else [((-2,-3),[(-4,-2),(-4,-1),(-3,-3),(-3,-1),(-2,-3),(-2,-2)]),
    ((0,-1),[(0,-1),(0,0),(1,-1),(1,1),(2,0),(2,2),(3,1),(3,3),(4,2),(4,4),(5,3),(5,4)]),
    ((-2,-3),[(-3,-3),(-3,-2),(-2,-3),(-2,-2)]),
    ((-1,-3),[(-1,-3),(-1,-2),(0,-3),(0,-2)]),
    ((-2,-3),[(-2,-3),(-2,-2),(-1,-3),(-1,-2)]),
    ((-2,-3),[(-3,-3),(-3,-2),(-2,-3),(-2,-1),(-1,-2),(-1,0),(0,-1),(0,0)]),
    ((-2,-3),[(-3,-2),(-3,-1),(-2,-3),(-2,-1),(-1,-3),(-1,-2)]),
    ((-2,-3),[(-3,-3),(-3,-2),(-2,-3),(-2,-1),(-1,-2),(-1,-1)]),
    ((-2,-2),[(-2,-2),(-2,-1),(-1,-2),(-1,-1)]),
    ((-2,-2),[(-2,-2),(-2,-1),(-1,-3),(-1,-1),(0,-3),(0,-2)]),
    ((0,-1),[(0,-1),(0,0),(1,-1),(1,1),(2,0),(2,1)])]

def shortBase86 (e : ℤ) (t : LateTile85) : Prop :=
  KAdj (shortBlack86 e) t.1 ∧ ¬close57 t.1 (shortWhite86 e) ∧ t.1∈t.2
instance (e : ℤ) (t : LateTile85) : Decidable (shortBase86 e t) := by unfold shortBase86;infer_instance

def shortMenu86 (e : ℤ) (q : P45) : Bool :=
  decide (shortSkip86 e q) || (shortTiles86 e).any (fun t =>
    decide (shortBase86 e t) && (t.2.all (fun a => decide (inside86 a)) && reserveCheck69 q t.2))

structure ShortTile86 (e : ℤ) (q : P45) (t : LateTile85) : Prop where
  base : shortBase86 e t
  fit : ∀ a∈t.2, inside86 a
  shape : Static61 q t.2

local macro "g86m" : tactic =>
  `(tactic| (simp [inside86,shortWhite86,shortBlack86,shortCheck86,shortTake86,shortSkip86,fit85,
    along85,shapeQ81,Mouth81,Room81,Window81,OnBoard,KAdj,Apart,close57,abs_le,Prod.ext_iff,
    DefenseLine,sideDist42,floors45,width45,add45,sub45,dec68,farK68,Stock68] at * <;> omega))

theorem shortFinite86 {e : ℤ} {d : P45} {s : ℕ} (dir : e= -1 ∨ e=1)
    (hd : d∈dirs) (lo : 1≤s) (hi : s≤12) :
    shortSkip86 e (along85 shapeQ81 d s) ∨ ∃ t, ShortTile86 e (along85 shapeQ81 d s) t := by
  have h : dirs.all (fun d => (List.range 12).all (fun t => shortMenu86 e (along85 shapeQ81 d (t+1))))=true := by
    rcases dir with rfl|rfl <;> decide
  have m := List.all_eq_true.mp (List.all_eq_true.mp h d hd) (s-1) (List.mem_range.mpr (by omega))
  rw [show s-1+1=s by omega] at m
  rcases Bool.or_eq_true_iff.mp m with hit|pick
  · exact Or.inl (of_decide_eq_true hit)
  · obtain ⟨t,_,valid⟩ := List.any_eq_true.mp pick
    have v := Bool.and_eq_true_iff.mp valid
    have z := Bool.and_eq_true_iff.mp v.2
    exact Or.inr ⟨t,of_decide_eq_true v.1,fun a ha => of_decide_eq_true (List.all_eq_true.mp z.1 a ha),
      reserveCertified69 z.2⟩

theorem longShort86 {d p : P45} {s : ℕ} (hd : d∈dirs) (h : 12≤s) (fit : inside86 p) :
    DefenseLine (along85 shapeQ81 d s) p ↔ DefenseLine (along85 shapeQ81 d 12) p := by
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> g86m

theorem shortAll86 {e : ℤ} {d : P45} {s : ℕ} (dir : e= -1 ∨ e=1) (hd : d∈dirs) (pos : 1≤s) :
    shortSkip86 e (along85 shapeQ81 d s) ∨ ∃ t, ShortTile86 e (along85 shapeQ81 d s) t := by
  by_cases sm : s≤12
  · exact shortFinite86 dir hd pos sm
  have no : ¬shortSkip86 e (along85 shapeQ81 d 12) := by
    have h : dirs.all (fun d => decide (¬shortSkip86 e (along85 shapeQ81 d 12)))=true := by
      rcases dir with rfl|rfl <;> decide
    exact of_decide_eq_true (List.all_eq_true.mp h d hd)
  rcases shortFinite86 dir hd (s:=12) (by decide) (by decide) with bad|⟨t,pane⟩
  · exact (no bad).elim
  · exact Or.inr ⟨t,pane.base,pane.fit,⟨fun a ha off =>
        pane.shape.1 a ha ((longShort86 hd (by omega) (pane.fit a ha)).mp off),pane.shape.2⟩⟩

theorem mouthPriceFits86 {n r : ℕ} {O : P45} {F : R45}
    (room : Mouth81 n r O F) (v : P45) (h : inside86 v) :
    floors45 n (dec68 F none) (add45 O v) := by
  intro a
  cases a <;> g86m

theorem mouthPriceBoard86 {n r : ℕ} {O : P45} {F : R45} (pos : 1≤r)
    (room : Mouth81 n r O F) (v : P45) (h : inside86 v) :
    OnBoard n (add45 O v) := by
  apply boardFrom45 (F:=dec68 F none) (fun s=>by have a := room.2.2.2.2 s;g86m)
  exact mouthPriceFits86 room v h

theorem mouthTranslate86 {n r : ℕ} {O w q b f : P45} {F : R45}
    (pos : 1≤r) (room : Mouth81 n r O F) (fit : inside86 f)
    (hop : KAdj b f) (safe : ¬close57 f w) (off : ¬DefenseLine q f) :
    BMove n (add45 O w) (add45 O q) (add45 O b) (add45 O f) ∧ add45 O f≠add45 O q :=
  legalOff57 (mouthPriceBoard86 pos room f fit) (by g86m) (by g86m) (by g86m)

/-- This exceptional protected check uses an intermediate shelf.
Only the next King move needs a different rule, after which the
ordinary floor is maintained by a static two-by-two shelf. -/
theorem shortSpecialMount86 {n r k : ℕ} {O : P45} {F : R45}
    (pos : 1≤r) (room : Mouth81 n r O F) {e : ℤ} (dir : e= -1 ∨ e=1) :
    Mount68 n k (dec68 F none) (add45 O (shortWhite86 e)) (add45 O (shortCheck86 e))
      (add45 O (shortBlack86 e)) := by
  have first : BMove n (add45 O (shortWhite86 e)) (add45 O (shortCheck86 e))
      (add45 O (shortBlack86 e)) (add45 O (0,-2)) ∧ add45 O (0,-2)≠add45 O (shortCheck86 e) := by
    rcases dir with rfl|rfl <;> exact mouthTranslate86 pos room (by decide) (by decide) (by decide) (by decide)
  refine ⟨_,first.1,Or.inr ?_⟩
  let S : List P45 := [(-e,-2),(-e,-3),(-2*e,-2),(-2*e,-3)]
  have shape : Static61 (shortCheck86 e) S := by rcases dir with rfl|rfl <;> exact reserveCertified69 (by decide)
  have fit (a : P45) (mem : a∈S) : floors45 n (dec68 F none) (add45 O a) := by
    apply mouthPriceFits86 room
    simp [S] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> rcases dir with rfl|rfl <;> decide
  have nn (s : Side42) : 0≤dec68 F none s := by have a := room.2.2.2.2 s;g86m
  have next (i : ℕ) (U : P45) : Keep45 n (floors45 n (dec68 F none)) (add45 O (shortCheck86 e))
      i U (add45 O (-e,-2)) := by
    exact keepTranslated71 nn shape fit (by simp [S])
  have here := mouthPriceFits86 room (0,-2) (by decide)
  cases k with
  | zero => exact here
  | succ k =>
    refine ⟨here,?_⟩
    intro U km _ _
    let u := sub45 O U
    have eq : add45 O u=U := addSub61 _ _
    have safe : ¬close57 (-e,-2) u := by
      dsimp [u]
      rcases dir with rfl|rfl <;> g86m
    have reply : BMove n (add45 O u) (add45 O (shortCheck86 e)) (add45 O (0,-2))
        (add45 O (-e,-2)) := by
      rcases dir with rfl|rfl <;> exact (mouthTranslate86 pos room (by decide) (by decide) safe (by decide)).1
    exact ⟨_,eq ▸ reply,Or.inr (next k U)⟩

theorem mouthNearMount86 {n r k : ℕ} {O Q : P45} {F : R45} {e : ℤ}
    (pos : 1≤r) (room : Mouth81 n r O F) (dir : e= -1 ∨ e=1)
    (mv : WMove n (add45 O (shortWhite86 e)) (add45 O shapeQ81) (add45 O (shortBlack86 e))
      (add45 O (shortWhite86 e)) Q) :
    Mount68 n k (dec68 F none) (add45 O (shortWhite86 e)) Q (add45 O (shortBlack86 e)) := by
  have qm := mv.resolve_left (fun a=>a.2.2.1.1 rfl)
  obtain ⟨d,hd,t,one,eq,_⟩ := qm.2.2.2.2
  let q := along85 shapeQ81 d t
  have eq : Q=add45 O q := by rw [eq]; simp [q,along85,add45,Prod.ext_iff,add_assoc]
  rw [eq] at mv ⊢
  have queen := mv.resolve_left (fun a=>a.2.2.1.1 rfl)
  rcases shortAll86 dir hd one with pass|⟨T,pane⟩
  · change shortSkip86 e q at pass
    rcases pass with b|w|special|take
    · exact (queen.2.2.2.1 (congrArg (add45 O) b)).elim
    · exact (queen.2.2.1 (congrArg (add45 O) w)).elim
    · rw [special]
      exact shortSpecialMount86 pos room dir
    · have hop := take.1
      have far := take.2
      have H : ¬close57 (add45 O q) (add45 O (shortWhite86 e)) := by g86m
      have J : KAdj (add45 O (shortBlack86 e)) (add45 O q) := by g86m
      exact ⟨_,⟨queen.2.1,J,by g86m,fun h=>H h.2,Or.inl rfl⟩,Or.inl rfl⟩
  · change ShortTile86 e q T at pane
    obtain ⟨a,b,mem⟩ := pane.base
    have reply := mouthTranslate86 pos room (pane.fit _ mem) a b (pane.shape.1 _ mem)
    have nn (s : Side42) : 0≤dec68 F none s := by have h := room.2.2.2.2 s;g86m
    exact ⟨_,reply.1,Or.inr (keepTranslated71 nn pane.shape (fun v hv=>mouthPriceFits86 room v (pane.fit v hv)) mem)⟩

#print axioms shortAll86
#print axioms shortSpecialMount86
#print axioms mouthNearMount86
end OMA.S_oeis_a225551.SolLower86

