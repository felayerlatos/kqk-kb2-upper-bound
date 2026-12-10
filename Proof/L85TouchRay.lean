import L85Rays

namespace OMA.S_oeis_a225551.SolLower85
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61
  SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower73 SolLower74 SolLower82 SolLower83 SolLower84
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 26000000
set_option maxRecDepth 18000

def touchW85 : P45 := (0,1)
def touchB85 : P45 := (1,3)
def deepB85 : P45 := (1,2)

local macro "g85t" : tactic =>
  `(tactic| (simp [fit85,DefenseLine,Prod.ext_iff,KAdj,close57,abs_le,touchW85,touchB85,deepB85,
    loc72,pt71,diagC69,add45,sub45,OnBoard,sideDist42,floors45,uf71,Edge] at * <;> omega))

/-- Preserve the four Queen lines on the entire nine-by-nine window.
A far rank or file either keeps its transverse coordinate or contributes
at most one diagonal, represented with both coordinates outside the box. -/
theorem touchProj85 {q : P45} (out : ¬fit85 14 q) :
    ∃ r : P45, fit85 14 r ∧ ¬fit85 4 r ∧
      ∀ p, fit85 4 p → (DefenseLine q p ↔ DefenseLine r p) := by
  obtain ⟨x,y⟩ := q
  by_cases X : -4≤x ∧ x≤4
  · refine ⟨(x,14),by g85t,by g85t,?_⟩
    intro p fits
    g85t
  · by_cases Y : -4≤y ∧ y≤4
    · refine ⟨(14,y),by g85t,by g85t,?_⟩
      intro p fits
      g85t
    · by_cases D : -8≤x-y ∧ x-y≤8
      · refine ⟨(5+max (x-y) 0,5+max (y-x) 0),by g85t,by g85t,?_⟩
        intro p fits
        g85t
      · by_cases S : -8≤x+y ∧ x+y≤8
        · refine ⟨(5+max (x+y) 0,min (x+y) 0-5),by g85t,by g85t,?_⟩
          intro p fits
          g85t
        · refine ⟨(14,5),by decide,by decide,?_⟩
          intro p fits
          g85t

def touchBad85 (q : P45) : Prop := q=(0,2) ∨ q=(1,2) ∨ q=(3,3) ∨ q=touchW85 ∨ q=touchB85
instance (q : P45) : Decidable (touchBad85 q) := by unfold touchBad85; infer_instance

def touchTake85 (q : P45) : Prop := KAdj touchB85 q ∧ ¬close57 q touchW85
instance (q : P45) : Decidable (touchTake85 q) := by unfold touchTake85; infer_instance

def touchTiles85 : List LateTile85 := [((0,3),[(0,3),(0,4),(1,3),(1,4)]),
  ((0,3),[(0,3),(0,4),(1,2),(1,4),(2,2),(2,3)]),
  ((0,4),[(-1,3),(-1,4),(0,2),(0,4),(1,2),(1,3)]),
  ((0,3),[(0,2),(0,3),(1,2),(1,4),(2,3),(2,4)]),
  ((2,2),[(2,1),(2,2),(3,1),(3,2)]),
  ((0,4),[(-1,2),(-1,3),(0,2),(0,4),(1,3),(1,4)]),
  ((1,4),[(1,3),(1,4),(2,3),(2,4)]),
  ((2,3),[(2,3),(2,4),(3,3),(3,4)]),
  ((2,2),[(2,2),(2,3),(3,2),(3,3)]),
  ((0,3),[(0,2),(0,3),(1,2),(1,3)]),
  ((2,2),[(2,1),(2,2),(3,1),(3,3),(4,2),(4,3)]),
  ((0,3),[(-2,2),(-2,3),(-1,2),(-1,4),(0,3),(0,4)]),
  ((0,3),[(-1,3),(-1,4),(0,3),(0,4)]),
  ((0,3),[(0,2),(0,3),(1,1),(1,3),(2,1),(2,2)]),
  ((2,2),[(1,1),(1,2),(2,0),(2,2),(3,0),(3,1)]),
  ((2,2),[(2,1),(2,2),(3,0),(3,2),(4,0),(4,1)])]

def touchBase85 (t : LateTile85) : Prop :=
  KAdj touchB85 t.1 ∧ ¬close57 t.1 touchW85 ∧ t.1∈t.2
instance (t : LateTile85) : Decidable (touchBase85 t) := by unfold touchBase85; infer_instance

def touchMenu85 (q : P45) : Bool :=
  decide (touchBad85 q ∨ touchTake85 q) || touchTiles85.any (fun t =>
    decide (touchBase85 t) &&
    (t.2.all (fun a => decide (fit85 4 a)) && reserveCheck69 q t.2))

structure TouchShape85 (q : P45) (t : LateTile85) : Prop where
  base : touchBase85 t
  fit : ∀ a∈t.2, fit85 4 a
  pane : Static61 q t.2

theorem touchFinite85 {q : P45} (fit : fit85 14 q) :
    (touchBad85 q ∨ touchTake85 q) ∨ ∃ t, TouchShape85 q t := by
  have m : (List.range 29).all (fun x => (List.range 29).all (fun y =>
      touchMenu85 ((x:ℤ)-14,(y:ℤ)-14)))=true := by decide
  let x := (q.1+14).toNat
  let y := (q.2+14).toNat
  have X : x<29 := by dsimp [x]; g85t
  have Y : y<29 := by dsimp [y]; g85t
  have eq : ((x:ℤ)-14,(y:ℤ)-14)=q := by dsimp [x,y];g85t
  have z := List.all_eq_true.mp (List.all_eq_true.mp m x (List.mem_range.mpr X)) y (List.mem_range.mpr Y)
  rw [eq] at z
  rcases Bool.or_eq_true_iff.mp z with bad|pick
  · exact Or.inl (of_decide_eq_true bad)
  · obtain ⟨t,_,valid⟩ := List.any_eq_true.mp pick
    have a := Bool.and_eq_true_iff.mp valid
    have b := Bool.and_eq_true_iff.mp a.2
    exact Or.inr ⟨t,of_decide_eq_true a.1,fun p hp => of_decide_eq_true (List.all_eq_true.mp b.1 p hp),
      reserveCertified69 b.2⟩

theorem touchAll85 {q : P45} (allowed : ¬touchBad85 q) :
    touchTake85 q ∨ ∃ t, TouchShape85 q t := by
  by_cases near : fit85 14 q
  · rcases touchFinite85 near with ⟨bad|take⟩|ok
    · exact (allowed bad).elim
    · exact Or.inl take
    · exact Or.inr ok
  · obtain ⟨r,inR,far,eq⟩ := touchProj85 near
    rcases touchFinite85 inR with ⟨bad|take⟩|⟨t,shape⟩
    · exact (far (by rcases bad with rfl|rfl|rfl|rfl|rfl <;> decide)).elim
    · exact (far (by have h := take.1; g85t)).elim
    · exact Or.inr ⟨t,shape.base,shape.fit,⟨fun p hp h=>shape.pane.1 p hp ((eq p (shape.fit p hp)).mp h),
        shape.pane.2⟩⟩

/-- For the old b1 Queen, the only three obstruction points of
the over-approximate menu lie on none of its true rays. -/
theorem touchMount85 {l k : ℕ} {Q : P45} (big : 9≤l)
    (mv : WMove (2*l+1) (loc72 l touchW85) (1,0) (loc72 l touchB85) (loc72 l touchW85) Q) :
    Mount68 (2*l+1) k (uf71 ((l:ℤ)-4)) (loc72 l touchW85) Q (loc72 l touchB85) := by
  have queen := mv.resolve_left (fun x=>x.2.2.1.1 rfl)
  let q := sub45 (diagC69 l) Q
  have eq : loc72 l q=Q := addSub61 _ _
  have allowed : ¬touchBad85 q := by
    intro bad
    have ray := queenDirection82 mv
    rw [←eq] at ray
    rcases bad with e|e|e|e|e
    · rw [e] at ray;g85t
    · rw [e] at ray;g85t
    · rw [e] at ray;g85t
    · exact queen.2.2.1 (eq.symm.trans (congrArg (loc72 l) e))
    · exact queen.2.2.2.1 (eq.symm.trans (congrArg (loc72 l) e))
  rcases touchAll85 allowed with take|⟨t,shape⟩
  · have h := take.1
    have no := take.2
    have move : KAdj (loc72 l touchB85) Q := by rw [←eq];g85t
    have sep : ¬close57 Q (loc72 l touchW85) := by rw [←eq];g85t
    exact ⟨Q,⟨queen.2.1,move,by g85t,fun h=>sep h.2,Or.inl rfl⟩,Or.inl rfl⟩
  · obtain ⟨hop,sep,mem⟩ := shape.base
    have coord := shape.fit t.1 mem
    have rep := replyLocal83 (l:=l) (w:=loc72 l touchW85) (by g85t : OnBoard (2*l+1) (loc72 l t.1))
      hop (by g85t) (shape.pane.1 _ mem)
    have fit (z : P45) (ok : z∈t.2) : floors45 (2*l+1) (uf71 ((l:ℤ)-4)) (loc72 l z) := by
      have p := shape.fit z ok
      intro a; cases a <;> g85t
    exact ⟨_,eq ▸ rep.1,Or.inr (eq ▸ keepTranslated71 (by intro a;g85t) shape.pane fit mem)⟩

#print axioms touchProj85
#print axioms touchAll85
#print axioms touchMount85
end OMA.S_oeis_a225551.SolLower85

