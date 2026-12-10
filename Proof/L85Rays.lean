import L85Gate

namespace OMA.S_oeis_a225551.SolLower85
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61
  SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower73 SolLower74 SolLower82 SolLower83 SolLower84
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 18000
set_option maxHeartbeats 24000000

def fit85 (r : ℤ) (p : P45) : Prop := -r≤p.1 ∧ p.1≤r ∧ -r≤p.2 ∧ p.2≤r
instance (r : ℤ) (p : P45) : Decidable (fit85 r p) := by unfold fit85; infer_instance

def along85 (q d : P45) (s : ℕ) : P45 := (q.1+(s:ℤ)*d.1,q.2+(s:ℤ)*d.2)

def earlyOld85 (i : ℕ) : P45 := if i<2 then (3,2) else (4,1)
def earlyB85 (i : ℕ) : P45 := if i=1 then (1,1) else if i=3 then (3,-1) else (2,0)
def earlyP85 (i : ℕ) : ℕ := if i<2 then 2 else 3

structure EarlyTile85 where
  d : ℤ
  c : ℤ
  h : ℤ
  f : P45
  g : P45
  R : List P45

def earlyBase85 (i : ℕ) (t : EarlyTile85) : Prop :=
  (2≤t.d ∧ t.d≤4) ∧ (1≤t.c ∧ t.c≤5) ∧ (2≤t.h ∧ t.h≤6) ∧
  6≤2*t.d-t.c+2*(earlyP85 i:ℤ) ∧ 6≤2*t.d-t.h+2*(earlyP85 i:ℤ) ∧
  KAdj (earlyB85 i) t.f ∧ KAdj t.f t.g ∧ fit85 6 t.f ∧ fit85 6 t.g ∧
  t.d≤t.f.1+t.f.2 ∧ t.d≤t.g.1+t.g.2 ∧ Cap38 t.c t.f ∧ Cap38 t.c t.g ∧
  (t.f∈t.R ∨ t.g∈t.R)
instance (i : ℕ) (t : EarlyTile85) : Decidable (earlyBase85 i t) := by
  unfold earlyBase85 Cap38
  infer_instance

def earlyTiles85 (i : ℕ) : List EarlyTile85 :=
  match i with
  | 0 => [⟨2,2,2,(1,1),(0,2),[(1,1),(0,1),(0,2),(1,2)]⟩,
      ⟨2,2,2,(1,1),(2,0),[(1,1),(1,0),(2,0),(2,1)]⟩,
      ⟨3,3,4,(3,0),(3,1),[(3,0),(3,1),(4,0),(4,1)]⟩,
      ⟨3,4,4,(3,0),(4,-1),[(4,-1),(3,-2),(3,-1),(4,-2)]⟩,
      ⟨3,4,4,(3,1),(4,0),[(3,1),(2,-1),(2,0),(3,-1),(4,0),(4,1)]⟩,
      ⟨2,2,2,(1,1),(2,0),[(1,1),(0,-1),(0,0),(1,-1),(2,0),(2,1)]⟩,
      ⟨2,2,2,(2,1),(1,2),[(2,1),(0,1),(0,2),(1,0),(1,2),(2,0)]⟩,
      ⟨2,2,2,(1,1),(2,1),[(1,1),(0,0),(0,1),(1,0)]⟩]
  | 1 => [⟨2,2,2,(0,2),(1,1),[(0,2),(0,1),(1,1),(1,2)]⟩,
      ⟨2,2,2,(2,0),(1,1),[(2,0),(1,0),(1,1),(2,1)]⟩,
      ⟨3,3,4,(1,2),(1,3),[(1,2),(1,3),(2,2),(2,4),(3,3),(3,4)]⟩,
      ⟨2,2,2,(2,0),(1,1),[(2,0),(0,-1),(0,0),(1,-1),(1,1),(2,1)]⟩,
      ⟨2,2,2,(0,2),(1,1),[(0,2),(-1,1),(-1,2),(0,0),(1,0),(1,1)]⟩,
      ⟨3,2,4,(2,1),(2,2),[(2,1),(2,2),(3,1),(3,3),(4,2),(4,3)]⟩,
      ⟨3,3,4,(1,2),(0,3),[(1,2),(0,2),(0,3),(1,4),(2,3),(2,4)]⟩,
      ⟨2,2,2,(0,2),(1,1),[(0,2),(-1,1),(-1,2),(0,1)]⟩,
      ⟨2,2,2,(1,2),(2,1),[(1,2),(0,0),(0,1),(1,0),(2,1),(2,2)]⟩,
      ⟨2,2,2,(0,2),(1,2),[(0,2),(0,1),(1,0),(1,2),(2,0),(2,1)]⟩,
      ⟨2,2,2,(2,1),(1,1),[(1,1),(0,0),(0,1),(1,0)]⟩]
  | 2 => [⟨2,2,4,(1,1),(1,2),[(1,1),(1,2),(2,1),(2,2)]⟩,
      ⟨2,3,4,(3,-1),(2,0),[(3,-1),(2,-1),(2,0),(3,0)]⟩,
      ⟨2,2,4,(1,1),(0,2),[(1,1),(-1,1),(-1,2),(0,0),(0,2),(1,0)]⟩,
      ⟨2,2,4,(2,1),(2,0),[(2,1),(2,2),(3,1),(3,3),(4,2),(4,3)]⟩,
      ⟨2,3,4,(3,-1),(2,0),[(3,-1),(3,0),(4,-1),(4,0)]⟩,
      ⟨2,2,4,(1,1),(2,0),[(1,1),(0,0),(0,1),(1,-1),(2,-1),(2,0)]⟩,
      ⟨2,2,4,(1,1),(0,2),[(1,1),(1,2),(2,1),(2,3),(3,2),(3,3)]⟩,
      ⟨2,2,4,(2,1),(1,2),[(2,1),(2,2),(3,1),(3,2)]⟩,
      ⟨2,2,4,(1,1),(2,1),[(1,1),(1,0),(2,-1),(2,1),(3,-1),(3,0)]⟩,
      ⟨2,3,4,(3,0),(2,0),[(3,0),(2,-1),(2,0),(3,-2),(4,-2),(4,-1)]⟩,
      ⟨2,2,4,(1,1),(2,0),[(1,1),(1,0),(2,0),(2,1)]⟩]
  | 3 => [⟨2,3,4,(2,0),(3,-1),[(2,0),(2,-1),(3,-1),(3,0)]⟩,
      ⟨2,2,4,(2,0),(2,1),[(2,0),(2,1),(3,-1),(3,1),(4,-1),(4,0)]⟩,
      ⟨3,5,6,(4,-1),(5,-2),[(4,-1),(4,-2),(5,-2),(5,0),(6,-1),(6,0)]⟩,
      ⟨2,4,4,(4,-2),(3,-1),[(4,-2),(3,-3),(3,-2),(4,-3)]⟩,
      ⟨2,2,4,(2,0),(2,1),[(2,0),(2,1),(3,0),(3,1)]⟩,
      ⟨2,4,4,(3,0),(4,-1),[(3,0),(2,-2),(2,-1),(3,-2),(4,-1),(4,0)]⟩,
      ⟨2,2,4,(2,0),(1,1),[(2,0),(0,0),(0,1),(1,-1),(1,1),(2,-1)]⟩,
      ⟨2,3,4,(3,0),(2,1),[(3,0),(1,0),(1,1),(2,-1),(2,1),(3,-1)]⟩,
      ⟨2,4,4,(4,-2),(3,-1),[(4,-2),(2,-2),(2,-1),(3,-3),(3,-1),(4,-3)]⟩,
      ⟨2,3,4,(2,0),(3,0),[(2,0),(2,-1),(3,-2),(3,0),(4,-2),(4,-1)]⟩]
  | _ => []

def earlyHit85 (i : ℕ) (q : P45) : Prop :=
  q=earlyB85 i ∨ KAdj (earlyB85 i) q ∨ (i=0 ∧ q=(4,1))
instance (i : ℕ) (q : P45) : Decidable (earlyHit85 i q) := by unfold earlyHit85; infer_instance

instance (q a b : P45) : Decidable (safePair82 q a b) := by unfold safePair82; infer_instance

def earlyMenu85 (i : ℕ) (q : P45) : Bool :=
  decide (earlyHit85 i q) || (earlyTiles85 i).any (fun t =>
    decide (earlyBase85 i t ∧ safePair82 q t.f t.g) &&
    (t.R.all (fun a => decide (fit85 t.h a)) && reserveCheck69 q t.R))

structure EarlyShape85 (i : ℕ) (q : P45) (t : EarlyTile85) : Prop where
  base : earlyBase85 i t
  off : safePair82 q t.f t.g
  fit : ∀ a∈t.R, fit85 t.h a
  pane : Static61 q t.R

theorem earlySound85 {i : ℕ} {q : P45} (y : earlyMenu85 i q=true) :
    earlyHit85 i q ∨ ∃ t, EarlyShape85 i q t := by
  rcases Bool.or_eq_true_iff.mp y with hit|pick
  · exact Or.inl (of_decide_eq_true hit)
  · obtain ⟨t,_,ok⟩ := List.any_eq_true.mp pick
    have eqs := Bool.and_eq_true_iff.mp ok
    have a : earlyBase85 i t ∧ safePair82 q t.f t.g := of_decide_eq_true eqs.1
    have second := Bool.and_eq_true_iff.mp eqs.2
    exact Or.inr ⟨t,a.1,a.2,(fun u hu=>of_decide_eq_true (List.all_eq_true.mp second.1 u hu)),
      reserveCertified69 second.2⟩

def lateOld85 (i : ℕ) : P45 := if i<2 then (3,2) else (4,1)
def lateB85 (i : ℕ) : P45 := if i=0 then (1,1) else if i=1 then (0,1) else (3,-1)
def lateH85 (i : ℕ) : ℤ := if i<2 then 2 else 4
def lateW85 (x : ℤ) : P45 := (x,-2-x)
def clamp85 (x : ℤ) : ℤ := max (-7) (min 7 x)
def ws85 (i : ℕ) : List ℤ := if i=2 then [1] else [-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7]

abbrev LateTile85 := P45 × List P45

def lateTiles85 (i : ℕ) : List LateTile85 :=
  match i with
  | 0 => [((2,0),[(0,0),(0,1),(1,-1),(1,1),(2,-1),(2,0)]),
      ((1,0),[(1,0),(1,1),(2,0),(2,1)]),
      ((0,1),[(-1,0),(-1,1),(0,0),(0,1)]),
      ((0,1),[(-1,1),(-1,2),(0,1),(0,2)]),
      ((2,0),[(0,-1),(0,0),(1,-1),(1,1),(2,0),(2,1)]),
      ((1,0),[(0,-1),(0,0),(1,-1),(1,0)]),
      ((1,0),[(0,-1),(0,0),(1,-2),(1,0),(2,-2),(2,-1)])]
  | 1 => [((0,0),[(0,0),(0,1),(1,-1),(1,1),(2,-1),(2,0)]),
      ((-1,2),[(-2,1),(-2,2),(-1,1),(-1,2)]),
      ((1,0),[(1,0),(1,1),(2,0),(2,1)]),
      ((-1,0),[(-1,-1),(-1,0),(0,-1),(0,0)]),
      ((1,0),[(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0)]),
      ((0,0),[(-1,-1),(-1,0),(0,-2),(0,0),(1,-2),(1,-1)]),
      ((1,0),[(0,-1),(0,0),(1,-2),(1,0),(2,-2),(2,-1)]),
      ((0,2),[(-1,0),(-1,1),(0,0),(0,2),(1,1),(1,2)]),
      ((1,0),[(0,-1),(0,0),(1,-1),(1,0)]),
      ((0,2),[(0,1),(0,2),(1,1),(1,2)]),
      ((-1,1),[(-2,-1),(-2,0),(-1,-1),(-1,1),(0,0),(0,1)]),
      ((0,0),[(-1,0),(-1,1),(0,0),(0,1)])]
  | 2 => [((3,-2),[(2,-3),(2,-2),(3,-3),(3,-2)]),
      ((2,-1),[(2,-1),(2,0),(3,-1),(3,0)]),
      ((3,-2),[(3,-3),(3,-2),(4,-3),(4,-2)]),
      ((2,0),[(2,0),(2,1),(3,-1),(3,1),(4,-1),(4,0)]),
      ((2,0),[(1,-2),(1,-1),(2,-2),(2,0),(3,-1),(3,0)]),
      ((2,-1),[(1,-2),(1,-1),(2,-2),(2,-1)]),
      ((2,-1),[(0,-1),(0,0),(1,-2),(1,0),(2,-2),(2,-1)])]
  | _ => []

def lateSpecial85 (i : ℕ) (q : P45) (x : ℤ) : Prop :=
  (i<2 ∧ q=(0,-1)) ∨ (i=1 ∧ x= -1 ∧ q=(2,1))
instance (i : ℕ) (q : P45) (x : ℤ) : Decidable (lateSpecial85 i q x) := by
  unfold lateSpecial85; infer_instance

def lateHit85 (i : ℕ) (q : P45) (x : ℤ) : Prop :=
  q=lateB85 i ∨ (KAdj (lateB85 i) q ∧ ¬close57 q (lateW85 x)) ∨ lateSpecial85 i q x
instance (i : ℕ) (q : P45) (x : ℤ) : Decidable (lateHit85 i q x) := by unfold lateHit85; infer_instance

def lateBase85 (i : ℕ) (x : ℤ) (t : LateTile85) : Prop :=
  KAdj (lateB85 i) t.1 ∧ ¬close57 t.1 (lateW85 x) ∧ t.1∈t.2
instance (i : ℕ) (x : ℤ) (t : LateTile85) : Decidable (lateBase85 i x t) := by unfold lateBase85; infer_instance

def lateMenu85 (i : ℕ) (q : P45) (x : ℤ) : Bool :=
  decide (lateHit85 i q x) || (lateTiles85 i).any (fun t =>
    decide (lateBase85 i x t) &&
    (t.2.all (fun a => decide (fit85 (lateH85 i) a)) && reserveCheck69 q t.2))

structure LateShape85 (i : ℕ) (q : P45) (x : ℤ) (t : LateTile85) : Prop where
  base : lateBase85 i x t
  fit : ∀ a∈t.2, fit85 (lateH85 i) a
  pane : Static61 q t.2

theorem lateSound85 {i : ℕ} {q : P45} {x : ℤ} (y : lateMenu85 i q x=true) :
    lateHit85 i q x ∨ ∃ t, LateShape85 i q x t := by
  rcases Bool.or_eq_true_iff.mp y with hit|pick
  · exact Or.inl (of_decide_eq_true hit)
  · obtain ⟨t,_,ok⟩ := List.any_eq_true.mp pick
    have eqs := Bool.and_eq_true_iff.mp ok
    have second := Bool.and_eq_true_iff.mp eqs.2
    exact Or.inr ⟨t,of_decide_eq_true eqs.1,(fun u hu=>of_decide_eq_true (List.all_eq_true.mp second.1 u hu)),
      reserveCertified69 second.2⟩

local macro "g85r" : tactic =>
  `(tactic| (simp [fit85,along85,earlyB85,earlyOld85,lateB85,lateOld85,earlyP85,lateH85,
    lateW85,clamp85,DefenseLine,Prod.ext_iff,KAdj,close57,abs_le] at * <;> omega))

theorem longLines85 {q0 d p : P45} {s : ℕ} (old : q0=(3,2) ∨ q0=(4,1)) (hd : d∈dirs)
    (h : 19≤s) (fit : fit85 6 p) :
    DefenseLine (along85 q0 d s) p ↔ DefenseLine (along85 q0 d 19) p := by
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases old with rfl|rfl <;> rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> g85r

theorem longReject85 {q0 d p : P45} {s : ℕ} (old : q0=(3,2) ∨ q0=(4,1)) (hd : d∈dirs)
    (h : 19≤s) (fit : fit85 6 p) :
    along85 q0 d s≠p ∧ ¬KAdj p (along85 q0 d s) := by
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases old with rfl|rfl <;> rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> g85r

theorem earlySmall85 {i s : ℕ} {d : P45} (mi : i<4) (step : d∈dirs) (lo : 1≤s) (hi : s≤19) :
    earlyHit85 i (along85 (earlyOld85 i) d s) ∨ ∃ t, EarlyShape85 i (along85 (earlyOld85 i) d s) t := by
  have finite : [0,1,2,3].all (fun i => dirs.all (fun d => (List.range 19).all (fun z =>
      earlyMenu85 i (along85 (earlyOld85 i) d (z+1)))))=true := by decide
  have im : i∈([0,1,2,3]:List ℕ) := by simp;omega
  have word := List.all_eq_true.mp (List.all_eq_true.mp finite i im) d step
  have a := List.all_eq_true.mp word (s-1) (List.mem_range.mpr (by omega))
  rw [show s-1+1=s by omega] at a
  exact earlySound85 a

theorem anyEarly85 {i s : ℕ} {d : P45} (mi : i<4) (step : d∈dirs) (lo : 1≤s) :
    earlyHit85 i (along85 (earlyOld85 i) d s) ∨ ∃ t, EarlyShape85 i (along85 (earlyOld85 i) d s) t := by
  by_cases close : s≤19
  · exact earlySmall85 mi step lo close
  have old : earlyOld85 i=(3,2) ∨ earlyOld85 i=(4,1) := by
    by_cases x : i<2 <;> simp [earlyOld85,x]
  have fit : fit85 6 (earlyB85 i) := by
    unfold earlyB85
    split <;> (try split) <;> decide
  have no : ¬earlyHit85 i (along85 (earlyOld85 i) d 19) := by
    rintro (h|h|⟨_,h⟩)
    · exact (longReject85 old step (by decide) fit).1 h
    · exact (longReject85 old step (by decide) fit).2 h
    · exact (longReject85 old step (by decide) (by decide : fit85 6 (4,1))).1 h
  obtain u|⟨t,a⟩ := earlySmall85 mi step (s:=19) (by decide) (by decide)
  · exact (no u).elim
  · right
    obtain ⟨a1,a2,a3,a4,a5,a6,a7,fitF,fitG,_⟩ := a.base
    refine ⟨t,a.base,⟨?_,?_⟩,a.fit,⟨?_,a.pane.2⟩⟩
    · exact fun h=>a.off.1 ((longLines85 old step (by omega) fitF).mp h)
    · exact fun h=>a.off.2 ((longLines85 old step (by omega) fitG).mp h)
    · intro p mem ray
      have f := a.fit p mem
      have range : fit85 6 p := by
        obtain ⟨_,z⟩ := a3
        g85r
      exact a.pane.1 p mem ((longLines85 old step (by omega) range).mp ray)

def lateCheck85 (i : ℕ) : Bool :=
  dirs.all (fun d => (List.range 19).all (fun z =>
    (ws85 i).all (fun x => lateMenu85 i (along85 (lateOld85 i) d (z+1)) x)))

theorem lateSmall85 {i s : ℕ} {d : P45} {x : ℤ} (mi : i<3) (ix : x∈ws85 i)
    (step : d∈dirs) (lo : 1≤s) (hi : s≤19) :
    lateHit85 i (along85 (lateOld85 i) d s) x ∨ ∃ t, LateShape85 i (along85 (lateOld85 i) d s) x t := by
  have finite (i : ℕ) (small : i<3) : lateCheck85 i=true := by
    have eq : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases eq with rfl|rfl|rfl <;> decide
  have word := List.all_eq_true.mp (finite i mi) d step
  have a := List.all_eq_true.mp word (s-1) (List.mem_range.mpr (by omega))
  rw [show s-1+1=s by omega] at a
  exact lateSound85 (List.all_eq_true.mp a x ix)

theorem anyLate85 {i s : ℕ} {d : P45} {x : ℤ} (mi : i<3) (ix : x∈ws85 i) (step : d∈dirs) (lo : 1≤s) :
    lateHit85 i (along85 (lateOld85 i) d s) x ∨ ∃ t, LateShape85 i (along85 (lateOld85 i) d s) x t := by
  by_cases close : s≤19
  · exact lateSmall85 mi ix step lo close
  have old : lateOld85 i=(3,2) ∨ lateOld85 i=(4,1) := by
    by_cases z : i<2 <;> simp [lateOld85,z]
  have fit : fit85 6 (lateB85 i) := by
    unfold lateB85
    split <;> (try split) <;> decide
  have no : ¬lateHit85 i (along85 (lateOld85 i) d 19) x := by
    rintro (h|⟨h,_⟩|⟨_,h⟩|⟨_,_,h⟩)
    · exact (longReject85 old step (by decide) fit).1 h
    · exact (longReject85 old step (by decide) fit).2 h
    · exact (longReject85 old step (by decide) (by decide : fit85 6 (0,-1))).1 h
    · exact (longReject85 old step (by decide) (by decide : fit85 6 (2,1))).1 h
  obtain u|⟨t,a⟩ := lateSmall85 mi ix step (s:=19) (by decide) (by decide)
  · exact (no u).elim
  · right
    refine ⟨t,a.base,a.fit,⟨?_,a.pane.2⟩⟩
    intro p mem ray
    have f := a.fit p mem
    have range : fit85 6 p := by
      by_cases h : i<2 <;> simp [lateH85,h] at f <;> g85r
    exact a.pane.1 p mem ((longLines85 old step (by omega) range).mp ray)

theorem clampClose85 {p : P45} {x : ℤ} (fit : fit85 4 p) :
    close57 p (lateW85 x) ↔ close57 p (lateW85 (clamp85 x)) := by
  by_cases lo : x≤ -7
  · have eq : clamp85 x= -7 := by dsimp [clamp85];omega
    rw [eq]
    g85r
  · by_cases hi : 7≤x
    · have eq : clamp85 x=7 := by dsimp [clamp85];omega
      rw [eq]
      g85r
    · have eq : clamp85 x=x := by dsimp [clamp85];omega
      rw [eq]

#print axioms anyEarly85
#print axioms anyLate85
#print axioms clampClose85
end OMA.S_oeis_a225551.SolLower85

