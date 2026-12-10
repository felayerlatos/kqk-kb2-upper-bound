import JointLower

namespace OMA.S_oeis_a225551.RefugeBridge.ContactRefuge
open private farQueen planReply mkReply shiftAdj shiftFar shiftFree stepOf grid gridMem from JointLower
set_option linter.unusedSimpArgs false

-- Offsets with respect to the black square at the last queen relocation.
private abbrev Small (p : Pt) := -3 ≤ p.1 ∧ p.1 ≤ 3 ∧ -3 ≤ p.2 ∧ p.2 ≤ 3
private abbrev axes : List Pt := [(-1,0),(1,0),(0,-1),(0,1)]
private abbrev dot (d p : Pt) := d.1*p.1 + d.2*p.2
private def catalog : List (Pt × List Pt) := [
  ((-2,-2), [(-1,0),(-1,1),(-1,2),(-1,3),(0,-1),(0,1),(0,2),(0,3),(1,-1),(1,0),(1,2),(1,3),(2,-1),(2,0),(2,1),(2,3),(3,-1),(3,0),(3,1),(3,2)]),
  ((-2,-1), [(-1,1),(-1,2),(-1,3),(0,0),(0,2),(0,3),(1,-3),(1,-2),(1,0),(1,1),(1,3),(2,-3),(2,-2),(2,0),(2,1),(2,2),(3,-3),(3,-2),(3,0),(3,1),(3,2)]),
  ((-2,0), [(-1,-3),(-1,-2),(-1,2),(-1,3),(0,-3),(0,-1),(0,1),(0,3),(1,-2),(1,-1),(1,1),(1,2),(2,-3),(2,-2),(2,-1),(2,1),(2,2),(2,3),(3,-3),(3,-2),(3,-1),(3,1),(3,2),(3,3)]),
  ((-2,1), [(-1,-3),(-1,-2),(-1,-1),(0,-3),(0,-2),(0,0),(1,-3),(1,-1),(1,0),(1,2),(1,3),(2,-2),(2,-1),(2,0),(2,2),(2,3),(3,-2),(3,-1),(3,0),(3,2),(3,3)]),
  ((-2,2), [(-1,-3),(-1,-2),(-1,-1),(-1,0),(0,-3),(0,-2),(0,-1),(0,1),(1,-3),(1,-2),(1,0),(1,1),(2,-3),(2,-1),(2,0),(2,1),(3,-2),(3,-1),(3,0),(3,1)]),
  ((-1,-2), [(-3,1),(-3,2),(-3,3),(-2,1),(-2,2),(-2,3),(0,0),(0,1),(0,2),(0,3),(1,-1),(1,1),(1,2),(1,3),(2,-1),(2,0),(2,2),(2,3),(3,-1),(3,0),(3,1)]),
  ((-1,-1), [(-3,2),(-3,3),(-2,2),(-2,3),(0,1),(0,2),(0,3),(1,0),(1,2),(1,3),(2,-3),(2,-2),(2,0),(2,1),(2,3),(3,-3),(3,-2),(3,0),(3,1),(3,2)]),
  ((-1,0), [(0,-3),(0,-2),(0,2),(0,3),(1,-3),(1,-1),(1,1),(1,3),(2,-2),(2,-1),(2,1),(2,2),(3,-2),(3,-1),(3,1),(3,2)]),
  ((-1,1), [(-3,-3),(-3,-2),(-2,-3),(-2,-2),(0,-3),(0,-2),(0,-1),(1,-3),(1,-2),(1,0),(2,-3),(2,-1),(2,0),(2,2),(2,3),(3,-2),(3,-1),(3,0),(3,2),(3,3)]),
  ((-1,2), [(-3,-3),(-3,-2),(-3,-1),(-2,-3),(-2,-2),(-2,-1),(0,-3),(0,-2),(0,-1),(0,0),(1,-3),(1,-2),(1,-1),(1,1),(2,-3),(2,-2),(2,0),(2,1),(3,-1),(3,0),(3,1)]),
  ((0,-2), [(-3,-1),(-3,0),(-3,2),(-3,3),(-2,-1),(-2,1),(-2,2),(-2,3),(-1,0),(-1,1),(-1,2),(-1,3),(1,0),(1,1),(1,2),(1,3),(2,-1),(2,1),(2,2),(2,3),(3,-1),(3,0),(3,2),(3,3)]),
  ((0,-1), [(-3,0),(-3,1),(-2,0),(-2,2),(-2,3),(-1,1),(-1,2),(-1,3),(1,1),(1,2),(1,3),(2,0),(2,2),(2,3),(3,0),(3,1)]),
  ((0,1), [(-3,-1),(-3,0),(-2,-3),(-2,-2),(-2,0),(-1,-3),(-1,-2),(-1,-1),(1,-3),(1,-2),(1,-1),(2,-3),(2,-2),(2,0),(3,-1),(3,0)]),
  ((0,2), [(-3,-3),(-3,-2),(-3,0),(-3,1),(-2,-3),(-2,-2),(-2,-1),(-2,1),(-1,-3),(-1,-2),(-1,-1),(-1,0),(1,-3),(1,-2),(1,-1),(1,0),(2,-3),(2,-2),(2,-1),(2,1),(3,-3),(3,-2),(3,0),(3,1)]),
  ((1,-2), [(-3,-1),(-3,0),(-3,1),(-2,-1),(-2,0),(-2,2),(-2,3),(-1,-1),(-1,1),(-1,2),(-1,3),(0,0),(0,1),(0,2),(0,3),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3)]),
  ((1,-1), [(-3,-3),(-3,-2),(-3,0),(-3,1),(-3,2),(-2,-3),(-2,-2),(-2,0),(-2,1),(-2,3),(-1,0),(-1,2),(-1,3),(0,1),(0,2),(0,3),(2,2),(2,3),(3,2),(3,3)]),
  ((1,0), [(-3,-2),(-3,-1),(-3,1),(-3,2),(-2,-2),(-2,-1),(-2,1),(-2,2),(-1,-3),(-1,-1),(-1,1),(-1,3),(0,-3),(0,-2),(0,2),(0,3)]),
  ((1,1), [(-3,-2),(-3,-1),(-3,0),(-3,2),(-3,3),(-2,-3),(-2,-1),(-2,0),(-2,2),(-2,3),(-1,-3),(-1,-2),(-1,0),(0,-3),(0,-2),(0,-1),(2,-3),(2,-2),(3,-3),(3,-2)]),
  ((1,2), [(-3,-1),(-3,0),(-3,1),(-2,-3),(-2,-2),(-2,0),(-2,1),(-1,-3),(-1,-2),(-1,-1),(-1,1),(0,-3),(0,-2),(0,-1),(0,0),(2,-3),(2,-2),(2,-1),(3,-3),(3,-2),(3,-1)]),
  ((2,-2), [(-3,-1),(-3,0),(-3,1),(-3,2),(-2,-1),(-2,0),(-2,1),(-2,3),(-1,-1),(-1,0),(-1,2),(-1,3),(0,-1),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3)]),
  ((2,-1), [(-3,-3),(-3,-2),(-3,0),(-3,1),(-3,2),(-2,-3),(-2,-2),(-2,0),(-2,1),(-2,2),(-1,-3),(-1,-2),(-1,0),(-1,1),(-1,3),(0,0),(0,2),(0,3),(1,1),(1,2),(1,3)]),
  ((2,0), [(-3,-3),(-3,-2),(-3,-1),(-3,1),(-3,2),(-3,3),(-2,-3),(-2,-2),(-2,-1),(-2,1),(-2,2),(-2,3),(-1,-2),(-1,-1),(-1,1),(-1,2),(0,-3),(0,-1),(0,1),(0,3),(1,-3),(1,-2),(1,2),(1,3)]),
  ((2,1), [(-3,-2),(-3,-1),(-3,0),(-3,2),(-3,3),(-2,-2),(-2,-1),(-2,0),(-2,2),(-2,3),(-1,-3),(-1,-1),(-1,0),(-1,2),(-1,3),(0,-3),(0,-2),(0,0),(1,-3),(1,-2),(1,-1)]),
  ((2,2), [(-3,-2),(-3,-1),(-3,0),(-3,1),(-2,-3),(-2,-1),(-2,0),(-2,1),(-1,-3),(-1,-2),(-1,0),(-1,1),(0,-3),(0,-2),(0,-1),(0,1),(1,-3),(1,-2),(1,-1),(1,0)])]

private def checked (q : Pt) (ss : List Pt) := ss.all fun p =>
  decide (Small p ∧ Free q p) && axes.all fun d => moves.any fun a =>
    decide (plus p a ∈ ss ∧ 0 ≤ dot d a)

private def entry (q w : Pt) (ss : List Pt) :=
  decide (q ∈ moves ∧ Apart w q) || moves.any fun a => decide (a ∈ ss ∧ Apart w a)

private def verified (q : Pt) (ss : List Pt) :=
  checked q ss && grid.all fun w => !(decide (Apart w (0,0))) || entry q w ss

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem certificate : grid.all (fun q => decide (q=(0,0)) ||
    catalog.any (fun row => decide (row.1=q) && verified q row.2)) = true := by decide +kernel

private theorem direction (w b : Pt) (gap : Apart w b) :
    ∃ d ∈ axes, ∀ a ∈ moves, 0 ≤ dot d a → Apart w (plus b a) := by
  rcases gap with h|h|h|h
  · exact ⟨(1,0),by decide,by intro a _ ha;simp [dot,plus,Apart] at *;omega⟩
  · exact ⟨(-1,0),by decide,by intro a _ ha;simp [dot,plus,Apart] at *;omega⟩
  · exact ⟨(0,1),by decide,by intro a _ ha;simp [dot,plus,Apart] at *;omega⟩
  · exact ⟨(0,-1),by decide,by intro a _ ha;simp [dot,plus,Apart] at *;omega⟩

/-- Every physical edge coordinate is protected relative to the previous black
anchor. At elapsed reply i the allowed displacement is min(3,i). -/
def Within (o : Pt) (i : ℕ) (b : Pt) : Prop :=
  let d : ℤ := min 3 (i:ℤ)
  o.1-d ≤ b.1 ∧ b.1 ≤ o.1+d ∧ o.2-d ≤ b.2 ∧ b.2 ≤ o.2+d

def Track (n : ℕ) (o q : Pt) : ℕ → ℕ → Pt → Pt → Prop
  | 0,i,_,b => Within o i b
  | r+1,i,w,b => Within o i b ∧ ∀ u, KAdj w u → u≠q → Apart u b →
      ∃ f, BMove n u q b f ∧ (f=q ∨ Track n o q r (i+1) u f)

private theorem trackHold {n : ℕ} {m : ℤ} {o q : Pt} (deep : Edge n (m+3) o)
    (r i : ℕ) (w b : Pt) (p : Track n o q r i w b) : Hold n m q r w b := by
  have margin (f : Pt) (l : ℕ) (h : Within o l f) : Edge n m f := by
    simp [Within,Edge] at *;omega
  induction r generalizing w b i with
  | zero => exact margin b i p
  | succ r ih =>
    obtain ⟨h,follow⟩:=p
    refine ⟨margin b i h,?_⟩
    intro u adj ne gap
    obtain ⟨f,bm,cap|safe⟩:=follow u adj ne gap
    · exact ⟨f,bm,Or.inl cap⟩
    · exact ⟨f,bm,Or.inr (ih _ _ _ safe)⟩

private theorem protect {n : ℕ} {o q : Pt} {ss : List Pt} {m : ℤ}
    (safe : checked q ss=true) (deep : Edge n (m+3) o) (pos : 0 ≤ m) :
    ∀ (r i : ℕ) (p w : Pt), p∈ss → Within o i (plus o p) → Track n o (plus o q) r i w (plus o p) := by
  have atPoint (p : Pt) (hp : p∈ss) := List.all_eq_true.mp safe p hp
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true] at atPoint
  have depth (p : Pt) (hp : p∈ss) : Edge n m (plus o p) := by
    have h:=(atPoint p hp).1.1
    simp [Small,Edge,plus] at *;omega
  intro r
  induction r with
  | zero => intro i p w hp live;exact live
  | succ r ih =>
    intro i p w hp live
    refine ⟨live,?_⟩
    intro u _ _ gap
    obtain ⟨d,hd,good⟩:=direction u (plus o p) gap
    obtain ⟨a,ha,mem,sign⟩:=(atPoint p hp).2 d hd
    have eqn : plus (plus o p) a=plus o (plus p a) := by simp [plus,add_assoc]
    have edge:=depth (plus p a) mem
    have far:=good a ha sign
    rw [eqn] at far
    have adj:=shiftAdj (plus o p) ha
    rw [eqn] at adj
    have small:=(atPoint (plus p a) mem).1.1
    have step:=stepOf ha
    have next : Within o (i+1) (plus o (plus p a)) := by
      simp [Within,Small,plus] at small live ⊢;omega
    exact ⟨_,mkReply (by unfold OnBoard;unfold Edge at edge;omega) adj far
      (Or.inr (shiftFree o (atPoint (plus p a) mem).1.2)),Or.inr (ih _ _ u mem next)⟩

private abbrev clip (w : Pt) : Pt := (max (-2) (min 2 w.1),max (-2) (min 2 w.2))
private theorem unclip {w a : Pt} (ha : a∈moves) (h : Apart (clip w) a) : Apart w a := by
  have inc:=stepOf ha
  simp [Apart,clip] at *;omega

private theorem nearReply {n : ℕ} {m : ℤ} (o q w : Pt) (r : ℕ)
    (small : q∈grid) (ne : q≠(0,0)) (gap : Apart w (0,0))
    (pos : 0 ≤ m) (deep : Edge n (m+3) o) :
    ∃ f, BMove n (plus o w) (plus o q) o f ∧
      (f=plus o q ∨ Track n o (plus o q) r 1 (plus o w) f) := by
  have hc:=List.all_eq_true.mp certificate q small
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,Bool.and_eq_true] at hc
  obtain ⟨row,_,_,v⟩:=hc.resolve_left ne
  unfold verified at v
  simp only [Bool.and_eq_true] at v
  obtain ⟨ok,es⟩:=v
  have hw : Apart (clip w) (0,0) := by simp [clip,Apart] at *;omega
  have ent:=List.all_eq_true.mp es (clip w) (gridMem (by simp [clip]))
  simp only [hw,decide_true,Bool.not_true,Bool.false_or,entry,Bool.or_eq_true,
    List.any_eq_true,decide_eq_true_eq] at ent
  have on (a : Pt) (ha : a∈moves) : OnBoard n (plus o a) := by
    have st:=stepOf ha;simp [Edge,OnBoard,plus] at *;omega
  rcases ent with ⟨ha,dist⟩|⟨a,ha,mem,dist⟩
  · exact ⟨_,mkReply (on q ha) (shiftAdj o ha) (shiftFar o (unclip ha dist)) (Or.inl rfl),Or.inl rfl⟩
  · have h:=List.all_eq_true.mp ok a mem
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have f:=h.1.2
    have st:=stepOf ha
    exact ⟨_,mkReply (on a ha) (shiftAdj o ha) (shiftFar o (unclip ha dist)) (Or.inr (shiftFree o f)),
      Or.inr (protect ok deep pos r 1 a _ mem (by simp [Within,plus];omega))⟩

theorem closeResetTrack {n : ℕ} {w q b : Pt} (r : ℕ)
    (deep : Edge n 3 b) (ne : q≠b) (gap : Apart w b)
    (close : -2 ≤ q.1-b.1 ∧ q.1-b.1 ≤ 2 ∧ -2 ≤ q.2-b.2 ∧ q.2-b.2 ≤ 2) :
    ∃ f, BMove n w q b f ∧ (f=q ∨ Track n b q r 1 w f) := by
  have ans:=nearReply (m:=0) b (sub q b) (sub w b) r (gridMem close)
    (by simp [sub,Prod.ext_iff] at *;omega) (by simp [sub,Apart] at *;omega) (by decide) deep
  simpa [plus,sub] using ans
#print axioms closeResetTrack

/-- The next queen relocation restarts at the actual black square. The ensuing
king-only interval can be arbitrarily long; all four edge margins lose at most three. -/
theorem resetThree {n : ℕ} {m : ℤ} {w q b : Pt} (r : ℕ) (pos : 0 ≤ m)
    (deep : Edge n (m+3) b) (ne : q≠b) (gap : Apart w b) :
    ∃ f, BMove n w q b f ∧ (f=q ∨ Hold n m q r w f) := by
  let v:=sub q b
  let u:=sub w b
  have hv : v≠(0,0) := by simp [v,sub,Prod.ext_iff] at *;omega
  have hu : Apart u (0,0) := by simp [u,sub,Apart] at *;omega
  by_cases big : v.1 ≤ -3 ∨ 3 ≤ v.1 ∨ v.2 ≤ -3 ∨ 3 ≤ v.2
  · have p : Plan 0 v u := farQueen v.1 v.2 u hu big
    have ans:=planReply p (n:=n) m b r pos (by unfold Edge at *;omega)
    simpa [u,v,sub,plus] using ans
  · have small : -2 ≤ q.1-b.1 ∧ q.1-b.1 ≤ 2 ∧ -2 ≤ q.2-b.2 ∧ q.2-b.2 ≤ 2 := by
      simp [v,sub] at big;omega
    obtain ⟨f,bm,cap|safe⟩:=closeResetTrack (n:=n) (b:=b) r (by unfold Edge at *;omega) ne gap small
    · exact ⟨f,bm,Or.inl cap⟩
    · exact ⟨f,bm,Or.inr (trackHold deep _ _ _ _ safe)⟩
#print axioms resetThree
end OMA.S_oeis_a225551.RefugeBridge.ContactRefuge
