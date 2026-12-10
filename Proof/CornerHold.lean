import RefugeThree
namespace OMA.S_oeis_a225551.RefugeBridge.ContactRefuge
open private farQueen planReply mkReply shiftAdj shiftFar shiftFree stepOf grid gridMem from JointLower
open private Small checked verified entry direction dot axes clip unclip from RefugeThree
set_option linter.unusedSimpArgs false

/-- A signed quadrant selects two adjacent true edges. -/
def Trim (d p : Pt) := d.1*p.1 ≤ 2 ∧ d.2*p.2 ≤ 2
instance (d p : Pt) : Decidable (Trim d p) := inferInstanceAs (Decidable (_ ∧ _))
private abbrev flip (d p : Pt) : Pt := (d.1*p.1,d.2*p.2)
private def northeast : List (Pt × List Pt) := [
  ((-2,-2), [(-1,0),(-1,1),(-1,2),(0,-1),(0,1),(0,2),(1,-1),(1,0),(1,2),(2,-1),(2,0),(2,1)]),
  ((-2,-1), [(-1,1),(-1,2),(0,0),(0,2),(1,-3),(1,-2),(1,0),(1,1),(2,-3),(2,-2),(2,0),(2,1)]),
  ((-2,0), [(-1,-3),(-1,-2),(0,-3),(0,-1),(1,-2),(1,-1),(1,1),(1,2),(2,-2),(2,-1),(2,1),(2,2)]),
  ((-2,1), [(-1,-3),(-1,-2),(-1,-1),(0,-3),(0,-2),(0,0),(1,-3),(1,-1),(1,0),(2,-2),(2,-1),(2,0)]),
  ((-2,2), [(-1,-3),(-1,-2),(-1,-1),(-1,0),(0,-3),(0,-2),(0,-1),(0,1),(1,-3),(1,-2),(1,0),(1,1),(2,-1),(2,0),(2,1)]),
  ((-1,-2), [(-3,1),(-3,2),(-2,1),(-2,2),(0,0),(0,1),(0,2),(1,-1),(1,1),(1,2),(2,-1),(2,0)]),
  ((-1,-1), [(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)]),
  ((-1,0), [(0,-3),(0,-2),(1,-3),(1,-1),(2,-2),(2,-1)]),
  ((-1,1), [(-3,-3),(-3,-2),(-2,-3),(-2,-2),(0,-3),(0,-2),(0,-1),(1,-3),(1,-2),(1,0),(2,-1),(2,0)]),
  ((-1,2), [(-3,-3),(-3,-2),(-3,-1),(-2,-3),(-2,-2),(-2,-1),(0,-3),(0,-2),(0,-1),(0,0),(1,-3),(1,-2),(1,-1),(1,1),(2,-3),(2,-2),(2,0),(2,1)]),
  ((0,-2), [(-3,-1),(-3,0),(-2,-1),(-2,1),(-2,2),(-1,0),(-1,1),(-1,2),(1,1),(1,2),(2,1),(2,2)]),
  ((0,-1), [(-3,0),(-3,1),(-2,0),(-2,2),(-1,1),(-1,2)]),
  ((0,1), [(-3,-1),(-3,0),(-2,-3),(-2,-2),(-2,0),(-1,-3),(-1,-2),(-1,-1),(1,-3),(1,-2),(2,-3),(2,-2)]),
  ((0,2), [(-3,-3),(-3,-2),(-3,0),(-3,1),(-2,-3),(-2,-2),(-2,-1),(-2,1),(-1,-3),(-1,-2),(-1,-1),(-1,0),(1,-3),(1,-2),(1,-1),(2,-3),(2,-2),(2,-1)]),
  ((1,-2), [(-3,-1),(-3,0),(-3,1),(-2,-1),(-2,0),(-2,2),(-1,-1),(-1,1),(-1,2),(0,0),(0,1),(0,2)]),
  ((1,-1), [(-3,-3),(-3,-2),(-3,0),(-3,1),(-2,-3),(-2,-2),(-2,0),(-2,1),(-1,0),(-1,2),(0,1),(0,2)]),
  ((1,0), [(-3,-2),(-3,-1),(-3,1),(-3,2),(-2,-2),(-2,-1),(-2,1),(-2,2),(-1,-3),(-1,-1),(0,-3),(0,-2)]),
  ((1,1), [(-3,-2),(-3,-1),(-3,0),(-2,-3),(-2,-1),(-2,0),(-1,-3),(-1,-2),(-1,0),(0,-3),(0,-2),(0,-1)]),
  ((1,2), [(-3,-1),(-3,0),(-3,1),(-2,-3),(-2,-2),(-2,0),(-2,1),(-1,-3),(-1,-2),(-1,-1),(-1,1),(0,-3),(0,-2),(0,-1),(0,0)]),
  ((2,-2), [(-3,-1),(-3,0),(-3,1),(-2,-1),(-2,0),(-2,1),(-1,-1),(-1,0),(-1,2),(0,-1),(0,1),(0,2),(1,0),(1,1),(1,2)]),
  ((2,-1), [(-3,-3),(-3,-2),(-3,0),(-3,1),(-3,2),(-2,-3),(-2,-2),(-2,0),(-2,1),(-2,2),(-1,-3),(-1,-2),(-1,0),(-1,1),(0,0),(0,2),(1,1),(1,2)]),
  ((2,0), [(-3,-3),(-3,-2),(-3,-1),(-3,1),(-3,2),(-2,-3),(-2,-2),(-2,-1),(-2,1),(-2,2),(-1,-2),(-1,-1),(-1,1),(-1,2),(0,-3),(0,-1),(1,-3),(1,-2)]),
  ((2,1), [(-3,-2),(-3,-1),(-3,0),(-2,-2),(-2,-1),(-2,0),(-1,-3),(-1,-1),(-1,0),(0,-3),(0,-2),(0,0),(1,-3),(1,-2),(1,-1)]),
  ((2,2), [(-3,-2),(-3,-1),(-3,0),(-3,1),(-2,-3),(-2,-1),(-2,0),(-2,1),(-1,-3),(-1,-2),(-1,0),(-1,1),(0,-3),(0,-2),(0,-1),(0,1),(1,-3),(1,-2),(1,-1),(1,0)])]
private def oriented (d : Pt) : List (Pt × List Pt) :=
  northeast.map fun (q,ss) => (flip d q,ss.map (flip d))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem corners : signs.all (fun d => grid.all (fun q => decide (q=(0,0)) ||
    (oriented d).any (fun row => decide (row.1=q) && verified q row.2 &&
      row.2.all (fun p => decide (Trim d p))))) = true := by decide +kernel

/-- Hold with a chosen physical subset; the next queen move may interrupt at any reply. -/
def Keep (n : ℕ) (P : Pt → Prop) (q : Pt) : ℕ → Pt → Pt → Prop
  | 0,_,b => P b
  | r+1,w,b => P b ∧ ∀ u, KAdj w u → u≠q → Apart u b →
      ∃ f, BMove n u q b f ∧ (f=q ∨ Keep n P q r u f)

private theorem keepHold {n : ℕ} {P : Pt → Prop} {q : Pt} {m : ℤ}
    (all : ∀ b, P b → Edge n m b) (r : ℕ) (w b : Pt) (h : Keep n P q r w b) :
    Hold n m q r w b := by
  induction r generalizing w b with
  | zero => exact all _ h
  | succ r ih =>
    obtain ⟨here,next⟩:=h
    refine ⟨all _ here,?_⟩
    intro u adj ne gap
    obtain ⟨f,bm,cap|stay⟩:=next u adj ne gap
    · exact ⟨f,bm,Or.inl cap⟩
    · exact ⟨f,bm,Or.inr (ih _ _ stay)⟩

private theorem guardCells {n : ℕ} {P : Pt → Prop} {o q : Pt} {ss : List Pt}
    (balance : checked q ss=true) (cells : ∀ p∈ss, OnBoard n (plus o p) ∧ P (plus o p)) :
    ∀ (r : ℕ) (p w : Pt), p∈ss → Keep n P (plus o q) r w (plus o p) := by
  have atPoint (p : Pt) (hp : p∈ss) := List.all_eq_true.mp balance p hp
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true] at atPoint
  intro r
  induction r with
  | zero => intro p w hp;exact (cells p hp).2
  | succ r ih =>
    intro p w hp
    refine ⟨(cells p hp).2,?_⟩
    intro u _ _ gap
    obtain ⟨d,hd,good⟩:=direction u (plus o p) gap
    obtain ⟨a,ha,mem,sign⟩:=(atPoint p hp).2 d hd
    have eqn : plus (plus o p) a=plus o (plus p a) := by simp [plus,add_assoc]
    obtain ⟨on,_⟩:=cells (plus p a) mem
    have far:=good a ha sign
    rw [eqn] at far
    have adj:=shiftAdj (plus o p) ha
    rw [eqn] at adj
    exact ⟨_,mkReply on adj far (Or.inr (shiftFree o (atPoint (plus p a) mem).1.2)),Or.inr (ih _ u mem)⟩

def CornerZone (o d p : Pt) := Small (sub p o) ∧ Trim d (sub p o)

theorem cornerReset {n : ℕ} (o q w d : Pt) (r : ℕ) (hd : d∈signs)
    (small : q∈grid) (ne : q≠(0,0)) (gap : Apart w (0,0))
    (fit : ∀ p, CornerZone o d p → OnBoard n p) (deep : Edge n 1 o) :
    ∃ f, BMove n (plus o w) (plus o q) o f ∧
      (f=plus o q ∨ Keep n (CornerZone o d) (plus o q) r (plus o w) f) := by
  have hc:=List.all_eq_true.mp (List.all_eq_true.mp corners d hd) q small
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,Bool.and_eq_true] at hc
  obtain ⟨row,_,⟨_,v⟩,bounds⟩:=hc.resolve_left ne
  unfold verified at v
  simp only [Bool.and_eq_true] at v
  obtain ⟨balance,es⟩:=v
  have hw : Apart (clip w) (0,0) := by simp [clip,Apart] at *;omega
  have ent:=List.all_eq_true.mp es (clip w) (gridMem (by simp [clip]))
  simp only [hw,decide_true,Bool.not_true,Bool.false_or,entry,Bool.or_eq_true,
    List.any_eq_true,decide_eq_true_eq] at ent
  have cells (p : Pt) (hp : p∈row.2) :
      OnBoard n (plus o p) ∧ CornerZone o d (plus o p) := by
    have h:=List.all_eq_true.mp balance p hp
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have z:=List.all_eq_true.mp bounds p hp
    have z' : CornerZone o d (plus o p) := by simpa [CornerZone,sub,plus] using And.intro h.1.1 (of_decide_eq_true z)
    exact ⟨fit _ z',z'⟩
  rcases ent with ⟨ha,dist⟩|⟨a,ha,mem,dist⟩
  · have st:=stepOf ha
    exact ⟨_,mkReply (by simp [OnBoard,Edge,plus] at *;omega) (shiftAdj o ha)
      (shiftFar o (unclip ha dist)) (Or.inl rfl),Or.inl rfl⟩
  · have h:=List.all_eq_true.mp balance a mem
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨_,mkReply (cells a mem).1 (shiftAdj o ha) (shiftFar o (unclip ha dist)) (Or.inr (shiftFree o h.1.2)),
      Or.inr (guardCells balance cells r a _ mem)⟩

/-- Select the tight faces independently on x and y. If an axis has two
tight faces, its protected interval has exactly five squares. -/
private theorem chooseCorner {n : ℕ} {m : ℤ} {o : Pt} (room : 2*m+6 ≤ (n:ℤ))
    (deep : Edge n (m+2) o) : ∃ d∈signs, ∀ p, CornerZone o d p → Edge n m p := by
  by_cases x : o.1 ≤ m+2 <;> by_cases y : o.2 ≤ m+2
  · refine ⟨(-1,-1),by decide,?_⟩
    intro p hp
    change (-3 ≤ p.1-o.1 ∧ p.1-o.1 ≤ 3 ∧ -3 ≤ p.2-o.2 ∧ p.2-o.2 ≤ 3) ∧ _ at hp
    simp [Trim,sub,Edge] at *;omega
  · refine ⟨(-1,1),by decide,?_⟩
    intro p hp
    change (-3 ≤ p.1-o.1 ∧ p.1-o.1 ≤ 3 ∧ -3 ≤ p.2-o.2 ∧ p.2-o.2 ≤ 3) ∧ _ at hp
    simp [Trim,sub,Edge] at *;omega
  · refine ⟨(1,-1),by decide,?_⟩
    intro p hp
    change (-3 ≤ p.1-o.1 ∧ p.1-o.1 ≤ 3 ∧ -3 ≤ p.2-o.2 ∧ p.2-o.2 ≤ 3) ∧ _ at hp
    simp [Trim,sub,Edge] at *;omega
  · refine ⟨(1,1),by decide,?_⟩
    intro p hp
    change (-3 ≤ p.1-o.1 ∧ p.1-o.1 ≤ 3 ∧ -3 ≤ p.2-o.2 ∧ p.2-o.2 ≤ 3) ∧ _ at hp
    simp [Trim,sub,Edge] at *;omega

theorem resetTwo {n : ℕ} {m : ℤ} {w q b : Pt} (r : ℕ) (pos : 0 ≤ m)
    (room : 2*m+6 ≤ (n:ℤ)) (deep : Edge n (m+2) b) (ne : q≠b) (gap : Apart w b) :
    ∃ f, BMove n w q b f ∧ (f=q ∨ Hold n m q r w f) := by
  let v:=sub q b
  let u:=sub w b
  have hv : v≠(0,0) := by simp [v,sub,Prod.ext_iff] at *;omega
  have hu : Apart u (0,0) := by simp [u,sub,Apart] at *;omega
  by_cases big : v.1 ≤ -3 ∨ 3 ≤ v.1 ∨ v.2 ≤ -3 ∨ 3 ≤ v.2
  · have p : Plan 0 v u := farQueen v.1 v.2 u hu big
    have ans:=planReply p (n:=n) m b r pos (by unfold Edge at *;omega)
    simpa [u,v,sub,plus] using ans
  · obtain ⟨d,hd,margin⟩:=chooseCorner room deep
    have fit (p : Pt) (h : CornerZone b d p) : OnBoard n p := by
      have e:=margin p h;unfold Edge at e;unfold OnBoard;omega
    have ans:=cornerReset b v u d r hd (gridMem (by omega)) hv hu fit (by unfold Edge at *;omega)
    simp only [v,u,plus,sub,add_sub_cancel] at ans
    obtain ⟨f,bm,cap|keep⟩:=ans
    · exact ⟨f,by simpa [v,u,sub,plus] using bm,Or.inl (by simpa [v,sub,plus] using cap)⟩
    · refine ⟨f,by simpa [v,u,sub,plus] using bm,Or.inr (keepHold margin _ _ _ ?_)⟩
      simpa [v,u,sub,plus] using keep
#print axioms cornerReset
#print axioms resetTwo
end OMA.S_oeis_a225551.RefugeBridge.ContactRefuge
