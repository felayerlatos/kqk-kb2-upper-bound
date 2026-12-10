import L87Obstruction

namespace OMA.S_oeis_a225551.SolLower87
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower61 SolLower68
  SolLower69 SolLower70 SolLower71 SolLower81 SolLower86
open private apart41 changed41 from L41Rebate

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2300000

/-- A stronger physical box, not a replacement ledger. On the
one cold face keep the existing floor; elsewhere require stock. -/
def stockOther87 (F : R45) (a : Side42) : R45 :=
  fun s=>F s+(if s=a then 0 else 1)

theorem stockOtherDebt87 {n : ℕ} {F : R45} {a : Side42} {b : P45}
    (h : floors45 n (stockOther87 F a) b) : OneDebt70 n F a b := by
  constructor
  · intro s
    have v := h s
    unfold stockOther87 at v
    split at v <;> omega
  · intro s ne
    simpa [stockOther87,ne] using h s

def lowWing87 (e : ℤ) : List P45 := [(3*e,-3),(3*e,-2),(4*e,-3),(4*e,-2)]
def midWing87 (e : ℤ) : List P45 := [(e,-2),(2*e,-1),(3*e,-2),(3*e,-1),(e,-3),(2*e,-3)]

local macro "g87w" : tactic =>
  `(tactic| (simp [Mouth81,OnBoard,abs_le,Prod.ext_iff,sideDist42,
    floors45,width45,add45,dec68,stockOther87] at * <;> omega))

/-- The two obstructing Queen placements have different small
shelters, but both maintain the same one-cold-face invariant
for an unlimited actual King segment. All rays and both signs
are checked locally, independent of the distant board edge. -/
theorem wingsKeep87 {n r k : ℕ} {O w Q b : P45} {F : R45} {e : ℤ}
    (room : Mouth81 n r O F) (pos : 1≤r) (sign : e= -1 ∨ e=1)
    (shape : (Q=(0,-4) ∧ b∈lowWing87 e) ∨ (Q=(0,0) ∧ b∈midWing87 e)) :
    Keep45 n (floors45 n (stockOther87 (dec68 F none) .south))
      (add45 O Q) k w (add45 O b) := by
  have nn (s : Side42) : 0≤stockOther87 (dec68 F none) .south s := by
    have q := room.2.2.2.2 s
    cases s <;> g87w
  have fits {z : P45} (bounds : |z.1|≤4 ∧ -3≤z.2 ∧ z.2≤4) :
      floors45 n (stockOther87 (dec68 F none) .south) (add45 O z) := by
    intro s
    cases s <;> g87w
  rcases shape with ⟨rfl,h⟩|⟨rfl,h⟩
  · have box : Static61 (0,-4) (lowWing87 e) := by
      rcases sign with rfl|rfl <;> exact reserveCertified69 (by decide)
    refine keepTranslated71 nn box (fun z hz=>fits ?_) h
    simp [lowWing87] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> rcases sign with rfl|rfl <;> decide
  · have box : Static61 (0,0) (midWing87 e) := by
      rcases sign with rfl|rfl <;> exact reserveCertified69 (by decide)
    refine keepTranslated71 nn box (fun z hz=>fits ?_) h
    simp [midWing87] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases sign with rfl|rfl <;> decide

structure ReopenExit87 (n k : ℕ) (M : R45) (A : Seat87) (a : Side42) where
  last : Seat87
  left : ℕ
  words : Side42 → List Mark86
  line : Trace87 n M A last words
  time : last.j+last.z+left=A.j+A.z+k
  paidUnchanged : last.p=A.p
  oneMore : last.z=A.z+1
  floor : last.F=dec68 A.F (some a)
  bill : Bill68 M last.F last.R last.z last.p
  start : Start n last.w last.q last.b
  kept : Keep45 n (floors45 n last.F) last.q left last.w last.b
  win : Win n left last.w last.q last.b
  stock : RunStock87 n last.F last.w last.b
  earned : ∀ a, Mark86.paid∉words a ∧ 3≤mass87 (words a)

/-- One ordinary move has bought the single-face price.
Keep the old exact clock through every later King choice; the
first actual Queen, whenever played, restores full stock.
No stay length and no destination is chosen for White. -/
theorem untilQueenReopen87 {n k z p : ℕ} {M F R : R45} {a : Side42} {A : Seat87}
    (old : Bill68 M F R z p)
    (keys : A.F=dec68 F none ∧ A.R=R ∧ A.z=z+1 ∧ A.p=p)
    (st : Start n A.w A.q A.b) (deep : ∀ s, 2≤A.F s) (room : width45 n A.F)
    (keep : Keep45 n (floors45 n (stockOther87 A.F a)) A.q k A.w A.b)
    (win : Win n k A.w A.q A.b) : Nonempty (ReopenExit87 n k M A a) := by
  induction k generalizing A with
  | zero => exact win.elim
  | succ k ih =>
    obtain ⟨U,Q,m,_,all⟩ := win
    rcases m with km|qm
    · have s := km.1
      subst Q
      have m : WMove n A.w A.q A.b U A.q := Or.inl km
      obtain ⟨f,r,held⟩ := keepKing45 keep km.2.2.1 km.2.2.2.1
        (apart41 km.2.2.2.2.1 km.2.2.2.2.2)
      obtain ⟨no,tail⟩ := all f r
      let x := after87 A U A.q f .king
      have book : Bill68 M A.F A.R A.z A.p := by simpa [keys.1,keys.2.1,keys.2.2.1,keys.2.2.2] using billFree68 old
      have qs : Turn87 n M A U A.q f .king := ⟨m,r,no,⟨rfl,Ne.symm km.2.2.1.1⟩,book⟩
      have one : Trace87 n M A x (fun a=>[mark87 n a A U .king]) := .step .nil qs
      obtain ⟨next⟩ := ih (A:=x) keys (stateAfter87 qs st) deep room (held.resolve_left no) tail
      have H := next.time
      change next.last.j+next.last.z+next.left=A.j+1+A.z+k at H
      refine ⟨⟨next.last,next.left,_,stitch87 one next.line,by omega,next.paidUnchanged,next.oneMore,next.floor,
        next.bill,next.start,next.kept,next.win,next.stock,?_⟩⟩
      intro a
      obtain ⟨free,mass⟩ := next.earned a
      by_cases fwd : sideDist42 n a A.w=sideDist42 n a U+1
      all_goals
        simp [mark87, fwd,free,mass87,weight86,List.sum_append] <;> (unfold mass87 at mass; omega)
    · have s := qm.1
      subst U
      have m : WMove n A.w A.q A.b A.w Q := Or.inr qm
      rcases reopenOneDebt87 (k:=k) old keys st deep room (stockOtherDebt87 (keepAt45 keep)) m with
        take|⟨f,r,held,stock⟩
      · exact ((all _ take).1 rfl).elim
      · let x := after87 A A.w Q f (.face a)
        refine ⟨⟨x,k,_,.step .nil r,by simp [x,after87];omega,rfl,rfl,rfl,r.book,
          stateAfter87 r st,held,(all _ r.black).2,stock,?_⟩⟩
        intro s
        simp [mass87,mark87,weight86]

/-- Reenter the earlier arbitrary-Queen component after the
single-face repair, stitching the traces without a reset. -/
theorem continueReopened87 {n k : ℕ} {M : R45} {A : Seat87} {a : Side42}
    (u : ReopenExit87 n k M A a) (room : width45 n A.F) :
    ∃ (v : QuietExit87 n u.left M u.last) (r : Side42 → List Mark86),
      Trace87 n M A v.last r ∧ (∀ s, Mark86.paid∉r s) ∧
      v.last.j+v.last.z+v.left=A.j+A.z+k := by
  have w : width45 n u.last.F := by
    rw [u.floor]
    apply widthDown68 room
    intro s
    unfold dec68
    split <;> omega
  obtain ⟨out⟩ := untilKing87 w u.stock u.bill u.start u.kept u.win
  have time := u.time
  have tail := out.time
  obtain ⟨j,z,p⟩ := (quietFreeze87 out.trace).2
  refine ⟨out,_,quietAppend87 u.line out.trace,?_,by omega⟩
  intro s
  have no := (u.earned s).1
  simp [no]

#print axioms continueReopened87
#print axioms wingsKeep87
#print axioms untilQueenReopen87
end OMA.S_oeis_a225551.SolLower87
