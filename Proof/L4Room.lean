module
public import L4Ray
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower4
open KnightRun Shared SolLower1 SolLower2 SolLower3
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

abbrev mir := DeepArrival.FileMirror.rot

structure Frame4 (n : ℕ) where
  toFun : P4 → P4
  back : P4 → P4
  left (p) : back (toFun p)=p
  right (p) : toFun (back p)=p
  start {w q b} : Start n w q b → Start n (toFun w) (toFun q) (toFun b)
  white {w q b W Q} : WMove n w q b W Q → WMove n (toFun w) (toFun q) (toFun b) (toFun W) (toFun Q)
  reply {w q b F} : BMove n (toFun w) (toFun q) (toFun b) F → BMove n w q b (back F)
  depth {d B} : Edge n d B → Edge n d (back B)

theorem mirrorStart {n : ℕ} {w q b : P4} (st : Start n w q b) :
    Start n (mir n w) (mir n q) (mir n b) := by
  obtain ⟨wo,qo,bo,wq,qb,wb,sep,safe⟩ := st
  open DeepArrival.FileMirror in
  exact ⟨board.mpr wo,board.mpr qo,board.mpr bo,fun e => wq (rotEq.mp e),
    fun e => qb (rotEq.mp e),fun e => wb (rotEq.mp e),fun e => sep (adj.mp e),
    fun e => safe (by simpa using attack (n:=n) e)⟩


theorem transAdj (p q : P4) : KAdj p.swap q.swap ↔ KAdj p q := by
  simp [KAdj,Prod.ext_iff]; tauto

private theorem transRay {f : P4 → Prop} {q b : P4} (h : Slide f q b) :
    Slide (fun z => f z.swap) q.swap b.swap := by
  obtain ⟨v,hv,k,hk,he,free⟩ := h
  have dir : v.swap ∈ dirs := by
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hv ⊢
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact ⟨v.swap,dir,k,hk,congrArg Prod.swap he,free⟩

theorem transWhite {n : ℕ} {w q b W Q : P4} (h : WMove n w q b W Q) :
    WMove n w.swap q.swap b.swap W.swap Q.swap := by
  rcases h with ⟨rfl,on,st,x,y,z⟩|⟨rfl,on,x,y,slide⟩
  · exact Or.inl ⟨rfl,⟨on.2.2.1,on.2.2.2,on.1,on.2.1⟩,(transAdj ..).2 st,
      fun e => x (congrArg Prod.swap e),fun e => y (congrArg Prod.swap e),fun e => z ((transAdj ..).1 e)⟩
  · right
    refine ⟨rfl,⟨on.2.2.1,on.2.2.2,on.1,on.2.1⟩,fun e => x (congrArg Prod.swap e),
      fun e => y (congrArg Prod.swap e),?_⟩
    change Slide _ _ _ at slide ⊢
    simpa [Prod.ext_iff,and_comm] using transRay slide

theorem transAttack {w q b : P4} (h : Attacked w q b) : Attacked w.swap q.swap b.swap := by
  unfold Attacked Reach at h ⊢
  simpa [Prod.ext_iff,and_comm] using transRay h

theorem transBlack {n : ℕ} {w q b z : P4} (h : BMove n w q b z) :
    BMove n w.swap q.swap b.swap z.swap := by
  obtain ⟨on,adj,x,y,esc⟩ := h
  refine ⟨⟨on.2.2.1,on.2.2.2,on.1,on.2.1⟩,(transAdj ..).2 adj,
    fun e => x (congrArg Prod.swap e),fun e => y ((transAdj ..).1 e),?_⟩
  exact esc.imp (congrArg Prod.swap) (fun h e => h (transAttack e))

theorem transposeStart {n : ℕ} {w q b : P4} (st : Start n w q b) :
    Start n w.swap q.swap b.swap := by
  obtain ⟨wo,qo,bo,wq,qb,wb,sep,safe⟩ := st
  have board {p : P4} (h : OnBoard n p) : OnBoard n p.swap :=
    ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩
  exact ⟨board wo,board qo,board bo,fun e => wq (congrArg Prod.swap e),
    fun e => qb (congrArg Prod.swap e),fun e => wb (congrArg Prod.swap e),
    fun e => sep ((transAdj ..).mp e),fun e => safe (transAttack e)⟩

def Frame4.identity (n : ℕ) : Frame4 n := ⟨id,id,fun _ => rfl,fun _ => rfl,id,id,id,id⟩

def Frame4.transpose (n : ℕ) : Frame4 n where
  toFun := Prod.swap
  back := Prod.swap
  left _ := rfl
  right _ := rfl
  start := transposeStart
  white := transWhite
  reply := fun r => transBlack r
  depth := fun ed => ⟨ed.2.2.1,ed.2.2.2,ed.1,ed.2.1⟩

def Frame4.mirror (n : ℕ) : Frame4 n where
  toFun := mir n
  back := mir n
  left := DeepArrival.FileMirror.twice n
  right := DeepArrival.FileMirror.twice n
  start := mirrorStart
  white := DeepArrival.FileMirror.white
  reply := fun r => by simpa using DeepArrival.FileMirror.black r
  depth := fun ed => by simp [Edge,DeepArrival.FileMirror.rot] at ed ⊢; omega

def Frame4.chain {n : ℕ} (a c : Frame4 n) : Frame4 n where
  toFun p := c.toFun (a.toFun p)
  back p := a.back (c.back p)
  left p := by rw [c.left,a.left]
  right p := by rw [a.right,c.right]
  start p := c.start (a.start p)
  white m := c.white (a.white m)
  reply r := a.reply (c.reply r)
  depth e := a.depth (c.depth e)

inductive Axis4
  | north | south | east | west

def coreFrame (n : ℕ) : Axis4 → Frame4 n
  | .north => .identity n
  | .south => ((Frame4.transpose n).chain (Frame4.mirror n)).chain (Frame4.transpose n)
  | .east => .transpose n
  | .west => (Frame4.transpose n).chain
      (((Frame4.transpose n).chain (Frame4.mirror n)).chain (Frame4.transpose n))

def fullFrame (n : ℕ) (axis : Axis4) (flip : Bool) : Frame4 n :=
  if flip then (coreFrame n axis).chain (Frame4.mirror n) else coreFrame n axis

def OldMount (n d R : ℕ) (W b : P4) (F : Frame4 n) : Prop :=
  HighRoom n d R (F.toFun b) ∧ (F.toFun b).2+3≤(F.toFun W).2

/-- Exact signed-axis test, allowing the side of the one-column allowance
    to be chosen. X is transverse, Y points in the direction of White. -/
theorem mountRoom {n d R : ℕ} {a : Axis4} {W b : P4} :
    (∃ flip, OldMount n d R W b (fullFrame n a flip)) ↔
      let X := ((coreFrame n a).toFun b).1
      let Y := ((coreFrame n a).toFun b).2
      2*((d:ℤ)+R)+2≤n ∧ (d:ℤ)+R≤X ∧ X+(d:ℤ)+R<n ∧
      (d:ℤ)≤Y ∧ Y+(d:ℤ)+R<n ∧ Y+3≤((coreFrame n a).toFun W).2 := by
  dsimp only
  constructor
  · rintro ⟨flip,h⟩
    cases flip <;> simp [OldMount,HighRoom,fullFrame,Frame4.chain,Frame4.mirror,
      DeepArrival.FileMirror.rot] at h <;> omega
  · intro h
    by_cases left : (d:ℤ)+R<((coreFrame n a).toFun b).1
    · refine ⟨false,?_⟩
      simp [OldMount,HighRoom,fullFrame]
      omega
    · refine ⟨true,?_⟩
      simp [OldMount,HighRoom,fullFrame,Frame4.chain,Frame4.mirror,DeepArrival.FileMirror.rot]
      omega

theorem fullHasOneTurn {s R : ℕ} {b : P4}
    (h : HighRoom (2*s+9) (s+2) R b) : R≤1 := by
  unfold HighRoom at h
  omega

/-- At the three real central roots all direct exits from i=2 miss
    lower1 room at the full floor. At i=3,4 the south frame can mount. -/
theorem directMount {s : ℕ} {i : ℤ} {W : P4}
    (lo : 2≤i) (hi : i≤4) (out : DirectExit s i W) :
    (∃ a flip, OldMount (2*s+9) (s+2) 1 W (tr s i 6) (fullFrame (2*s+9) a flip)) ↔ 3≤i := by
  constructor
  · rintro ⟨a,flip,h⟩
    have test := (mountRoom (a:=a)).mp ⟨flip,h⟩
    by_contra not
    have eq : i=2 := by omega
    subst i
    rcases out with rfl|rfl|rfl|⟨_,rfl|rfl⟩ <;> cases a <;>
      simp [coreFrame,Frame4.chain,Frame4.identity,Frame4.transpose,Frame4.mirror,
        DeepArrival.FileMirror.rot,tr] at test <;> omega
  · intro fit
    refine ⟨.south,?_⟩
    apply mountRoom.mpr
    rcases out with rfl|rfl|rfl|⟨eq,_⟩ <;>
      simp [coreFrame,Frame4.chain,Frame4.transpose,Frame4.mirror,DeepArrival.FileMirror.rot,tr] <;> omega

/-- A legal mounted response on the same actual prefix, with the chosen
    orientation retained in the old Account. Not simultaneous with the
    optional rank-six defence. -/
theorem mountOnExit {n d R : ℕ} {w q b W Q : P4} (F : Frame4 n) (r : 0<R)
    (fit : OldMount n d R W b F) (st : Start n w q b) (m : WMove n w q b W Q) :
    ∃ f, BMove n W Q b f ∧
      (f=Q ∨ (Edge n d f ∧ ∃ J Z, J+Z=1 ∧
        Marked n d (F.toFun w) (F.toFun q) (F.toFun b) J Z (F.toFun W) (F.toFun Q) (F.toFun f))) := by
  obtain ⟨g,bm,cap|⟨J,Z,joint,ac⟩⟩ := enterOnTriggeredMove r fit.1 (F.start st) (F.white m) fit.2
  · exact ⟨F.back g,F.reply bm,Or.inl (by rw [cap,F.left])⟩
  · refine ⟨F.back g,F.reply bm,Or.inr ⟨F.depth (markedFacts fit.1 ac).1,J,Z,joint,?_⟩⟩
    rwa [F.right]

#print axioms mountRoom
#print axioms fullHasOneTurn
#print axioms directMount
#print axioms mountOnExit
end OMA.S_oeis_a225551.SolLower4
