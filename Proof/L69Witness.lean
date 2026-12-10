import L69Cert

namespace OMA.S_oeis_a225551.SolLower69
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68
open private keepStatic68 from L68Moves
set_option linter.unnecessarySeqFocus false

def Room69 (n : ℕ) (O : P45) : Prop := ∀ s, 6≤sideDist42 n s O

theorem placed69 {n : ℕ} {O z : P45} (room : Room69 n O)
    (pane : -5≤z.1 ∧ z.1≤5 ∧ -5≤z.2 ∧ z.2≤5) : OnBoard n (add45 O z) := by
  have w := room .west
  have e := room .east
  have s := room .south
  have p := room .north
  simp [sideDist42,add45,OnBoard] at *
  omega

theorem kingAt69 {n : ℕ} {O w q b U : P45}
    (on : OnBoard n (add45 O U))
    (adj : KAdj w U) (nq : U≠q) (nb : U≠b) (sep : ¬KAdj U b) :
    WMove n (add45 O w) (add45 O q) (add45 O b) (add45 O U) (add45 O q) := by
  refine Or.inl ⟨rfl,on,?_,?_,?_,?_⟩ <;>
    (simp [KAdj,add45,abs_le,Prod.ext_iff] at * <;> omega)

def inward69 (s : Side42) (p : P45) : ℤ :=
  match s with
  | .west => p.1
  | .east => -p.1
  | .south => p.2
  | .north => -p.2

def frame69 (n : ℕ) (O : P45) (margin : R45) : R45 :=
  fun s => sideDist42 n s O-margin s

theorem slackAt69 (n : ℕ) (O p : P45) (M : R45) (s : Side42) :
    sideDist42 n s (add45 O p)-frame69 n O M s = M s+inward69 s p := by
  cases s <;> simp [frame69,sideDist42,inward69,add45] <;> omega

def small69 (z : P45) : Prop := -5≤z.1 ∧ z.1≤5 ∧ -5≤z.2 ∧ z.2≤5

def fits69 (M : R45) (z : P45) : Prop :=
  0≤M .west+z.1 ∧ 0≤M .east-z.1 ∧ 0≤M .south+z.2 ∧ 0≤M .north-z.2

instance (M : R45) (z : P45) : Decidable (small69 z ∧ fits69 M z) := by
  unfold small69 fits69
  infer_instance

def roomCheck69 (M : R45) (R : List P45) : Bool :=
  R.all fun z => decide (small69 z ∧ fits69 M z)

theorem keepRelative69 {n k : ℕ} {O w q b : P45} {M : R45} {R : List P45}
    (room : Room69 n O) (ray : reserveCheck69 q R=true)
    (fits : roomCheck69 M R=true) (seat : b∈R) :
    Keep45 n (floors45 n (frame69 n O M)) (add45 O q) k (add45 O w) (add45 O b) := by
  have check (z : P45) (hz : z∈R) := of_decide_eq_true ((List.all_eq_true.mp fits) z hz)
  have shape : Static61 (add45 O q) (R.map (add45 O)) := by
    apply staticShift61
    rw [subAdd61]
    exact reserveCertified69 ray
  refine keepStatic68 shape ?_ ?_ (List.mem_map.mpr ⟨b,seat,rfl⟩)
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    exact placed69 room (check t ht).1
  · intro z hz s
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    have bound := (check t ht).2
    have law := slackAt69 n O t M s
    cases s <;> simp [fits69,inward69] at bound law <;> omega

def oneMargin69 (s : Side42) : ℤ :=
  match s with | .west => 1 | _ => 4

def twoMargin69 (s : Side42) : ℤ :=
  match s with | .west => 1 | .south => 1 | _ => 4

def qOne69 : P45 := (-2,-1)
def qTwo69 : P45 := (-3,-2)
def wOld69 : P45 := (2,-1)
def wNew69 : P45 := (2,0)

def shelfOne69 : List P45 := [(0,0),(-1,1),(1,0),(-1,2),(2,1),(0,3),(3,2),(3,3),(1,4),(2,4)]
def shelfTwo69 : List P45 := [(0,0),(-1,1),(0,-1),(1,-1),(-1,2),(2,0),(0,3),(3,1),(3,3),(1,4),(2,4),(4,2),(4,3)]

theorem oneMenu69 : replies69 wNew69 qOne69 (0,0) [(-1,1)]=true := by decide
theorem twoMenu69 : replies69 wNew69 qTwo69 (0,0) [(-1,-1),(-1,1),(0,-1)]=true := by decide

theorem oneWidth69 (n : ℕ) (O : P45) : width45 n (frame69 n O oneMargin69) := by
  simp [width45,frame69,sideDist42,oneMargin69]
  omega

theorem twoWidth69 (n : ℕ) (O : P45) : width45 n (frame69 n O twoMargin69) := by
  simp [width45,frame69,sideDist42,twoMargin69]
  omega

theorem oneStock69 (n : ℕ) (O : P45) : Stock68 n (frame69 n O oneMargin69) O := by
  intro s
  cases s <;> simp [frame69,oneMargin69]

theorem twoStock69 (n : ℕ) (O : P45) : Stock68 n (frame69 n O twoMargin69) O := by
  intro s
  cases s <;> simp [frame69,twoMargin69]

theorem legalFixtureKing69 {n : ℕ} {O : P45} (room : Room69 n O) :
    WMove n (add45 O wOld69) (add45 O qOne69) O (add45 O wNew69) (add45 O qOne69) ∧
    WMove n (add45 O wOld69) (add45 O qTwo69) O (add45 O wNew69) (add45 O qTwo69) := by
  constructor
  · have h := kingAt69 (O:=O) (w:=wOld69) (U:=wNew69) (q:=qOne69) (b:=(0,0))
      (placed69 room (by decide)) (by decide) (by decide) (by decide) (by decide)
    simpa [add45] using h
  · have h := kingAt69 (O:=O) (w:=wOld69) (U:=wNew69) (q:=qTwo69) (b:=(0,0))
      (placed69 room (by decide)) (by decide) (by decide) (by decide) (by decide)
    simpa [add45] using h

theorem oneKeep69 {n k : ℕ} {O : P45} (room : Room69 n O) :
    Keep45 n (floors45 n (frame69 n O oneMargin69)) (add45 O qOne69) k (add45 O wOld69) O := by
  have h := keepRelative69 (k:=k) (O:=O) (w:=wOld69) (b:=(0,0))
    room (by decide : reserveCheck69 qOne69 shelfOne69=true)
    (by decide : roomCheck69 oneMargin69 shelfOne69=true) (by decide)
  simpa [add45] using h

theorem twoKeep69 {n k : ℕ} {O : P45} (room : Room69 n O) :
    Keep45 n (floors45 n (frame69 n O twoMargin69)) (add45 O qTwo69) k (add45 O wOld69) O := by
  have h := keepRelative69 (k:=k) (O:=O) (w:=wOld69) (b:=(0,0))
    room (by decide : reserveCheck69 qTwo69 shelfTwo69=true)
    (by decide : roomCheck69 twoMargin69 shelfTwo69=true) (by decide)
  simpa [add45] using h

/-- One spare western layer can be lost even when an arbitrary horizon
of the old floors is available on the same reserve. -/
theorem singleFails69 {n : ℕ} {O f : P45}
    (r : BMove n (add45 O wNew69) (add45 O qOne69) O f) :
    f=add45 O (-1,1) ∧ ¬Stock68 n (frame69 n O oneMargin69) f := by
  have rr : BMove n (add45 O wNew69) (add45 O qOne69) (add45 O (0,0)) f := by simpa [add45] using r
  have z := classifyLocal69 oneMenu69 rr
  have h : sub45 O f=(-1,1) := by simpa using z
  have e : f=add45 O (-1,1) := by
    have h := congrArg (add45 O) h
    rwa [addSub61] at h
  refine ⟨e,?_⟩
  intro bad
  have v := bad .west
  simp [e,sideDist42,add45,frame69,oneMargin69] at v

theorem cornerFails69 {n : ℕ} {O f : P45}
    (r : BMove n (add45 O wNew69) (add45 O qTwo69) O f) :
    ¬Stock68 n (frame69 n O twoMargin69) f := by
  have rr : BMove n (add45 O wNew69) (add45 O qTwo69) (add45 O (0,0)) f := by simpa [add45] using r
  have z := classifyLocal69 twoMenu69 rr
  have e : sub45 O f=(-1,-1) ∨ sub45 O f=(-1,1) ∨ sub45 O f=(0,-1) := by simpa using z
  intro bad
  rcases e with eq|eq|eq
  · have h := congrArg (add45 O) eq
    rw [addSub61] at h
    have v := bad .west
    simp [h,sideDist42,add45,frame69,twoMargin69] at v
  · have h := congrArg (add45 O) eq
    rw [addSub61] at h
    have v := bad .west
    simp [h,sideDist42,add45,frame69,twoMargin69] at v
  · have h := congrArg (add45 O) eq
    rw [addSub61] at h
    have v := bad .south
    simp [h,sideDist42,add45,frame69,twoMargin69] at v

/-- Two individually sound continuations, in one old floor reserve.
Neither can be counted as simultaneously preserving the two credits. -/
theorem cornerSeparate69 {n k : ℕ} {O : P45} (room : Room69 n O) :
    ∃ f g, BMove n (add45 O wNew69) (add45 O qTwo69) O f ∧
      BMove n (add45 O wNew69) (add45 O qTwo69) O g ∧
      (frame69 n O twoMargin69 .west+1≤sideDist42 n .west f) ∧
      (frame69 n O twoMargin69 .south+1≤sideDist42 n .south g) ∧
      Keep45 n (floors45 n (frame69 n O twoMargin69)) (add45 O qTwo69) k (add45 O wNew69) f ∧
      Keep45 n (floors45 n (frame69 n O twoMargin69)) (add45 O qTwo69) k (add45 O wNew69) g := by
  have rf := (allowedLocal69 twoMenu69 (f:=(0,-1)) (by decide) (placed69 (O:=O) room (by decide))).1
  have rg := (allowedLocal69 twoMenu69 (f:=(-1,1)) (by decide) (placed69 (O:=O) room (by decide))).1
  have held (p : P45) (member : p∈shelfTwo69) :=
    keepRelative69 (k:=k) (w:=wNew69) room (by decide : reserveCheck69 qTwo69 shelfTwo69=true)
      (by decide : roomCheck69 twoMargin69 shelfTwo69=true) member
  refine ⟨add45 O (0,-1),add45 O (-1,1),by simpa [add45] using rf,by simpa [add45] using rg,
    by simp [frame69,sideDist42,add45,twoMargin69],by simp [frame69,sideDist42,add45,twoMargin69],
    held _ (by decide),held _ (by decide)⟩

#print axioms legalFixtureKing69
#print axioms oneKeep69
#print axioms twoKeep69
#print axioms singleFails69
#print axioms cornerFails69
#print axioms cornerSeparate69
end OMA.S_oeis_a225551.SolLower69