import L44Third

namespace OMA.S_oeis_a225551.SolLower45
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower44
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

abbrev P45 := P41
abbrev Keep45 := OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.Keep
abbrev R45 := Side42 → ℤ

def floors45 (n : ℕ) (F : R45) (b : P45) : Prop :=
  ∀ s, F s≤sideDist42 n s b

def width45 (n : ℕ) (F : R45) : Prop :=
  F .west+F .east+6≤(n:ℤ) ∧ F .south+F .north+6≤(n:ℤ)

def add45 (u v : P45) : P45 := (u.1+v.1,u.2+v.2)
def sub45 (u v : P45) : P45 := (v.1-u.1,v.2-u.2)

local macro "geoRect45" : tactic =>
  `(tactic| (simp [floors45,width45,sideDist42,Edge,OnBoard,KAdj,Apart,Prod.ext_iff,
      add45,sub45,abs_le,OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.Edge] at * <;> omega))

@[simp] private theorem subAdd45 (o u : P45) : sub45 o (add45 o u)=u := by geoRect45
@[simp] private theorem addSub45 (o u : P45) : add45 o (sub45 o u)=u := by geoRect45

private theorem neqSub45 {o u v : P45} (h : u≠v) : sub45 o u≠sub45 o v := by
  intro eq
  exact h (by simpa only [addSub45] using congrArg (add45 o) eq)

private theorem adjSub45 {o u v : P45} (h : KAdj u v) : KAdj (sub45 o u) (sub45 o v) := by geoRect45

private theorem apartSub45 {o u v : P45} (h : Apart u v) :
    OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.Apart (sub45 o u) (sub45 o v) := by
  change Apart (sub45 o u) (sub45 o v)
  geoRect45

private theorem attackShift45 (o : P45) {w q b : P45} (h : Attacked w q b) :
    Attacked (add45 o w) (add45 o q) (add45 o b) := by
  obtain ⟨v,dir,j,hpos,place,clear⟩ := h
  refine ⟨v,dir,j,hpos,?_,?_⟩
  · simp [add45,Prod.ext_iff] at place ⊢
    omega
  · intro i hi lo fail
    apply clear i hi lo
    simp [add45,Prod.ext_iff] at fail ⊢
    omega

private theorem boardFrom45 {n : ℕ} {F : R45} {b : P45} (all : ∀ s, 0≤F s)
    (p : floors45 n F b) : OnBoard n b := by
  have w := p .west
  have e := p .east
  have s := p .south
  have h := p .north
  have aw := all .west
  have ae := all .east
  have as_ := all .south
  have ah := all .north
  geoRect45

private theorem pickSquare45 {n : ℕ} {F : R45} {b : P45}
    (room : width45 n F) (deep : floors45 n (fun s => F s+2) b) :
    ∃ o, OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.Edge 6 2 (sub45 o b) ∧
      ∀ u, OnBoard 6 u → floors45 n F (add45 o u) := by
  let o := (min (b.1-2) ((n:ℤ)-6-F .east),min (b.2-2) ((n:ℤ)-6-F .north))
  have w := deep .west
  have e := deep .east
  have s := deep .south
  have p := deep .north
  refine ⟨o,by simp [o,sub45,OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.Edge,
    sideDist42,width45] at * <;> omega,?_⟩
  intro u on side
  cases side <;> simp [o,add45,sideDist42,OnBoard,width45] at * <;> omega

private theorem bringReply45 {n : ℕ} {F : R45} {o w q b f : P45}
    (all : ∀ s, 0≤F s) (pack : ∀ u, OnBoard 6 u → floors45 n F (add45 o u))
    (r : BMove 6 (sub45 o w) (sub45 o q) (sub45 o b) f) :
    BMove n w q b (add45 o f) := by
  have adj := r.2.1
  have diff := r.2.2.1
  have sep := r.2.2.2.1
  have safe := r.2.2.2.2
  refine ⟨boardFrom45 all (pack f r.1),by geoRect45,by geoRect45,by geoRect45,?_⟩
  rcases safe with h|h
  · exact Or.inl (by rw [h,addSub45])
  · right
    intro a
    have used := attackShift45 (sub45 o (0,0)) a
    have shift (u : P45) : add45 (sub45 o (0,0)) u=sub45 o u := by geoRect45
    simp only [shift,subAdd45] at used
    exact h used

theorem keepAt45 {n k : ℕ} {F : R45} {w q b : P45}
    (hold : Keep45 n (floors45 n F) q k w b) : floors45 n F b := by
  cases k with
  | zero => exact hold
  | succ k => exact hold.1

theorem keepKing45 {n k : ℕ} {F : R45} {w q b U : P45}
    (held : Keep45 n (floors45 n F) q (k+1) w b)
    (adj : KAdj w U) (diff : U≠q) (sep : Apart U b) :
    ∃ f, BMove n U q b f ∧ (f=q ∨ Keep45 n (floors45 n F) q k U f) :=
  held.2 U adj diff sep

private theorem liftHold45 {n k : ℕ} {F : R45} {o w q b : P45}
    (all : ∀ s, 0≤F s) (pack : ∀ u, OnBoard 6 u → floors45 n F (add45 o u))
    (held : Hold41 6 0 (sub45 o q) k (sub45 o w) (sub45 o b)) :
    Keep45 n (floors45 n F) q k w b := by
  have atSeat {z : P45} (d : OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.Edge 6 0 (sub45 o z)) :
      floors45 n F z := by
    have p : floors45 n F (add45 o (sub45 o z)) := pack _ (by geoRect45)
    simpa only [addSub45] using p
  induction k generalizing w b with
  | zero => exact atSeat held
  | succ k ih =>
    refine ⟨atSeat held.1,?_⟩
    intro U adj ne gap
    obtain ⟨f,move,answer⟩ := held.2 (sub45 o U) (adjSub45 adj) (neqSub45 ne) (apartSub45 gap)
    have r := bringReply45 all pack move
    rcases answer with cap|cap
    · exact ⟨add45 o f,r,Or.inl (by rw [cap,addSub45])⟩
    · have h := ih (w:=U) (b:=add45 o f) (by rw [subAdd45]; exact cap)
      exact ⟨add45 o f,r,Or.inr h⟩

/-- A portable 6x6 tile inside the NEW four-sided rectangle.
White and the new queen need not be on the fictitious board.
Only the selected Black responses are lifted. -/
theorem remount45 {n k : ℕ} {F : R45} {w q b : P45} (all : ∀ s, 0≤F s)
    (room : width45 n F) (deep : floors45 n (fun s=>F s+2) b)
    (different : q≠b) (apart : Apart w b) :
    ∃ f, BMove n w q b f ∧ (f=q ∨ Keep45 n (floors45 n F) q k w f) := by
  obtain ⟨o,p,pack⟩ := pickSquare45 room deep
  obtain ⟨f,m,r⟩ := OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.resetTwo
    (n:=6) (m:=0) (q:=sub45 o q) (b:=sub45 o b) (w:=sub45 o w)
    k (by decide) (by decide) (by simpa using p) (neqSub45 different) (apartSub45 apart)
  have real := bringReply45 all pack m
  rcases r with e|hold
  · exact ⟨_,real,Or.inl (by rw [e,addSub45])⟩
  · exact ⟨_,real,Or.inr (liftHold45 all pack (by rw [subAdd45]; exact hold))⟩

#print axioms remount45
#print axioms keepKing45
end OMA.S_oeis_a225551.SolLower45
