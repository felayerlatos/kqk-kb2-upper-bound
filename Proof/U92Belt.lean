import U91Base

namespace OMA.S_oeis_a225551.SolUpper92
open KnightRun Shared SolLower45 SolUpper91
open EdgeBridge (After)
open DeepArrival.FileMirror (rot rotateWin)

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 3500000

/-- The queen is NORTHWEST of the black king. The white king approaches
from the right, so either horizontal change reduces the interval. -/
structure Belt92 where
  i : ℤ
  x : ℤ
  v : ℤ
  face : Bool

def Belt92.w (a : Belt92) : P45 := (a.i,4)
def Belt92.q (a : Belt92) : P45 := (a.x,a.v)
def Belt92.b (a : Belt92) : P45 :=
  if a.face then (a.x+2,a.v-1) else (a.x+1,a.v-2)
def Belt92.D (a : Belt92) : ℤ := a.i-a.x
def Belt92.cost (a : Belt92) : ℤ := a.D+a.v
def Belt92.cross (a : Belt92) : Belt92 := {a with i:=a.i-1,face:=!a.face}
def Belt92.copy (a : Belt92) (d e : ℤ) : Belt92 :=
  {a with x:=a.x+d,v:=a.v-e}

def Belt92.fit (n : ℕ) (a : Belt92) : Prop :=
  5≤n ∧ 2≤a.x ∧ a.i<n ∧ 7≤a.D ∧ 2≤a.v ∧ a.v<n ∧ (a.face=false → 3≤a.v)

def Copy92 (a : Belt92) (d e : ℤ) : Prop :=
  (d=1 ∧ e=1) ∨ (a.face=true ∧ d=1 ∧ e=0) ∨ (a.face=false ∧ d=0 ∧ e=1)

def Bank92 (n k : ℕ) (a : Belt92) : Prop :=
  a.fit n ∧ a.v≤13 ∧ a.cost+10≤(k:ℤ)

/-- These inequalities guarantee room for the final local proof
without charging fictitious moves to a distant physical boundary. -/
def BayRoom92 (n : ℕ) (L R : ℤ) (a : Belt92) : Prop :=
  L≤a.x+7 ∧ a.i+R<n

theorem copyCoords92 {a : Belt92} {d e : ℤ} (h : Copy92 a d e) :
    (d=0 ∨ d=1) ∧ (e=0 ∨ e=1) ∧ 1≤d+e := by
  simp only [Copy92] at h
  omega

local macro "belt92" : tactic =>
  `(tactic| (simp [Belt92.w,Belt92.q,Belt92.b,Belt92.D,Belt92.cost,Belt92.cross,
    Belt92.copy,Belt92.fit,Bank92,Copy92,BayRoom92,OnBoard,KAdj,abs_le,Prod.ext_iff,
    DefenseLine] at * <;> omega))

/-- The supporting King is outside every ray to a neighboring Black
square. The only geometric change at the genuine bottom is legality. -/
theorem beltReplies92 {n : ℕ} {a : Belt92} {f : P45} (fit : a.fit n) :
    BMove n a.w a.q a.b f ↔ OnBoard n f ∧
      (f=a.cross.b ∨ ∃ d e, Copy92 a d e ∧ f=(a.copy d e).b) := by
  rcases a with ⟨i,x,v,s⟩
  rcases f with ⟨y,z⟩
  cases s
  · constructor
    · intro m
      have step := m.2.1
      have ne : (y,z)≠(x,v) := by belt92
      have clear : ¬DefenseLine (x,v) (y,z) := by
        intro line
        exact (m.2.2.2.2.resolve_left ne) (defense_attack_box line ne (Or.inl (by belt92)))
      refine ⟨m.1,?_⟩
      by_cases cr : y=x+2 ∧ z=v-1
      · exact Or.inl (by belt92)
      · exact Or.inr ⟨y-(x+1),v-2-z,by belt92,by belt92⟩
    · rintro ⟨on,eq|⟨d,e,use,eq⟩⟩
      · exact ⟨on,by belt92,by belt92,by belt92,Or.inr (centre_not_attacked (by belt92))⟩
      · exact ⟨on,by belt92,by belt92,by belt92,Or.inr (centre_not_attacked (by belt92))⟩
  · constructor
    · intro m
      have step := m.2.1
      have ne : (y,z)≠(x,v) := by belt92
      have clear : ¬DefenseLine (x,v) (y,z) := by
        intro line
        exact (m.2.2.2.2.resolve_left ne) (defense_attack_box line ne (Or.inl (by belt92)))
      refine ⟨m.1,?_⟩
      by_cases cr : y=x+1 ∧ z=v-2
      · exact Or.inl (by belt92)
      · exact Or.inr ⟨y-(x+2),v-1-z,by belt92,by belt92⟩
    · rintro ⟨on,eq|⟨d,e,use,eq⟩⟩
      · exact ⟨on,by belt92,by belt92,by belt92,Or.inr (centre_not_attacked (by belt92))⟩
      · exact ⟨on,by belt92,by belt92,by belt92,Or.inr (centre_not_attacked (by belt92))⟩

theorem beltLive92 {n : ℕ} {a : Belt92} (fit : a.fit n) :
    ∃ f,BMove n a.w a.q a.b f := by
  refine ⟨a.cross.b,(beltReplies92 fit).2 ⟨?_,Or.inl rfl⟩⟩
  rcases a with ⟨i,x,v,m⟩
  cases m <;> belt92

theorem beltNoTake92 {n : ℕ} {a : Belt92} {f : P45} (fit : a.fit n)
    (rep : BMove n a.w a.q a.b f) : f≠a.q := by
  have way := (beltReplies92 fit).1 rep
  rcases a with ⟨i,x,v,m⟩
  rcases f with ⟨p,q⟩
  rcases way with ⟨_,eq|⟨d,e,use,eq⟩⟩ <;> cases m <;> belt92

theorem cross92 {n k : ℕ} {a : Belt92} (bank : Bank92 n (k+1) a) (far : 8≤a.D)
    (notEdge : a.cross.b.2≠0) :
    WMove n a.w a.q a.cross.b a.cross.w a.cross.q ∧ Bank92 n k a.cross ∧
      a.cross.cost<a.cost := by
  rcases a with ⟨i,x,v,m⟩
  cases m
  all_goals
    refine ⟨Or.inl ⟨rfl,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;> belt92

theorem slide92 {n k : ℕ} {a : Belt92} {d e : ℤ} (bank : Bank92 n (k+1) a) (far : 8≤a.D)
    (way : Copy92 a d e) (notEdge : (a.copy d e).b.2≠0) :
    WMove n a.w a.q (a.copy d e).b (a.copy d e).w (a.copy d e).q ∧
      Bank92 n k (a.copy d e) ∧ (a.copy d e).cost<a.cost := by
  have c := copyCoords92 way
  refine ⟨Or.inr ⟨rfl,?_,?_,?_,?_⟩,?_,?_⟩
  · belt92
  · belt92
  · rcases a with ⟨i,x,v,m⟩
    cases m <;> belt92
  · refine ⟨(d,-e),?_,1,by decide,?_,?_⟩
    · rcases c with ⟨rfl|rfl,rfl|rfl,h⟩
      · omega
      · decide
      · decide
      · decide
    · belt92
    · intro j _ _
      omega
  · rcases a with ⟨i,x,v,m⟩
    cases m <;> belt92
  · belt92

/-- If Black touches South while the flank remains long, only the
relative distance to the post-seal end is billed, not the board width. -/
theorem beltSouth92 {n k : ℕ} {a : Belt92} {f : P45} (bank : Bank92 n k a)
    (rep : BMove n a.w a.q a.b f) (edge : f.2=0) : Win n k a.w a.q f := by
  have way := (beltReplies92 bank.1).1 rep
  rcases f with ⟨z,h⟩
  have zero : h=0 := edge
  subst h
  have geom : (a.v=2 ∨ a.v=3) ∧ a.x+1≤z ∧ z≤a.x+3 := by
    rcases a with ⟨i,x,v,m⟩
    rcases way with ⟨_,eq|⟨d,e,use,eq⟩⟩ <;> cases m <;> belt92
  clear way rep edge
  cases k with
  | zero => have h := bank.2.2; belt92
  | succ k =>
    let M : ℤ := (n:ℤ)-1
    have range : 0≤M-a.i ∧ M-a.i<n ∧ 3≤(4:ℤ) ∧ (4:ℤ)<n ∧
      2≤M-a.x ∧ M-a.x+2<n ∧ 0≤M-z ∧ M-z≤M-a.x-1 := by
      dsimp [M]
      exact (by belt92)
    have height : (4:ℤ)-1≤k := by belt92
    have yes := EdgeDeadline.variableEdge (n:=n) (k:=k) (i:=M-a.i)
      (h:=4) (u:=M-a.x) (r:=a.v) (x:=M-z) range geom.1 height
      (by
        intro p can
        have near := can.2.2.1
        have end_ := geom.2.2
        have lead : 7≤a.i-a.x := bank.1.2.2.2.1
        have funds : a.i-a.x+a.v+10≤((k+1:ℕ):ℤ) := bank.2.2
        constructor
        · intro bad
          omega
        · intro ok
          omega)
    have same (y : ℤ) : (n:ℤ)-1-(M-y)=y := by dsimp [M];omega
    simpa [rot,Belt92.w,Belt92.q,same] using rotateWin yes

/-- The quantifier is over every real Black reply on this exact
clock. A nonedge continuation strictly lowers D+v. -/
theorem beltNext92 {n k : ℕ} {L R : ℤ} {a : Belt92} {f : P45}
    (bank : Bank92 n (k+1) a) (room : BayRoom92 n L R a) (far : 8≤a.D)
    (rep : BMove n a.w a.q a.b f) :
    f≠a.q ∧ (Win n (k+1) a.w a.q f ∨
      ∃ c,c.b=f ∧ WMove n a.w a.q f c.w c.q ∧ Bank92 n k c ∧
        BayRoom92 n L R c ∧ c.cost<a.cost ∧ c.v≤a.v) := by
  refine ⟨beltNoTake92 bank.1 rep,?_⟩
  by_cases edge : f.2=0
  · exact Or.inl (beltSouth92 bank rep edge)
  · right
    rcases (beltReplies92 bank.1).1 rep with ⟨_,atCross|⟨d,e,use,atCopy⟩⟩
    · subst f
      obtain ⟨wm,funded,dec⟩ := cross92 bank far edge
      exact ⟨a.cross,rfl,wm,funded,by belt92,dec,by belt92⟩
    · subst f
      obtain ⟨wm,funded,dec⟩ := slide92 bank far use edge
      have steps := copyCoords92 use
      exact ⟨a.copy d e,rfl,wm,funded,by belt92,dec,by belt92⟩

/-- A finite-width bay is the only remaining continuation interface. -/
theorem beltToBay92 {n k : ℕ} {L R roof reserve : ℤ} {a : Belt92}
    (bank : Bank92 n k a) (room : BayRoom92 n L R a) (under : a.v≤roof)
    (extra : a.cost+reserve≤(k:ℤ))
    (finish : ∀ {j c},Bank92 n j c → BayRoom92 n L R c → c.v≤roof →
      c.cost+reserve≤(j:ℤ) → c.D=7 → After n j c.w c.q c.b) :
    After n k a.w a.q a.b := by
  induction k generalizing a with
  | zero => exfalso; belt92
  | succ k ih =>
    by_cases bay : a.D=7
    · exact finish bank room under extra bay
    · have far : 8≤a.D := by belt92
      refine ⟨Or.inr (beltLive92 bank.1),?_⟩
      intro f rep
      obtain ⟨nc,done|⟨c,where_,wm,budget,local_,lower,roof_⟩⟩ := beltNext92 bank room far rep
      · exact ⟨nc,done⟩
      · have tail := ih budget local_ (roof_.trans under) (by omega)
        refine ⟨nc,c.w,c.q,wm,?_⟩
        change After n k c.w c.q f
        simpa only [where_] using tail

#print axioms beltReplies92
#print axioms beltSouth92
#print axioms beltNext92
#print axioms beltToBay92
end OMA.S_oeis_a225551.SolUpper92
