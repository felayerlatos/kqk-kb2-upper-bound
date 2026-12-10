import L83NE
import L83DropWest

namespace OMA.S_oeis_a225551.SolLower84
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61
  SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower73 SolLower82 SolLower83

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1050000

def fit4_84 (p : P45) : Prop :=
  -4≤p.1 ∧ p.1≤4 ∧ -4≤p.2 ∧ p.2≤4

instance (p : P45) : Decidable (fit4_84 p) := by unfold fit4_84; infer_instance

def along84 (d : P45) (s : ℕ) : P45 := (1+(s:ℤ)*d.1,(s:ℤ)*d.2)
def nearWhite84 : P45 := (-2,1)
def northSeat84 : P45 := (0,3)
def shelteredQ84 : P45 := (-1,2)

local macro "g84n" : tactic =>
  `(tactic| (simp [loc72,pt71,diagC69,add45,sub45,OnBoard,KAdj,Apart,close57,abs_le,
     Prod.ext_iff,DefenseLine,sideDist42,uf71,floors45,fit4_84,along84,
     nearWhite84,northSeat84,shelteredQ84,width45] at * <;> omega))

abbrev Entry84 := P45 × List P45

def tiles84 : List Entry84 :=
  [((-1,3),[(-1,3),(0,3),(-1,4),(0,4)]),
   ((0,2),[(-1,1),(0,1),(-1,2),(0,2)]),
   ((1,2),[(1,2),(2,2),(1,3),(2,3)]),
   ((1,3),[(0,3),(1,3),(0,4),(1,4)]),
   ((-1,3),[(-2,2),(-1,2),(-2,3),(-1,3)]),
   ((-1,3),[(-2,3),(-1,3),(-2,4),(-1,4)]),
   ((1,2),[(1,1),(2,1),(1,2),(2,2)]),
   ((-1,3),[(-2,2),(-3,2),(-3,3),(-1,3),(-2,4),(-1,4)]),
   ((-1,4),[(-2,2),(-1,2),(-2,3),(0,3),(-1,4),(0,4)])]

def takes84 (q : P45) : Prop := KAdj northSeat84 q ∧ ¬close57 q nearWhite84
instance (q : P45) : Decidable (takes84 q) := by unfold takes84; infer_instance

def goodTile84 (q : P45) (t : Entry84) : Bool :=
  decide (KAdj northSeat84 t.1 ∧ ¬close57 t.1 nearWhite84 ∧ t.1∈t.2) &&
    (t.2.all (fun x => decide (fit4_84 x)) && reserveCheck69 q t.2)

def menu84 (q : P45) : Bool :=
  decide (takes84 q ∨ q=shelteredQ84) || tiles84.any (goodTile84 q)

structure Tile84 (q : P45) (f : P45) (R : List P45) : Prop where
  hop : KAdj northSeat84 f
  safe : ¬close57 f nearWhite84
  mem : f∈R
  fit : ∀ p∈R, fit4_84 p
  static : Static61 q R

theorem menuSound84 {q : P45} (h : menu84 q=true) :
    takes84 q ∨ q=shelteredQ84 ∨ ∃ f R, Tile84 q f R := by
  rcases Bool.or_eq_true_iff.mp h with hit|pane
  · rcases of_decide_eq_true hit with yes|exactQ
    · exact Or.inl yes
    · exact Or.inr (Or.inl exactQ)
  · obtain ⟨t,_,valid⟩ := List.any_eq_true.mp pane
    have ls := Bool.and_eq_true_iff.mp valid
    obtain ⟨a,b,mem⟩ := of_decide_eq_true ls.1
    have sub := Bool.and_eq_true_iff.mp ls.2
    exact Or.inr (Or.inr ⟨_,_,⟨a,b,mem,fun p hp => of_decide_eq_true (List.all_eq_true.mp sub.1 p hp),
      reserveCertified69 sub.2⟩⟩)

theorem raySmall84 {d : P45} {s : ℕ} (hd : d∈dirs) (lo : 1≤s) (hi : s≤10) :
    takes84 (along84 d s) ∨ along84 d s=shelteredQ84 ∨ ∃ f R, Tile84 (along84 d s) f R := by
  have data : dirs.all (fun d => (List.range 10).all (fun t => menu84 (along84 d (t+1))))=true := by decide
  have row := List.all_eq_true.mp data d hd
  have h := List.all_eq_true.mp row (s-1) (List.mem_range.mpr (by omega))
  have e : s-1+1=s := by omega
  rw [e] at h
  exact menuSound84 h

/-- For a later point of any sliding ray, the attack lines on
the whole 9x9 working box are exactly those of its tenth point. -/
theorem alongLong84 {d p : P45} {s : ℕ} (hd : d∈dirs) (lo : 10≤s) (pFit : fit4_84 p) :
    DefenseLine (along84 d s) p ↔ DefenseLine (along84 d 10) p := by
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> g84n

theorem anyRay84 {d : P45} {s : ℕ} (hd : d∈dirs) (lo : 1≤s) :
    takes84 (along84 d s) ∨ along84 d s=shelteredQ84 ∨ ∃ f R, Tile84 (along84 d s) f R := by
  by_cases close : s≤10
  · exact raySmall84 hd lo close
  · have data : dirs.all (fun d => decide (¬takes84 (along84 d 10) ∧ along84 d 10≠shelteredQ84))=true := by
      decide
    obtain ⟨no,nq⟩ := of_decide_eq_true (List.all_eq_true.mp data d hd)
    rcases raySmall84 hd (s:=10) (by decide) (by decide) with eat|hit|⟨f,R,t⟩
    · exact (no eat).elim
    · exact (nq hit).elim
    · have held : Static61 (along84 d s) R := by
        refine ⟨?_,t.static.2⟩
        intro p hp ray
        exact t.static.1 p hp ((alongLong84 hd (by omega) (t.fit p hp)).mp ray)
      exact Or.inr (Or.inr ⟨f,R,⟨t.hop,t.safe,t.mem,t.fit,held⟩⟩)

/-- From the one nonfar point, every reachable Queen relocation
either remounts depth L-4 or is exactly the sheltered check. -/
theorem nearQueen84 {l k : ℕ} {Q : P45} (big : 9≤l)
    (m : WMove (2*l+1) (loc72 l nearWhite84) (dropQ83 l) (loc72 l northSeat84)
      (loc72 l nearWhite84) Q) :
    Q=loc72 l shelteredQ84 ∨
      Mount68 (2*l+1) k (uf71 ((l:ℤ)-4)) (loc72 l nearWhite84) Q (loc72 l northSeat84) := by
  have queen := m.resolve_left (fun x=>x.2.2.1.1 rfl)
  have onKing := queen.2.1
  obtain ⟨d,hd,t,lo,eq,_⟩ := queen.2.2.2.2
  have same : Q=loc72 l (along84 d t) := by
    rw [eq]
    simp [dropQ83,along84,loc72,diagC69,add45,Prod.ext_iff]
    omega
  rcases anyRay84 hd lo with take|special|⟨f,R,tiles⟩
  · right
    have both := take.1
    have notNear := take.2
    have hop : KAdj (loc72 l northSeat84) Q := by rw [same];g84n
    have sep : ¬close57 Q (loc72 l nearWhite84) := by rw [same];g84n
    have r : BMove (2*l+1) (loc72 l nearWhite84) Q (loc72 l northSeat84) Q :=
      ⟨onKing,hop,by g84n,by g84n,Or.inl rfl⟩
    exact ⟨Q,r,Or.inl rfl⟩
  · exact Or.inl (same.trans (congrArg (loc72 l) special))
  · right
    have floor (p : P45) (hp : p∈R) : floors45 (2*l+1) (uf71 ((l:ℤ)-4)) (loc72 l p) := by
      have window := tiles.fit p hp
      intro s
      cases s <;> g84n
    have this := tiles.fit f tiles.mem
    have on : OnBoard (2*l+1) (loc72 l f) := by g84n
    have good := tiles.safe
    have sep : ¬close57 (loc72 l f) (loc72 l nearWhite84) := by g84n
    have rep := replyLocal83 on tiles.hop sep (tiles.static.1 f tiles.mem)
    refine ⟨loc72 l f,same.symm ▸ rep.1,Or.inr ?_⟩
    rw [same]
    exact keepTranslated71 (by intro a;g84n) tiles.static floor tiles.mem

#print axioms anyRay84
#print axioms nearQueen84
end OMA.S_oeis_a225551.SolLower84
