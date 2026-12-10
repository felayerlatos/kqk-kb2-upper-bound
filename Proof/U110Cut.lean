import U110Frame

namespace OMA.S_oeis_a225551.SolUpper110
open EdgeBridge (near neighbors neighbor_ok)
set_option linter.unnecessarySeqFocus false

theorem menuSat110 {x y a b : ℤ} {w q k z : P}
    (floor : 1≤x+k.1 ∧ 1≤y+k.2 ∧ 1≤a+k.1 ∧ 1≤b+k.2) :
    z∈menu110 x y w q k ↔ z∈menu110 a b w q k := by
  simp only [menu110,List.mem_filter]
  have all (h : z ∈ neighbors k) : floors110 x y z = true ∧ floors110 a b z = true := by
    have s := neighbor_ok.mp h
    simp only [near,decide_eq_true_eq,abs_le] at s
    simp only [floors110,decide_eq_true_eq]
    omega
  constructor
  · rintro ⟨inList,more⟩
    obtain ⟨h,i⟩ := all inList
    exact ⟨inList,by simpa [h,i] using more⟩
  · rintro ⟨inList,more⟩
    obtain ⟨h,i⟩ := all inList
    exact ⟨inList,by simpa [h,i] using more⟩

structure Fork110 where
  w : P
  q : P
  b : P
  u : P
  v : P
  small : List P
  large : List P

def same110 (s t : List P) : Bool := s.all (fun d => decide (d∈t)) && t.all (fun d => decide (d∈s))

theorem sameSpec110 {s t : List P} (h : same110 s t=true) (z : P) : z∈s ↔ z∈t := by
  simp only [same110,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1 z,h.2 z⟩

def checkFork110 (f : Fork110) : Bool :=
  geomWhite110 f.w f.q f.b f.u f.v &&
  decide (0≤f.b.1 ∧ f.b.1≤12 ∧ f.b.2=0) &&
  decide (0≤f.u.1 ∧ f.u.1≤12 ∧ 0≤f.u.2 ∧ f.u.2≤12) &&
  decide (0≤f.v.1 ∧ f.v.1≤12 ∧ 0≤f.v.2 ∧ f.v.2≤12) &&
  same110 (menu110 0 0 f.u f.v f.b) f.small &&
  same110 (menu110 1 1 f.u f.v f.b) f.large &&
  decide (f.small ≠ f.large)

def forks110 : List Fork110 := [
  ⟨(3,8),(7,4),(5,0),(3,8),(7,1),[(4,0)],[(4,-1),(4,0),(6,-1)]⟩,
  ⟨(3,8),(7,4),(6,0),(3,8),(10,1),[(5,0),(7,0)],[(5,-1),(5,0),(6,-1),(7,-1),(7,0)]⟩,
  ⟨(3,8),(7,4),(4,0),(3,8),(7,1),[(3,0),(5,0)],[(3,-1),(3,0),(4,-1),(5,0)]⟩,
  ⟨(4,9),(5,2),(4,0),(3,8),(5,2),[(3,1)],[(3,-1),(3,1),(4,-1)]⟩,
  ⟨(4,9),(5,2),(2,0),(3,8),(5,2),[(1,0),(1,1),(2,1),(3,1)],[(1,-1),(1,0),(1,1),(2,1),(3,-1),(3,1)]⟩,
  ⟨(4,9),(5,2),(1,0),(3,8),(5,2),[(0,0),(0,1),(1,1),(2,0),(2,1)],[(0,-1),(0,0),(0,1),(1,-1),(1,1),(2,0),(2,1)]⟩,
  ⟨(3,8),(7,3),(6,0),(3,8),(9,1),[(5,0),(7,0)],[(5,-1),(5,0),(6,-1),(7,0)]⟩,
  ⟨(3,8),(7,3),(5,0),(3,8),(7,1),[(4,0)],[(4,-1),(4,0),(6,-1)]⟩,
  ⟨(3,8),(7,2),(4,0),(3,8),(6,1),[(3,0)],[(3,-1),(3,0),(5,-1)]⟩,
  ⟨(3,8),(7,2),(6,0),(3,8),(8,1),[(5,0)],[(5,-1),(5,0),(7,-1)]⟩,
  ⟨(3,8),(7,3),(2,0),(3,8),(5,1),[(1,0),(3,0)],[(1,-1),(1,0),(2,-1),(3,0)]⟩,
  ⟨(3,8),(7,3),(3,0),(3,8),(5,1),[(2,0)],[(2,-1),(2,0),(4,-1)]⟩]

private theorem forkTable110 : forks110.all checkFork110 = true := by decide

/-- The twelve newly branching positions of the sixth white round.
The table proof is independent of the BFS used to discover these rows. -/
theorem firstForkMenus110 {f : Fork110} (listed : f∈forks110)
    {a : ℕ} (ha : 4≤a) :
    let d : ℤ := 2*(a:ℤ)-8
    let t := shift110 d d
    WMove (8*a+7) (t f.w) (t f.q) (t f.b) (t f.u) (t f.v) ∧
    ∀ z : P, BMove (8*a+7) (t f.u) (t f.v) (t f.b) (t z) ↔
      z∈(if a=4 then f.small else f.large) := by
  dsimp only
  let d : ℤ := 2*(a:ℤ)-8
  have dh : 0≤d := by unfold d;omega
  have h := List.all_eq_true.mp forkTable110 f listed
  simp only [checkFork110,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨step,boundB⟩,boundU⟩,boundV⟩,sm⟩,lg⟩,_⟩
  change WMove _ (shift110 d d f.w) (shift110 d d f.q) (shift110 d d f.b)
    (shift110 d d f.u) (shift110 d d f.v) ∧ _
  refine ⟨whiteShift110 (by simp [OnBoard,shift110];dsimp [d];omega)
    (by simp [OnBoard,shift110];dsimp [d];omega) step,?_⟩
  intro z
  change BMove _ (shift110 d d f.u) (shift110 d d f.v) (shift110 d d f.b) (shift110 d d z) ↔ _
  rw [← blackShift110 (by dsimp [d];omega)]
  by_cases eq : a=4
  · have zero : d=0 := by simp [d,eq]
    simpa [zero,eq] using sameSpec110 sm z
  · have pos : 1≤d := by dsimp [d];omega
    rw [if_neg eq,menuSat110 (x:=d) (y:=d) (a:=1) (b:=1) (by omega)]
    exact sameSpec110 lg z

#print axioms firstForkMenus110
end OMA.S_oeis_a225551.SolUpper110
