import U112Core
import U103Wall

namespace OMA.S_oeis_a225551.SolUpper112
open KnightRun Shared SolUpper103 SolUpper110 SolUpper111
open EdgeBridge (After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000

def first112 : List P := [(-1,0),(-1,1),(0,1),(1,0),(1,1)]
def settle112 (d : P) : P := (d.1+2-d.2,-1)

/-- Both queens' slides are away from the two king ranks. The first
vertical slide has no blocker because of its file, not because of
an artificial window. -/
theorem lowerCurtain112 {n : ℕ} {x y c h j : ℤ} (room : room112 n x y)
    (lag : |j|≤1) (far : 8≤c) (roof : 1≤h) (col : x+c<n) :
    WMove n (shift110 x y (j,5)) (shift110 x y (c,h)) (shift110 x y zero110)
      (shift110 x y (j,5)) (shift110 x y (c,-1)) := by
  simp only [room112,abs_le] at room lag
  right
  refine ⟨rfl,by simp [OnBoard,shift110];omega,?_,?_,?_⟩
  · simp [shift110,Prod.ext_iff] <;> omega
  · simp [shift110,zero110,Prod.ext_iff] <;> omega
  · refine ⟨(0,-1),by decide,(h+1).toNat,by omega,?_,?_⟩
    · simp [shift110,Prod.ext_iff] <;> omega
    · intro l lo hi
      simp [shift110,zero110,Prod.ext_iff]
      omega

/-- Exact five replies after the far file puts the queen on rank
minus one. Black cannot move down through that rank. -/
theorem firstCurtain112 {n : ℕ} {x y c j : ℤ} (room : room112 n x y)
    (far : 8≤c) (d : P) :
    BMove n (shift110 x y (j,5)) (shift110 x y (c,-1)) (shift110 x y zero110)
      (shift110 x y d) ↔ d∈first112 := by
  rcases d with ⟨f,g⟩
  have room' := room
  simp only [room112] at room'
  constructor
  · rintro ⟨ob,adj,_,_,safe⟩
    have nd : shift110 x y (f,g)≠shift110 x y (c,-1) := by
      simp [KAdj,abs_le,zero110,shift110,Prod.ext_iff] at adj ⊢;omega
    have go : g≠-1 := by
      intro hg
      have ray : DefenseLine (shift110 x y (c,-1)) (shift110 x y (f,g)) := by
        simp [DefenseLine,shift110,hg]
      have attack := defense_attack_box (wk:=shift110 x y (j,5)) ray nd
        (Or.inr (by simp [shift110,hg]))
      exact (safe.resolve_left nd) attack
    simp [first112,Prod.ext_iff]
    simp [KAdj,abs_le,shift110,zero110,Prod.ext_iff] at adj
    omega
  · intro md
    have h : -1≤f ∧ f≤1 ∧ 0≤g ∧ g≤1 ∧ (f≠0 ∨ g≠0) := by
      simp [first112,Prod.ext_iff] at md
      omega
    refine ⟨?_,?_,?_,?_,Or.inr ?_⟩
    · simp [OnBoard,shift110];omega
    · simp [KAdj,shift110,zero110,Prod.ext_iff,abs_le];omega
    · simp [shift110,Prod.ext_iff] <;> omega
    · simp [KAdj,shift110,Prod.ext_iff,abs_le];omega
    · apply centre_not_attacked
      simp [DefenseLine,shift110];omega

theorem relineCurtain112 {n : ℕ} {x y c j : ℤ} (room : room112 n x y)
    (far : 8≤c) {d : P} (allowed : d∈first112) :
    WMove n (shift110 x y (j,5)) (shift110 x y (c,-1)) (shift110 x y d)
      (shift110 x y (j,5)) (shift110 x y (settle112 d)) := by
  rcases d with ⟨f,g⟩
  have ss := room
  simp only [room112] at ss
  have h : -1≤f ∧ f≤1 ∧ 0≤g ∧ g≤1 := by
    simp [first112,Prod.ext_iff] at allowed
    omega
  -- Both kings lie above this rank, so the segment is unobstructed.
  right
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp [OnBoard,shift110,settle112];omega
  · simp [shift110,settle112,Prod.ext_iff] <;> omega
  · simp [shift110,settle112,Prod.ext_iff] <;> omega
  · refine ⟨(-1,0),by decide,(c-(f+2-g)).toNat,by omega,?_,?_⟩
    · simp [shift110,settle112,Prod.ext_iff] <;> omega
    · intro l lh hl
      simp [shift110,Prod.ext_iff]
      omega

/-- An external two-turn tactic. The concrete response table may
have a final one-move patch, but the thread never gets added time. -/
theorem farCurtain112 {n k : ℕ} {x y c h j : ℤ}
    (space : room112 n x y) (lag : |j|≤1) (far : 8≤c) (roof : 1≤h) (col : x+c<n)
    (cap : k≤n-1) (north : 2*y≤(k:ℤ)) (west : 2*x+11≤(k:ℤ))
    (reply : P→P→Plan112 1)
    (checked : ∀ d∈first112,
      checkMenu112 (j,5) (settle112 d) d
        (fun f => audit112 1 (-2) 9 (j,5) (settle112 d) f (reply d f))=true) :
    Win n k (shift110 x y (j,5)) (shift110 x y (c,h)) (shift110 x y zero110) := by
  let m := k-2
  have sp := space
  simp only [room112] at sp
  have k0 : k=m+1+1 := by dsimp [m];omega
  rw [k0]
  refine ⟨_,_,lowerCurtain112 space lag far roof col,?_,?_⟩
  · exact Or.inr ⟨shift110 x y (-1,0),
      (firstCurtain112 space (j:=j) far (-1,0)).2 (by decide)⟩
  · intro z valid
    obtain ⟨d,rfl⟩ := unshift110 x y z
    have use := (firstCurtain112 space (j:=j) far d).1 valid
    have bounds : box112 2 d := by
      rcases d with ⟨f,g⟩
      simp [first112,Prod.ext_iff] at use
      simp [box112];omega
    have no : d≠(c,-1) := by
      rcases d with ⟨f,g⟩
      simp [box112] at bounds
      simp [Prod.ext_iff];omega
    refine ⟨fun e=>no (shiftInj110.mp e),?_⟩
    exact checkedExternal112 (d:=1) (k:=m) space bounds
      (by dsimp [m];omega) (by dsimp [m];omega)
      (by dsimp [m];omega) (by dsimp [m];omega)
      (relineCurtain112 space far use) (checked d use)

#print axioms firstCurtain112
#print axioms farCurtain112
end OMA.S_oeis_a225551.SolUpper112
