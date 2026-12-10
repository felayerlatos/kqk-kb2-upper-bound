import L88Corner
import L87Wing

namespace OMA.S_oeis_a225551.SolLower88
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower57 SolLower61
  SolLower68 SolLower69 SolLower71 SolLower72 SolLower81 SolLower86 SolLower87
open private legalOff57 from L57Vane

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def CornerRoom88 (n : ℕ) (O : P45) (F : R45) : Prop :=
  F .west=O.1 ∧ F .south=O.2 ∧
  F .east+5≤(n:ℤ)-1-O.1 ∧ F .north+5≤(n:ℤ)-1-O.2 ∧ ∀ s,2≤F s

local macro "g88e" : tactic =>
  `(tactic| (simp [CornerRoom88,OnBoard,KAdj,Apart,abs_le,close57,Prod.ext_iff,shapeQ81,
    add45,sub45,sideDist42,floors45,width45,farK68,DefenseLine,Stock68,dec68] at * <;> omega))

/-- If Black chooses the exact corner d=(0,0), White can force
a cheap-defeating shot. This is an interface failure, not mate,
and has no dependence on the remote true edges. -/
theorem badCornerFloor88 {n k : ℕ} {O : P45} {F : R45} {a : Option Side42}
    (room : CornerRoom88 n O F) (need : 1≤k) (other : a≠some .south) :
    ¬Mount68 n k (dec68 F a) (add45 O (-2,0)) (add45 O (2,1)) O := by
  rintro ⟨f,move,held⟩
  have zero : add45 O (0,0)=O := by g88e
  have move' : BMove n (add45 O (-2,0)) (add45 O (2,1)) (add45 O (0,0)) f := by rwa [zero]
  have q := classifyLocal69 (by decide : replies69 (-2,0) (2,1) (0,0) [(1,-1)]=true) move'
  simp at q
  have exactF : f=add45 O (1,-1) := by rw [←q,addSub61]
  subst f
  have safe := held.resolve_left (by g88e)
  cases k with
  | zero => omega
  | succ k =>
    have walk : KAdj (add45 O (-2,0)) (add45 O (-1,-1)) := by g88e
    obtain ⟨f,r,h⟩ := keepKing45 safe walk (by g88e) (by g88e)
    have bad := classifyLocal69 (by decide : replies69 (-1,-1) (2,1) (1,-1) [(1,-2)]=true) r
    simp at bad
    have eq : f=add45 O (1,-2) := by rw [←bad,addSub61]
    have noc : f≠add45 O (2,1) := by rw [eq];g88e
    have out := keepAt45 (h.resolve_left noc) .south
    rw [eq] at out
    change dec68 F a .south≤sideDist42 n .south (add45 O (1,-2)) at out
    have f0 : dec68 F a .south=O.2-1 := by simp [dec68,other,room.2.1]
    have f1 : sideDist42 n .south (add45 O (1,-2))=O.2-2 := by simp [sideDist42,add45] <;> omega
    rw [f0,f1] at out
    omega

def escapeWing88 : List P45 := [(2,2),(2,3),(3,2),(3,3)]

/-- The earlier reply can instead keep TWO layers on all faces
in a four-square box. White may take arbitrarily many actual
King turns on the old Queen, but its first later Queen again
has ordinary price. This is a genuine seat change, not a price
relabeling at the bad corner. -/
theorem avoidBadDouble88 {n k : ℕ} {O : P45} {F : R45}
    (room : CornerRoom88 n O F) :
    BMove n (add45 O (-2,0)) (add45 O (-2,1)) (add45 O (1,1)) (add45 O (2,2)) ∧
    add45 O (2,2)≠add45 O (-2,1) ∧
    Keep45 n (floors45 n (fun s=>F s+2)) (add45 O (-2,1))
      k (add45 O (-2,0)) (add45 O (2,2)) := by
  have nonneg (s : Side42) : 0≤F s+2 := by have h := room.2.2.2.2 s;omega
  have fit (z : P45) (mem : z∈escapeWing88) : floors45 n (fun s=>F s+2) (add45 O z) := by
    simp [escapeWing88] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> g88e
  have wing : Static61 (-2,1) escapeWing88 := reserveCertified69 (by decide)
  have hold := keepTranslated71 (k:=k) (w:=add45 O (-2,0)) nonneg wing fit (by decide : ((2,2):P45)∈escapeWing88)
  have on : OnBoard n (add45 O (2,2)) := by
    have west := room.2.2.2.2 .west
    have south := room.2.2.2.2 .south
    have east := room.2.2.2.2 .east
    have north := room.2.2.2.2 .north
    g88e
  have leg := legalOff57 (b:=add45 O (1,1)) (w:=add45 O (-2,0)) (q:=add45 O (-2,1))
    on (by g88e) (by g88e) (by g88e)
  exact ⟨leg.1,leg.2,hold⟩

theorem saturatedSouth88 {z p : ℕ} {M F R : R45}
    (sat : Sat72 R z p .south) :
    ¬Bill68 M F (bump68 R .south) (z+1) p := by
  intro b
  have u := (b.2.1 .south).2
  simp [Sat72,bump68] at sat u
  omega

theorem firstUnitNotPaid88 : tick88 (.active none (cap88 1)) .paid=none := by decide

#print axioms badCornerFloor88
#print axioms avoidBadDouble88
#print axioms saturatedSouth88
end OMA.S_oeis_a225551.SolLower88
