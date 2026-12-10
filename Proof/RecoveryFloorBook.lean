import RecoveryFloorFrame
import U110Packed

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun SolUpper110
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 30000000
set_option maxRecDepth 12000

def floorBytes : ByteArray := (include_str "floor-book.txt").toUTF8
def floorHeadBytes : ByteArray := (include_str "floor-head.txt").toUTF8
def floorCount : ℕ := floorBytes.size / 48
def trit (a : ByteArray) (i : ℕ) : ℕ := digit110 a i+64*digit110 a (i+1)+4096*digit110 a (i+2)
def floorRead : ReadFloor := fun i =>
  let q := fun j=>digit110 floorBytes (48*i+j)
  let p := fun j=>((q j:ℤ)-12,(q (j+1):ℤ)-12)
  ⟨q 0,q 1,q 2,q 3,q 4,q 5,p 6,p 8,p 10,p 12,trit floorBytes (48*i+14),
    fun j=>trit floorBytes (48*i+17+3*j)⟩

def floorNeeded (y g j p c : ℤ) : Prop :=
  -p≤y ∧ c≠-p ∧ (g≠8 ∨ p=-1 ∧ c≤2)

instance (y g j p c : ℤ) : Decidable (floorNeeded y g j p c) := by unfold floorNeeded;infer_instance

def floorIx (y g j p c : ℤ) : ℕ :=
  trit floorHeadBytes (3*(((((y-1).toNat*4+(g-5).toNat)*9+(j+4).toNat)*3+(p+3).toNat)*10+(c-1).toNat))

def floorHeadReady (y g j p c : ℤ) : Prop :=
  let i := floorIx y g j p c
  let r := floorRead i
  0<i ∧ i<floorCount ∧ r.y=y ∧ r.w=(j,g) ∧ r.q=(c,p) ∧ (r.rank:ℤ)≤y+g+23 ∧
    r.east≤25 ∧ r.south≤25 ∧ (if c=10 then r.tag=1 ∧ r.west≤10 else r.west+c≤30)

instance (y g j p c : ℤ) : Decidable (floorHeadReady y g j p c) := by
  unfold floorHeadReady;infer_instance

def floorHeadsCheck : Bool :=
  (List.range 16).all fun a=>(List.range 4).all fun b=>(List.range 9).all fun j=>
    (List.range 3).all fun p=>(List.range 10).all fun c=>
      let y : ℤ := (a:ℤ)+1
      let g : ℤ := (b:ℤ)+5
      let x : ℤ := (j:ℤ)-4
      let q : ℤ := (p:ℤ)-3
      let h : ℤ := (c:ℤ)+1
      decide (floorNeeded y g x q h → floorHeadReady y g x q h)

def floorGraphCheck : Bool := (List.range floorCount).all fun i=>proofFloor floorRead floorCount (floorRead i)

theorem floorHeadsValid : floorHeadsCheck=true := by native_decide
theorem floorGraphValid : floorGraphCheck=true := by native_decide

attribute [local irreducible] floorRead floorCount floorIx floorBytes floorHeadBytes

theorem floorLookup {y g j p c : ℤ} (Y : 1≤y ∧ y≤16) (G : 5≤g ∧ g≤8)
    (J : -4≤j ∧ j≤4) (P0 : -3≤p ∧ p≤-1) (C : 1≤c ∧ c≤10)
    (needed : floorNeeded y g j p c) : floorHeadReady y g j p c := by
  let a := (y-1).toNat
  let b := (g-5).toNat
  let u := (j+4).toNat
  let v := (p+3).toNat
  let z := (c-1).toNat
  have A : a∈List.range 16 := by simp [a];omega
  have B : b∈List.range 4 := by simp [b];omega
  have U : u∈List.range 9 := by simp [u];omega
  have V : v∈List.range 3 := by simp [v];omega
  have Z : z∈List.range 10 := by simp [z];omega
  have t := floorHeadsValid
  unfold floorHeadsCheck at t
  have h := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp t a A) b B) u U) v V) z Z)
  have ay : (a:ℤ)+1=y := by dsimp [a];omega
  have bg : (b:ℤ)+5=g := by dsimp [b];omega
  have uj : (u:ℤ)-4=j := by dsimp [u];omega
  have vp : (v:ℤ)-3=p := by dsimp [v];omega
  have zc : (z:ℤ)+1=c := by dsimp [z];omega
  rw [ay,bg,uj,vp,zc] at h
  exact h needed

theorem floorApply {n k : ℕ} {x y g j p c : ℤ}
    (large : 75≤n) (X : 10≤x) (wide : x+c≥30) (xe : x+25≤n) (ye : y+25≤n)
    (Y : 1≤y ∧ y≤16) (G : 5≤g ∧ g≤8) (J : -4≤j ∧ j≤4)
    (P0 : -3≤p ∧ p≤-1) (C : 1≤c) (F : floorNeeded y g j p c)
    (cap : k≤n-3) (cash : y+g+23≤(k:ℤ)) :
    Win n k (shift110 x y (j,g)) (shift110 x y (c,p)) (shift110 x y zero110) := by
  let c0 := min c 10
  have H := floorLookup (c:=c0) Y G J P0 (by dsimp [c0];omega)
    (by unfold floorNeeded at F ⊢;dsimp [c0];omega)
  let i := floorIx y g j p c0
  let r := floorRead i
  change 0<i ∧ i<floorCount ∧ r.y=y ∧ r.w=(j,g) ∧ r.q=(c0,p) ∧
    (r.rank:ℤ)≤y+g+23 ∧ r.east≤25 ∧ r.south≤25 ∧
    (if c0=10 then r.tag=1 ∧ r.west≤10 else r.west+c0≤30) at H
  obtain ⟨_,I,Y0,W,Q,K,E,S,west⟩:=H
  have Room : floorRoom n x r := by
    unfold floorRoom
    by_cases s : c0=10
    · simp only [if_pos s] at west;omega
    · simp only [if_neg s] at west
      have same : c0=c := by dsimp [c0] at *;omega
      omega
  have extend : r.tag≠1 → c-c0=0 := by
    intro no
    have ne : c0≠10 := by intro p;simp only [if_pos p] at west;exact no west.1
    dsimp [c0] at *
    omega
  have all : ∀ i<floorCount, proofFloor floorRead floorCount (floorRead i)=true :=
    fun i h=>List.all_eq_true.mp floorGraphValid i (List.mem_range.mpr h)
  have rk : (floorRead i).rank≤k := by
    change r.rank≤k
    omega
  have work := floorTransfer floorRead floorCount all k (i:=i) (x:=x) (z:=c-c0) I
    rk cap Room (by dsimp [c0];omega) extend
  change Win n k (shift110 x r.y r.w) (shift110 x r.y (r.q.1+(c-c0),r.q.2)) (shift110 x r.y zero110) at work
  rw [Y0,W,Q] at work
  simpa using work

#print axioms floorApply
end OMA.S_oeis_a225551.NearWestRecovery
