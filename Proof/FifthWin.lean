import FifthBook
import NearWestEntry

namespace OMA.S_oeis_a225551.NearWestFifth
open KnightRun SolUpper98 SolUpper110 SolUpper112 NearWestTrial
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
set_option linter.unnecessarySeqFocus false

def fifthLookup : EntryIndexNW := fun x _h j d f => fifthId x.toNat j d f

theorem fifthTransferCheck {x : ℕ} (hx : 1≤x ∧ x≤9)
    {j : ℤ} (hj : |j|≤1) : entryCheckNW fifthRows NFifth fifthLookup x 5 j=true := by
  apply List.all_eq_true.mpr
  intro d hd
  have a := fifthEntryVerified hx hj hd
  have hb : fifthSecond x j d = secondMenuNW x 5 j d := rfl
  rw [fifthCheckedEntry, hb] at a
  change ((! (secondMenuNW x 5 j d).isEmpty) &&
      (secondMenuNW x 5 j d).all (fun f => decide (dockOKNW fifthRows NFifth
        (fifthLookup x 5 j d f) x 5 j d f))) = true
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at a ⊢
  refine ⟨a.1,?_⟩
  intro f fm
  have link := a.2 f fm
  simp only [fifthLink] at link
  obtain ⟨idx,nc,xfl,ww,qq,rk⟩ := link
  have ideq : fifthLookup x 5 j d f = fifthId x j d f := by
    simp only [fifthLookup,Int.toNat_natCast]
  unfold dockOKNW
  rw [ideq]
  exact ⟨idx,nc,xfl,ww,qq,by exact_mod_cast rk⟩

/-- Fifth pre-cut rank, one to nine from the real west edge.
All legal replies, including those that touch file zero, are covered.
The shorter selected strategy bound is in White turns, not plies. -/
theorem fifthNearWest {s x : ℕ} (size : 36≤s) (hx : 1≤x ∧ x≤9)
    {i : ℤ} (near : |i-(x:ℤ)|≤1) :
    Win (2*s+3) (2*x+7) (i,(s:ℤ)+1) ((s:ℤ)+3,s) (x,(s:ℤ)-5) := by
  let y : ℤ := (s:ℤ)-5
  let c : ℤ := (s:ℤ)+3-x
  let j : ℤ := i-x
  have j1 : |j|≤1 := near
  have h := cutSoundNW fifthRows NFifth fifthRowsVerified fifthLookup
    (n:=2*s+3) (x:=x) (y:=y) (c:=c) (h:=5) (j:=j)
    (by omega) (by omega) (by dsimp [c];omega) (by decide) j1
    (by dsimp [c];omega) (by dsimp [y];omega) (by dsimp [y];omega)
    (fifthTransferCheck hx j1)
  convert h using 1 <;>
    (try simp [shift110,zero110,Prod.ext_iff,y,c,j]) <;> omega

theorem fifthOriginalClock {s x : ℕ} (size : 36≤s) (hx : 1≤x ∧ x≤9)
    {i : ℤ} (near : |i-(x:ℤ)|≤1) :
    Win (2*s+3) (2*s) (i,(s:ℤ)+1) ((s:ℤ)+3,s) (x,(s:ℤ)-5) := by
  exact liftBudget (fifthNearWest size hx near) (by omega)

theorem fifthBoard98 {t : ℕ} (size : 38≤t) {i x : ℤ} (hx : 1≤x ∧ x≤9)
    (near : |i-x|≤1) : Win (board98 t) (2*t-4) (i,(t:ℤ)-1)
      ((t:ℤ)+1,(t:ℤ)-2) (x,(t:ℤ)-7) := by
  have xo : (x.toNat:ℤ)=x := by omega
  have a := fifthOriginalClock (s:=t-2) (x:=x.toNat) (by omega)
    (by omega) (by simpa only [xo] using near)
  have tt : 2≤t := by omega
  convert a using 1 <;> (try simp [board98, xo, Prod.ext_iff, Nat.cast_sub tt]) <;> omega

#print axioms fifthTransferCheck
#print axioms fifthNearWest
#print axioms fifthOriginalClock
#print axioms fifthBoard98
end OMA.S_oeis_a225551.NearWestFifth
