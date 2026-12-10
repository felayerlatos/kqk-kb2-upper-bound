import NearWestEntry
import U110Packed

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper110
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def nearWestBytes : ByteArray := (include_str "nearwest-book.txt").toUTF8
def nearWestEntryBytes : ByteArray := (include_str "nearwest-entry.txt").toUTF8
def nearWestRows : Read110 := read110 nearWestBytes
def nearWestCount : ℕ := 3997

def nearWestLookup : EntryIndexNW := fun x h j d f =>
  let idx := ((((x-1).toNat*2+(h-3).toNat)*3+(j+1).toNat)*9+slot110 d)*9+slot110 (minus110 f d)
  let a := digit110 nearWestEntryBytes (3*idx)
  let b := digit110 nearWestEntryBytes (3*idx+1)
  let c := digit110 nearWestEntryBytes (3*idx+2)
  a+64*b+4096*c

def checkedNearWest : Bool :=
  decide (nearWestBytes.size=44*nearWestCount ∧ nearWestEntryBytes.size=3*8*2*3*9*9) &&
  (List.range nearWestCount).all (tailCheckNW nearWestRows nearWestCount) &&
  ([1,2,3,4,5,6,7,8] : List ℤ).all (fun x =>
    ([3,4] : List ℤ).all fun h =>
      ([-1,0,1] : List ℤ).all fun j => entryCheckNW nearWestRows nearWestCount nearWestLookup x h j)

/-- Only this concrete finite data is evaluated natively. -/
theorem nearWestPacked : checkedNearWest=true := by native_decide

theorem nearWestChecked : ∀ j<nearWestCount, tailCheckNW nearWestRows nearWestCount j=true := by
  intro j r
  have h := nearWestPacked
  simp only [checkedNearWest,Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.1.2 j (List.mem_range.mpr r)

theorem nearWestEntryChecked {x h j : ℤ} (x0 : 1≤x) (x8 : x≤8) (h0 : h=3 ∨ h=4)
    (j0 : |j|≤1) : entryCheckNW nearWestRows nearWestCount nearWestLookup x h j=true := by
  have a := nearWestPacked
  simp only [checkedNearWest,Bool.and_eq_true] at a
  have X : x∈([1,2,3,4,5,6,7,8] : List ℤ) := by simp;omega
  have H : h∈([3,4] : List ℤ) := by simpa using h0
  have J : j∈([-1,0,1] : List ℤ) := by simp [abs_le] at j0;simp;omega
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp a.2 x X) h H) j J

#print axioms nearWestPacked
#print axioms nearWestChecked
#print axioms nearWestEntryChecked
end OMA.S_oeis_a225551.NearWestTrial
