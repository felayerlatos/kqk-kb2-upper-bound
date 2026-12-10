import NearWestCore
import U110Packed
import U112Curtain

namespace OMA.S_oeis_a225551.NearWestFifth
open KnightRun SolUpper110 SolUpper112 NearWestTrial
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unnecessarySeqFocus false

def fifthBytes : ByteArray := (include_str "fifth-book.txt").toUTF8
def fifthLinkBytes : ByteArray := (include_str "fifth-links.txt").toUTF8

def NFifth : ℕ := 6275
def fifthRows : Read110 := read110 fifthBytes

def fifthId (x : ℕ) (j : ℤ) (d f : P) : ℕ :=
  let r := ((((x-1)*3+(j+1).toNat)*81)+9*slot110 d+slot110 (minus110 f d))*3
  digit110 fifthLinkBytes r + 64*digit110 fifthLinkBytes (r+1) +
    4096*digit110 fifthLinkBytes (r+2)

def fifthLink (x : ℕ) (j : ℤ) (d f : P) : Prop :=
  let id := fifthId x j d f
  let r := fifthRows id
  id<NFifth ∧ f≠settle112 d ∧ r.x=(x:ℤ)+f.1 ∧
    r.w=minus110 (j,6) f ∧ r.q=minus110 (settle112 d) f ∧
    r.rank≤2*x+5

instance (x : ℕ) (j : ℤ) (d f : P) : Decidable (fifthLink x j d f) := by
  unfold fifthLink
  infer_instance

def fifthSecond (x : ℕ) (j : ℤ) (d : P) := menu110 x 1 (j,6) (settle112 d) d

def fifthCheckedEntry (x : ℕ) (j : ℤ) (d : P) : Bool :=
  let ff := fifthSecond x j d
  (!ff.isEmpty) && ff.all (fun f => decide (fifthLink x j d f))

def fifthChecked : Bool :=
  decide (fifthBytes.size=44*NFifth ∧ fifthLinkBytes.size=3*2187) &&
  (List.range NFifth).all (tailCheckNW fifthRows NFifth) &&
  ((List.range 9).map (·+1)).all (fun x =>
    ([-1,0,1] : List ℤ).all (fun j => first112.all (fifthCheckedEntry x j)))

/-- Native evaluation is restricted to this finite explicit certificate.
    Geometry and the ranking transfer are separately proved. -/
theorem fifthPacked : fifthChecked=true := by native_decide

theorem fifthRowsVerified : ∀ i<NFifth, tailCheckNW fifthRows NFifth i=true := by
  intro i ix
  have h := fifthPacked
  simp only [fifthChecked,Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.1.2 i (List.mem_range.mpr ix)

theorem fifthEntryVerified {x : ℕ} (hx : 1≤x ∧ x≤9) {j : ℤ} (hj : |j|≤1)
    {d : P} (hd : d∈first112) : fifthCheckedEntry x j d=true := by
  have h := fifthPacked
  simp only [fifthChecked,Bool.and_eq_true] at h
  have a : x∈(List.range 9).map (·+1) := by
    apply List.mem_map.mpr
    exact ⟨x-1,List.mem_range.mpr (by omega),by omega⟩
  have b : j∈([-1,0,1] : List ℤ) := by
    simp [abs_le] at hj
    simp
    omega
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h.2 x a) j b) d hd

#print axioms fifthPacked
#print axioms fifthRowsVerified
#print axioms fifthEntryVerified
end OMA.S_oeis_a225551.NearWestFifth
