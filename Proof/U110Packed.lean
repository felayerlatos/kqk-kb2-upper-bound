import U110Policy

namespace OMA.S_oeis_a225551.SolUpper110
set_option maxHeartbeats 0
set_option maxRecDepth 16000

-- A record has 44 base-64 digits. There is no move generation
-- in the decoder, and missing children cannot pass the index tests.
def digit110 (r : ByteArray) (i : ℕ) : ℕ :=
  let d := (r[i]?.getD 0).toNat
  if 65≤d && d≤90 then d-65
  else if 97≤d && d≤122 then d-71
  else if 48≤d && d≤57 then d+4
  else if d=43 then 62 else 63

def read110 (r : ByteArray) (i : ℕ) : Row110 :=
  let get := fun p => digit110 r (44*i+p)
  let point := fun p => ((get p:ℤ)-8,((get (p+1)):ℤ)-8)
  let index := fun p => get p+64*get (p+1)+4096*get (p+2)
  ⟨get 0,get 1,get 2,point 3,point 5,point 7,point 9,fun j => index (11+3*j),index 38,index 41⟩

def driftBytes110 : ByteArray := (include_str "drift-book110.txt").toUTF8
def tailBytes110 : ByteArray := (include_str "tail-book110.txt").toUTF8

def drift110 := read110 driftBytes110
def tail110 := read110 tailBytes110

def NDrift110 : ℕ := 1149
def NTail110 : ℕ := 97605
def driftRoot110 : ℕ := 108
def side39Root110 : ℕ := 97601
def side31Root110 : ℕ := 97603

def checkPacked110 : Bool :=
  decide (driftBytes110.size=44*NDrift110 ∧ tailBytes110.size=44*NTail110) &&
  (List.range NDrift110).all (checkDrift110 drift110 tail110 NDrift110 NTail110) &&
  (List.range NTail110).all (checkTail110 tail110 NTail110) &&
  decide (driftRoot110<NDrift110 ∧ (drift110 driftRoot110).rank=21 ∧
    (drift110 driftRoot110).w=(0,6) ∧ (drift110 driftRoot110).q=(2,5)) &&
  decide (side39Root110<NTail110 ∧ (tail110 side39Root110).rank=18 ∧
    (tail110 side39Root110).x=5 ∧ (tail110 side39Root110).y=5 ∧
    (tail110 side39Root110).w=(0,6) ∧ (tail110 side39Root110).q=(2,5)) &&
  decide (side31Root110<NTail110 ∧ (tail110 side31Root110).rank=14 ∧
    (tail110 side31Root110).x=3 ∧ (tail110 side31Root110).y=3 ∧
    (tail110 side31Root110).w=(0,6) ∧ (tail110 side31Root110).q=(2,5))

/-- The same split as in upper101. Only the evaluation of
this concrete finite data is native, not the soundness or the budget induction. -/
theorem packedChecked110 : checkPacked110=true := by native_decide

theorem verifiedDrift110 : ∀ j<NDrift110,
    checkDrift110 drift110 tail110 NDrift110 NTail110 j=true := by
  intro j h
  have p := packedChecked110
  simp only [checkPacked110,Bool.and_eq_true] at p
  exact List.all_eq_true.mp p.1.1.1.1.2 j (List.mem_range.mpr h)

theorem verifiedTail110 : ∀ j<NTail110, checkTail110 tail110 NTail110 j=true := by
  intro j h
  have p := packedChecked110
  simp only [checkPacked110,Bool.and_eq_true] at p
  exact List.all_eq_true.mp p.1.1.1.2 j (List.mem_range.mpr h)

theorem verifiedStarts110 :
    (driftRoot110<NDrift110 ∧ (drift110 driftRoot110).rank=21 ∧
      (drift110 driftRoot110).w=(0,6) ∧ (drift110 driftRoot110).q=(2,5)) ∧
    (side39Root110<NTail110 ∧ (tail110 side39Root110).rank=18 ∧
      (tail110 side39Root110).x=5 ∧ (tail110 side39Root110).y=5 ∧
      (tail110 side39Root110).w=(0,6) ∧ (tail110 side39Root110).q=(2,5)) ∧
    (side31Root110<NTail110 ∧ (tail110 side31Root110).rank=14 ∧
      (tail110 side31Root110).x=3 ∧ (tail110 side31Root110).y=3 ∧
      (tail110 side31Root110).w=(0,6) ∧ (tail110 side31Root110).q=(2,5)) := by
  have p := packedChecked110
  simp only [checkPacked110,Bool.and_eq_true,decide_eq_true_eq] at p
  exact ⟨p.1.1.2,p.1.2,p.2⟩

#print axioms packedChecked110
#print axioms verifiedDrift110
#print axioms verifiedTail110
#print axioms verifiedStarts110
end OMA.S_oeis_a225551.SolUpper110
