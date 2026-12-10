import U111Axis
import U110Packed
namespace OMA.S_oeis_a225551.SolUpper111
open SolUpper110
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def readAxis111 (r : ByteArray) (i : ℕ) : AxisRow111 :=
  let get := fun p => digit110 r (50*i+p)
  let point := fun p => ((get p:ℤ)-8,((get (p+1)):ℤ)-8)
  let index := fun p => get p+64*get (p+1)+4096*get (p+2)
  ⟨⟨get 0,get 1,get 2,point 3,point 5,point 7,point 9,fun j => index (11+3*j),index 38,index 44⟩,
    index 41,index 47⟩

def axisBytes111 : ByteArray := (include_str "axis-book111.txt").toUTF8
def axisTailBytes111 : ByteArray := (include_str "axis-tail-book111.txt").toUTF8
def axisRows111 := readAxis111 axisBytes111
def axisTails111 := read110 axisTailBytes111
def NAxis111 : ℕ := 1079
def NAxisTail111 : ℕ := 85671
def lipIndex111 : ℕ := 426
def parentIndex111 : ℕ := 492
def contactIndex111 : ℕ := 744
def preIndexTable111 : Array ℕ := #[334,340,1079,353,357,534,539,1079,553,558,729,732,1079,744,748]

def idPre111 (j c : ℤ) : ℕ :=
  preIndexTable111[((j+1).toNat)*5+(c-1).toNat]?.getD NAxis111

def okPre111 (j c : ℤ) : Prop :=
  let i := idPre111 j c
  i<NAxis111 ∧ (axisRows111 i).r.w=(j,4) ∧ (axisRows111 i).r.q=(c,3) ∧
  (axisRows111 i).r.rank≤12

instance (j c : ℤ) : Decidable (okPre111 j c) := by unfold okPre111; infer_instance

def axisStart111 (i : ℕ) (w q : P) (h : ℕ) : Prop :=
  i<NAxis111 ∧ (axisRows111 i).r.w=w ∧ (axisRows111 i).r.q=q ∧ (axisRows111 i).r.rank=h

instance (i : ℕ) (w q : P) (h : ℕ) : Decidable (axisStart111 i w q h) := by
  unfold axisStart111
  infer_instance

def checkedPack111 : Bool :=
  decide (axisBytes111.size=50*NAxis111 ∧ axisTailBytes111.size=44*NAxisTail111) &&
  (List.range NAxis111).all (checkAxis111 axisRows111 axisTails111 NAxis111 NAxisTail111) &&
  (List.range NAxisTail111).all (checkTail111 axisTails111 NAxisTail111) &&
  decide (axisStart111 lipIndex111 (0,2) (2,1) 7 ∧
    axisStart111 parentIndex111 (0,3) (3,2) 9 ∧ axisStart111 contactIndex111 (1,4) (4,3) 12) &&
  ([-1,0,1]:List ℤ).all (fun j => ([1,2,4,5]:List ℤ).all fun c => decide (okPre111 j c))

-- Native computation is only the finite concrete certificate evaluation.
theorem packedChecked111 : checkedPack111=true := by native_decide

theorem verifiedAxis111 : ∀ i<NAxis111, checkAxis111 axisRows111 axisTails111 NAxis111 NAxisTail111 i=true := by
  intro i hi
  have h := packedChecked111
  simp only [checkedPack111,Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.1.1.1.2 i (List.mem_range.mpr hi)

theorem verifiedAxisTail111 : ∀ i<NAxisTail111, checkTail111 axisTails111 NAxisTail111 i=true := by
  intro i hi
  have h := packedChecked111
  simp only [checkedPack111,Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.1.1.2 i (List.mem_range.mpr hi)

theorem verifiedAxisStarts111 :
    axisStart111 lipIndex111 (0,2) (2,1) 7 ∧
    axisStart111 parentIndex111 (0,3) (3,2) 9 ∧ axisStart111 contactIndex111 (1,4) (4,3) 12 := by
  have h := packedChecked111
  simp only [checkedPack111,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.2

theorem verifiedPre111 {j c : ℤ} (hj : j∈([-1,0,1]:List ℤ)) (hc : c∈([1,2,4,5]:List ℤ)) :
    okPre111 j c := by
  have h := packedChecked111
  simp only [checkedPack111,Bool.and_eq_true] at h
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h.2 j hj) c hc)

#print axioms packedChecked111
#print axioms verifiedAxis111
#print axioms verifiedAxisTail111
#print axioms verifiedAxisStarts111
#print axioms verifiedPre111
end OMA.S_oeis_a225551.SolUpper111
