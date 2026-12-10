import SquareData
import FringeChecked
import WestChecks

namespace OMA.S_oeis_a225551.SquareCrossing
open KnightRun TimedHandoff AlignedHandoff
open EdgeBridge (offset tr up raw raw_ok)

def Small (N k : ℕ) (b w q : Pt) := ∀ {n : ℕ}, N ≤ n → Win n k w q b

theorem smallSwap {N k b w q} (v : Small N k (Prod.swap b) (Prod.swap w) (Prod.swap q)) :
    Small N k b w q := by
  intro n room
  simpa using swapWin (v room)

def cornerOK (N k j : ℕ) (b w q : Pt) := j < CornerFringe.count ∧
  let row := CornerFringe.row j
  row.b=b ∧ row.w=w ∧ row.q=q ∧ row.d≤k ∧ CornerFringe.fits N row
instance {N k j b w q} : Decidable (cornerOK N k j b w q) := by
  unfold cornerOK CornerFringe.fits;infer_instance

theorem fromCorner (j : ℕ) {N k b w q} (ok : cornerOK N k j b w q) : Small N k b w q := by
  intro n room
  obtain ⟨hi,hb,hw,hq,d,fit⟩ := ok
  have actual : CornerFringe.fits n (CornerFringe.row j) := by unfold CornerFringe.fits at *;omega
  rw [← hb,← hw,← hq]
  exact CornerFringe.bottom _ _ CornerFringe.checked k j hi d actual

def libraryOK (lookup : ℕ → Turn) (count N k i : ℕ) (b w q : Pt) :=
  i < count ∧ w=recenter b (lookup i).w ∧ q=recenter b (lookup i).q ∧ FitsCut N k b.1 b.2 (lookup i).cost
instance {lookup count N k i b w q} : Decidable (libraryOK lookup count N k i b w q) := by
  unfold libraryOK FitsCut;infer_instance

theorem fromLibrary (lookup : ℕ → Turn) (count : ℕ) (cert : ∀ i < count, turnOK lookup count i=true)
    (i : ℕ) {N k b w q} (ok : libraryOK lookup count N k i b w q) : Small N k b w q := by
  intro n room
  obtain ⟨hi,rfl,rfl,fit⟩ := ok
  have h := turn_sound lookup count cert k i hi b.1 b.2 (n:=n) (by unfold FitsCut at fit ⊢;omega)
  simpa [offset,tr,up,recenter] using h

def diff (p b : Pt) : Pt := (p.1-b.1,p.2-b.2)
def smallOK (N : ℕ) (b w q W Q : Pt) (zs : List Pt) : Bool :=
  whiteFree (diff w b) (diff q b) (diff b b) (diff W b) (diff Q b) &&
  decide (5 ≤ b.1 ∧ b.1+5 < N ∧ 5 ≤ b.2 ∧ b.2+5 < N ∧ raw W Q b=zs) && !zs.isEmpty &&
  zs.all fun z => decide (z≠Q ∧ 0 ≤ z.1 ∧ z.1 < N ∧ 0 ≤ z.2 ∧ z.2 < N)

theorem smallPlay {N k b w q} (W Q : Pt) (zs : List Pt) (ok : smallOK N b w q W Q zs=true)
    (rest : ∀ z ∈ zs, Small N k z W Q) : Small N (k+1) b w q := by
  intro n room
  simp only [smallOK,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.all_eq_true] at ok
  obtain ⟨⟨⟨leg,lo,hi,ly,hy,eq⟩,live⟩,safe⟩ := ok
  have shift (p : Pt) : offset b.1 b.2 (diff p b)=p := by simp [offset,tr,up,diff]
  have zero (p : Pt) : offset 0 0 p=p := by simp [offset,tr,up]
  have wm := @whiteFree_ok b.1 b.2 _ _ _ _ _ n (by omega) leg
  simp only [shift] at wm
  refine ⟨W,Q,wm,?_,?_⟩
  · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil zs (by simpa using live)
    have got := safe z hz
    have rawz : z ∈ raw W Q b := eq ▸ hz
    have oz : OnBoard n (offset 0 0 z) := by rw [zero];unfold OnBoard;omega
    exact Or.inr ⟨z,by simpa only [zero] using raw_ok.2 ⟨oz,rawz⟩⟩
  · intro z mv
    have legal : BMove n (offset 0 0 W) (offset 0 0 Q) (offset 0 0 b) (offset 0 0 z) := by simpa only [zero]
    have hz : z ∈ zs := eq ▸ (raw_ok.1 legal).2
    exact ⟨(safe z hz).1,rest z hz room⟩

end OMA.S_oeis_a225551.SquareCrossing
