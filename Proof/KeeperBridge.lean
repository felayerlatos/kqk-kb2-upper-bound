import Flight
import TurnChecks
import CapChecks

namespace OMA.S_oeis_a225551.KeeperDescent
open KnightRun TimedHandoff AlignedHandoff
open EdgeBridge (offset tr up raw raw_ok)
abbrev shift (m : ℕ) (p : Pt) := offset m m p
def Claim (b w q : Pt) (t : ℕ) : Prop := ∀ {m n : ℕ}, 16 ≤ m → 2*m+9 ≤ n →
  Win n (3*m+4-t) (shift m w) (shift m q) (shift m b)

theorem transpose {b w q t} (h : Claim (Prod.swap b) (Prod.swap w) (Prod.swap q) t) : Claim b w q t := by
  intro m n hm hn
  simpa [shift,offset,tr,up,Prod.swap] using swapWin (h hm hn)

def Link (lookup : ℕ → Turn) (N i : ℕ) (b w q : Pt) (t : ℕ) : Prop :=
  i < N ∧ t ≤ 52 ∧ w=recenter b (lookup i).w ∧ q=recenter b (lookup i).q ∧
  FitsCut 41 (52-t) (16+b.1) (16+b.2) (lookup i).cost
instance {lookup N i b w q t} : Decidable (Link lookup N i b w q t) := by
  unfold Link FitsCut;infer_instance

theorem land (lookup : ℕ → Turn) (N : ℕ) (cert : ∀ i < N, turnOK lookup N i=true)
    (i : ℕ) {b w q t} (valid : Link lookup N i b w q t) : Claim b w q t := by
  intro m n hm hn
  obtain ⟨hi,small,rfl,rfl,fit⟩ := valid
  let x : ℤ := (m:ℤ)+b.1
  let y : ℤ := (m:ℤ)+b.2
  have fit' : FitsCut n (3*m+4-t) x y (lookup i).cost := by
    unfold FitsCut at fit ⊢;dsimp only [x,y];omega
  have h := turn_sound lookup N cert (3*m+4-t) i hi x y fit'
  simpa [x,y,shift,offset,tr,up,recenter,add_assoc] using h

def good (b w q W Q : Pt) (t : ℕ) (zs : List Pt) : Bool :=
  whiteFree w q b W Q && decide (raw W Q b=zs) && !zs.isEmpty && decide (t<52) &&
  zs.all fun z => decide (z≠Q ∧ -10 ≤ z.1 ∧ z.1 ≤ 10 ∧ -10 ≤ z.2 ∧ z.2 ≤ 10)

theorem play {b w q t} (W Q : Pt) (zs : List Pt) (checked : good b w q W Q t zs=true)
    (child : ∀ z ∈ zs, Claim z W Q (t+1)) : Claim b w q t := by
  intro m n hm hn
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.all_eq_true] at checked
  obtain ⟨⟨⟨⟨wm,rs⟩,live⟩,time⟩,safe⟩ := checked
  have space : 5 ≤ (m:ℤ) ∧ (m:ℤ)+5<n ∧ 5 ≤ (m:ℤ) ∧ (m:ℤ)+5<n := by omega
  have inc : 3*m+4-t=(3*m+4-(t+1))+1 := by omega
  rw [inc]
  refine ⟨_,_,whiteFree_ok space wm,?_,?_⟩
  · obtain ⟨z,zs'⟩ := List.exists_mem_of_ne_nil zs (by simpa using live)
    have h := safe z zs'
    exact Or.inr ⟨shift m z,raw_ok.2 ⟨by simp [offset,tr,up,OnBoard];omega,rs ▸ zs'⟩⟩
  · intro dest mv
    let z : Pt := (dest.1-m,dest.2-m)
    have eq : dest=shift m z := by simp [z,shift,offset,tr,up]
    rw [eq] at mv ⊢
    have hz : z ∈ zs := rs ▸ (raw_ok.1 mv).2
    exact ⟨by simpa [shift,offset] using (safe z hz).1,child z hz hm hn⟩

end OMA.S_oeis_a225551.KeeperDescent