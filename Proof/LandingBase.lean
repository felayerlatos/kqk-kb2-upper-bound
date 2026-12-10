import GapData
namespace OMA.S_oeis_a225551.SkewPursuit
open KnightRun TimedHandoff AlignedHandoff
open EdgeBridge (offset tr up raw raw_ok After)
def Space (f g : ℤ) (n : ℕ) := 20≤f ∧ f+20≤g ∧ f+g+20≤n
def Local (b w q : Pt) (t : ℕ) := ∀ {f g n}, Space f g n →
  Win n ((3*f+6).toNat-t) (offset g f w) (offset g f q) (offset g f b)
def Post (w q : Pt) := ∀ {f g n}, Space f g n →
  After n (3*f+6).toNat (offset g f w) (offset g f q) (offset g f (0,0))
def Cut (lookup : ℕ → Turn) (N i : ℕ) (b w q : Pt) (t : ℕ) :=
  i<N ∧ t≤52 ∧ w=recenter b (lookup i).w ∧ q=recenter b (lookup i).q ∧
  FitsCut 80 (66-t) (40+b.1) (20+b.2) (lookup i).cost
instance {l N i b w q t} : Decidable (Cut l N i b w q t) := by unfold Cut FitsCut;infer_instance
theorem landing (lookup : ℕ → Turn) (N : ℕ) (cert : ∀ i < N, turnOK lookup N i=true)
    (i : ℕ) {b w q t} (valid : Cut lookup N i b w q t) : Local b w q t := by
  intro f g n sp
  obtain ⟨hi,small,rfl,rfl,fit⟩ := valid
  unfold Space at sp
  have fit' : FitsCut n ((3*f+6).toNat-t) (g+b.1) (f+b.2) (lookup i).cost := by
    unfold FitsCut at fit ⊢;omega
  simpa [offset,tr,up,recenter,add_assoc] using turn_sound lookup N cert _ i hi _ _ fit'
def blackOK (b W Q : Pt) (zs : List Pt) := decide (raw W Q b=zs) && !zs.isEmpty &&
  zs.all fun z => decide (z≠Q ∧ -10 ≤ z.1 ∧ z.1 ≤ 10 ∧ -10 ≤ z.2 ∧ z.2 ≤ 10)
theorem black {b W Q : Pt} {zs t} (check : blackOK b W Q zs=true) (kids : ∀ z∈zs,Local z W Q t)
    {f g n} (sp : Space f g n) :
    After n ((3*f+6).toNat-t) (offset g f W) (offset g f Q) (offset g f b) := by
  simp only [blackOK,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.all_eq_true] at check
  obtain ⟨⟨rs,live⟩,safe⟩ := check
  constructor
  · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil zs (by simpa using live)
    have := safe z hz
    exact Or.inr ⟨offset g f z,raw_ok.2 ⟨by unfold Space at sp;simp [offset,tr,up,OnBoard];omega,rs ▸ hz⟩⟩
  · intro dest mv
    let z : Pt := (dest.1-g,dest.2-f)
    have eq : dest=offset g f z := by simp [z,offset,tr,up]
    rw [eq] at mv ⊢
    have hz : z∈zs := rs ▸ (raw_ok.1 mv).2
    exact ⟨by simpa [offset] using (safe z hz).1,kids z hz sp⟩
theorem move {b w q t} (W Q : Pt) (zs : List Pt)
    (check : (whiteFree w q b W Q && blackOK b W Q zs && decide (t<52))=true)
    (child : ∀ z∈zs, Local z W Q (t+1)) : Local b w q t := by
  intro f g n sp
  simp only [Bool.and_eq_true,decide_eq_true_eq] at check
  have a := sp
  unfold Space at a
  rw [show (3*f+6).toNat-t=((3*f+6).toNat-(t+1))+1 by omega]
  exact ⟨_,_,whiteFree_ok (by omega) check.1.1,black check.1.2 child sp⟩
theorem post {w q : Pt} (zs : List Pt) (check : blackOK (0,0) w q zs=true)
    (child : ∀ z∈zs, Local z w q 0) : Post w q := by
  intro f g n sp
  simpa using black check child sp
end OMA.S_oeis_a225551.SkewPursuit