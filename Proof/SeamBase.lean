import Receipt
import WestChecks
namespace OMA.S_oeis_a225551.Seam
open KnightRun TimedHandoff AlignedHandoff DeepArrival
open EdgeBridge (offset tr up raw raw_ok After)
open SquareCrossing (diff)
structure Band where
  low : ℤ
  west : ℤ
  east : ℤ
  fee : ℤ
def Space (S : Band) (f g : ℤ) (n : ℕ) := S.low ≤ f ∧ f+S.west ≤ g ∧ f+g+S.east ≤ n
def Local (S : Band) (b w q : Pt) (t : ℕ) := ∀ {f g n}, Space S f g n →
  Win n ((3*f+S.fee).toNat-t) (offset g f w) (offset g f q) (offset g f b)
def Post (S : Band) (w q : Pt) := ∀ {f g n}, Space S f g n →
  After n (3*f+S.fee).toNat (offset g f w) (offset g f q) (offset g f (0,0))
def file (S : Band) := S.low+S.west
def size (S : Band) := S.low+file S+S.east
def Cut (S : Band) (l : ℕ → Turn) (N i : ℕ) (b w q : Pt) (t : ℕ) :=
  i<N ∧ 0 ≤ 3*S.low+S.fee ∧ t ≤ (3*S.low+S.fee).toNat ∧ 0 ≤ size S ∧ w=recenter b (l i).w ∧ q=recenter b (l i).q ∧
  FitsCut (size S).toNat ((3*S.low+S.fee).toNat-t) (file S+b.1) (S.low+b.2) (l i).cost
instance {S l N i b w q t} : Decidable (Cut S l N i b w q t) := by unfold Cut FitsCut;infer_instance
theorem land {S} (l : ℕ → Turn) (N : ℕ) (cert : ∀ i<N,turnOK l N i=true) (i : ℕ)
    {b w q t} (ok : Cut S l N i b w q t) : Local S b w q t := by
  intro f g n sp
  obtain ⟨hi,positive,small,non,rfl,rfl,fit⟩ := ok
  unfold Space at sp
  have fit' : FitsCut n ((3*f+S.fee).toNat-t) (g+b.1) (f+b.2) (l i).cost := by
    unfold size file at non fit;unfold FitsCut at fit ⊢;omega
  simpa [offset,tr,up,recenter,add_assoc] using turn_sound l N cert _ i hi _ _ fit'
def refl (p : Pt) : Pt := (-p.1,p.2)
def mirror (S : Band) : Band := ⟨S.low,S.east-1,S.west+1,S.fee⟩
theorem reflect {S b w q t} (h : Local (mirror S) (refl b) (refl w) (refl q) t) : Local S b w q t := by
  intro f g n sp
  have hv := @h f ((n:ℤ)-1-g) n (by unfold Space mirror at *;dsimp;omega)
  convert FileMirror.rotateWin hv using 1 <;> simp [FileMirror.rot,mirror,refl,offset,tr,up,Prod.ext_iff] <;> omega
def contained (S : Band) (p : Pt) := 0 ≤ file S+p.1 ∧ file S+p.1<size S ∧ 0 ≤ S.low+p.2 ∧ S.low+p.2<size S
instance {S p} : Decidable (contained S p) := by unfold contained;infer_instance
theorem inside {S p f g n} (sp : Space S f g n) (hp : contained S p) : OnBoard n (offset g f p) := by
  unfold Space at sp;unfold contained size file at hp
  simp [OnBoard,offset,tr,up];omega
def blackOK (S : Band) (b W Q : Pt) (zs : List Pt) := decide (raw W Q b=zs) && !zs.isEmpty &&
  zs.all fun z => decide (z≠Q ∧ contained S z)
theorem black {S b W Q zs t} (check : blackOK S b W Q zs=true) (kids : ∀ z∈zs,Local S z W Q t)
    {f g n} (sp : Space S f g n) :
    After n ((3*f+S.fee).toNat-t) (offset g f W) (offset g f Q) (offset g f b) := by
  simp only [blackOK,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.all_eq_true] at check
  obtain ⟨⟨rs,live⟩,safe⟩ := check
  constructor
  · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil zs (by simpa using live)
    exact Or.inr ⟨_,raw_ok.2 ⟨inside sp (safe z hz).2,rs ▸ hz⟩⟩
  · intro dest mv
    let z : Pt := (dest.1-g,dest.2-f)
    have eq : dest=offset g f z := by simp [z,offset,tr,up]
    rw [eq] at mv ⊢
    have hz : z∈zs := rs ▸ (raw_ok.1 mv).2
    exact ⟨by simpa [offset] using (safe z hz).1,kids z hz sp⟩
def moveOK (S : Band) (b w q W Q : Pt) (t : ℕ) (zs : List Pt) :=
  whiteFree (diff w b) (diff q b) (diff b b) (diff W b) (diff Q b) && blackOK S b W Q zs &&
  decide (t<(3*S.low+S.fee).toNat ∧ contained S (b.1-5,b.2-5) ∧ contained S (b.1+5,b.2+5))
theorem move {S b w q t} (W Q : Pt) (zs : List Pt) (ok : moveOK S b w q W Q t zs=true)
    (child : ∀ z∈zs,Local S z W Q (t+1)) : Local S b w q t := by
  intro f g n sp
  simp only [moveOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨leg,bl⟩,tm,lo,hi⟩ := ok
  have s' := sp;unfold Space at s'
  have on1:=inside sp lo
  have on2:=inside sp hi
  simp [OnBoard,offset,tr,up] at on1 on2
  have wm := @whiteFree_ok (g+b.1) (f+b.2) _ _ _ _ _ n (by omega) leg
  have shift (p : Pt) : offset (g+b.1) (f+b.2) (diff p b)=offset g f p := by simp [offset,tr,up,diff]
  simp only [shift] at wm
  rw [show (3*f+S.fee).toNat-t=((3*f+S.fee).toNat-(t+1))+1 by omega]
  exact ⟨_,_,wm,black bl child sp⟩
theorem post {S w q} (zs : List Pt) (check : blackOK S (0,0) w q zs=true)
    (child : ∀ z∈zs,Local S z w q 0) : Post S w q := by
  intro f g n sp
  simpa using black check child sp
end OMA.S_oeis_a225551.Seam