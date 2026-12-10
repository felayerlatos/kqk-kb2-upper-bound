import NearWestPad
import U110Packed

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper110
open EdgeBridge (atk)
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def wrBytes : ByteArray := (include_str "west-fallback-book.txt").toUTF8
def wrIndex : ByteArray := (include_str "west-fallback-entry.txt").toUTF8
def wrRows : Read110 := read110 wrBytes
def wrN : ℕ := 22893

def wrId (x a b c : ℕ) (same : Bool) (slot : ℕ) : ℕ :=
  let i := ((((x*9+a)*2+b)*3+c)*2+(if same then 1 else 0))*9+slot
  digit110 wrIndex (3*i) + 64*digit110 wrIndex (3*i+1) + 4096*digit110 wrIndex (3*i+2)

def wrLink (x : ℕ) (w : P) (p : ℤ) (f : P) (i : ℕ) : Prop :=
  let r := wrRows i
  i<wrN ∧ f≠(2,p) ∧ (r.x:ℤ)=(x:ℤ)+f.1 ∧ r.w=minus110 w f ∧
    r.q=minus110 (2,p) f ∧ r.rank≤29 ∧ r.north≤19 ∧ r.west≤17

instance (x : ℕ) (w : P) (p : ℤ) (f : P) (i : ℕ) : Decidable (wrLink x w p f i) := by
  unfold wrLink
  infer_instance

def wrEntry (x a b c : ℕ) (same : Bool) : Bool :=
  let p : ℤ := (c:ℤ)-3
  let w : P := ((a:ℤ)-4,(b:ℤ)+5+p)
  let q : P := (2,p)
  if (x:ℤ)+w.1<0 ∨ (same=true ∧ p=-2) then true else
    if same then decide (wrLink x w p zero110 (wrId x a b c same 0)) else
    let m := menu110 x 1 w q zero110
    (atk w q zero110 || !m.isEmpty) &&
      m.all (fun f=> decide (wrLink x w p f (wrId x a b c same (slot110 f))))

def wrPack : Bool :=
  decide (wrBytes.size=44*wrN ∧ wrIndex.size=3*12*9*2*3*2*9) &&
  (List.range wrN).all (padCheckNW wrRows wrN) &&
  (List.range 12).all (fun x => (List.range 9).all (fun a => (List.range 2).all (fun b =>
    (List.range 3).all (fun c => [false,true].all (wrEntry x a b c)))))

theorem wrPacked : wrPack=true := by native_decide

theorem wrRowsOK : ∀ j<wrN, padCheckNW wrRows wrN j=true := by
  intro j hj
  have T := wrPacked
  simp only [wrPack,Bool.and_eq_true] at T
  exact List.all_eq_true.mp T.1.2 j (List.mem_range.mpr hj)

theorem wrEntryOK {x a b c : ℕ} (hx : x<12) (ha : a<9) (hb : b<2) (hc : c<3)
    (same : Bool) : wrEntry x a b c same=true := by
  have T := wrPacked
  simp only [wrPack,Bool.and_eq_true] at T
  have A := List.all_eq_true.mp T.2 x (List.mem_range.mpr hx)
  have B := List.all_eq_true.mp A a (List.mem_range.mpr ha)
  have C := List.all_eq_true.mp B b (List.mem_range.mpr hb)
  have D := List.all_eq_true.mp C c (List.mem_range.mpr hc)
  exact List.all_eq_true.mp D same (by cases same <;> simp)

attribute [irreducible] wrRows

theorem wrLinkWin {n x i : ℕ} (large : 25≤n) {y p : ℤ} {w f : P}
    (hf : wrLink x w p f i) (north : 19≤y+f.2) (south : y+f.2+17<n) :
    f≠(2,p) ∧ Win n 29 (shift110 x y w) (shift110 x y (2,p)) (shift110 x y f) := by
  obtain ⟨id,nc,xx,ww,qq,rk,np,sp⟩ := hf
  have Z := padSoundNW wrRows wrN wrRowsOK n large (wrRows i).rank (j:=i) (y:=y+f.2)
    id rfl (by omega) (by omega)
  rw [xx,ww,qq,linkShift110,linkShift110] at Z
  exact ⟨nc,liftBudget Z rk⟩

#print axioms wrPacked
#print axioms wrLinkWin
end OMA.S_oeis_a225551.NearWestTrial
