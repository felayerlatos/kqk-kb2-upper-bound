import WideWestPad
import U110Packed

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper110
open EdgeBridge (atk)
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def wwBytes : ByteArray := (include_str "wide-west-book.txt").toUTF8
def wwIndex : ByteArray := (include_str "wide-west-entry.txt").toUTF8
def wwRows : Read110 := read110 wwBytes
def wwN : ℕ := 99042

def wwId (x a b c : ℕ) (same : Bool) (slot : ℕ) : ℕ :=
  let i := ((((x*9+a)*2+b)*3+c)*2+(if same then 1 else 0))*9+slot
  digit110 wwIndex (3*i) + 64*digit110 wwIndex (3*i+1) + 4096*digit110 wwIndex (3*i+2)

def wwLink (x : ℕ) (w : P) (p : ℤ) (f : P) (i : ℕ) : Prop :=
  let r := wwRows i
  i<wwN ∧ f≠(2,p) ∧ (r.x:ℤ)=(x:ℤ)+f.1 ∧ r.w=minus110 w f ∧
    r.q=minus110 (2,p) f ∧ r.rank≤2*x+7 ∧ r.north≤x+9 ∧ r.west≤x+6

instance (x : ℕ) (w : P) (p : ℤ) (f : P) (i : ℕ) : Decidable (wwLink x w p f i) := by
  unfold wwLink
  infer_instance

def wwEntry (x a b c : ℕ) (same : Bool) : Bool :=
  let p : ℤ := (c:ℤ)-3
  let w : P := ((a:ℤ)-4,(b:ℤ)+5+p)
  let q : P := (2,p)
  if (x:ℤ)+w.1<0 ∨ (same=true ∧ p=-2) then true else
    if same then decide (wwLink x w p zero110 (wwId x a b c same 0)) else
    let m := menu110 x 1 w q zero110
    (atk w q zero110 || !m.isEmpty) &&
      m.all (fun f=> decide (wwLink x w p f (wwId x a b c same (slot110 f))))

def wwChunk (c : ℕ) : Bool :=
  (List.range (min 4096 (wwN-4096*c))).all (fun d=>widePadCheck wwRows wwN (4096*c+d))

def wwPack : Bool :=
  decide (wwBytes.size=44*wwN ∧ wwIndex.size=3*22*9*2*3*2*9) &&
  (List.range 25).all wwChunk &&
  (List.range 22).all (fun x => (List.range 9).all (fun a => (List.range 2).all (fun b =>
    (List.range 3).all (fun c => [false,true].all (wwEntry x a b c)))))

theorem wwPacked : wwPack=true := by native_decide

theorem wwRowsOK : ∀ j<wwN, widePadCheck wwRows wwN j=true := by
  intro j hj
  have T := wwPacked
  simp only [wwPack,Bool.and_eq_true] at T
  let c := j/4096
  let d := j%4096
  have eq : 4096*c+d=j := by dsimp [c,d];omega
  have cb : c<25 := by dsimp [c,wwN] at *;omega
  have db : d<min 4096 (wwN-4096*c) := by simp [d];omega
  have atC := List.all_eq_true.mp T.1.2 c (List.mem_range.mpr cb)
  have atD := List.all_eq_true.mp atC d (List.mem_range.mpr db)
  rwa [eq] at atD

theorem wwEntryOK {x a b c : ℕ} (hx : x<22) (ha : a<9) (hb : b<2) (hc : c<3)
    (same : Bool) : wwEntry x a b c same=true := by
  have T := wwPacked
  simp only [wwPack,Bool.and_eq_true] at T
  have A := List.all_eq_true.mp T.2 x (List.mem_range.mpr hx)
  have B := List.all_eq_true.mp A a (List.mem_range.mpr ha)
  have C := List.all_eq_true.mp B b (List.mem_range.mpr hb)
  have D := List.all_eq_true.mp C c (List.mem_range.mpr hc)
  exact List.all_eq_true.mp D same (by cases same <;> simp)

attribute [irreducible] wwRows

theorem wwLinkWin {n x i : ℕ} (large : 36≤n) {y p : ℤ} {w f : P}
    (hf : wwLink x w p f i) (north : (x:ℤ)+9≤y+f.2) (south : y+f.2+x+6<n) :
    f≠(2,p) ∧ Win n (2*x+7) (shift110 x y w) (shift110 x y (2,p)) (shift110 x y f) := by
  obtain ⟨id,nc,xx,ww,qq,rk,np,sp⟩ := hf
  have Z := widePadSound wwRows wwN wwRowsOK n large (wwRows i).rank (j:=i) (y:=y+f.2)
    id rfl (by omega) (by omega)
  rw [xx,ww,qq,linkShift110,linkShift110] at Z
  exact ⟨nc,liftBudget Z rk⟩

#print axioms wwPacked
#print axioms wwLinkWin
end OMA.S_oeis_a225551.NearWestTrial
