import NearWestPad
import U110Packed

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper110
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def deepBytesNW : ByteArray := (include_str "deep-book.txt").toUTF8
def deepEntryBytesNW : ByteArray := (include_str "deep-entry.txt").toUTF8
def deepRowsNW : Read110 := read110 deepBytesNW
def deepCountNW : ℕ := 21792

def deepIdNW (x a b c d : ℕ) : ℕ :=
  let i := (((x*9+a)*4+b)*11+c)*3+d
  let n := digit110 deepEntryBytesNW (3*i)
  let m := digit110 deepEntryBytesNW (3*i+1)
  let l := digit110 deepEntryBytesNW (3*i+2)
  n+64*m+4096*l

def deepGateNW (x : ℕ) (w q : P) : Prop :=
  0≤(x:ℤ)+w.1 ∧ (x:ℤ)+q.1≤11 ∧ q.1≠-q.2

instance (x : ℕ) (w q : P) : Decidable (deepGateNW x w q) := by unfold deepGateNW; infer_instance

def deepHeadNW (x a b c d : ℕ) : Prop :=
  let r := deepRowsNW (deepIdNW x a b c d)
  let w : P := ((a:ℤ)-4,(b:ℤ)+4)
  let q : P := ((c:ℤ)+1,(d:ℤ)-3)
  deepGateNW x w q →
    deepIdNW x a b c d<deepCountNW ∧ r.x=x ∧ r.w=w ∧ r.q=q ∧
    r.rank≤24 ∧ r.north≤15 ∧ r.west≤17

instance (x a b c d : ℕ) : Decidable (deepHeadNW x a b c d) :=
  by unfold deepHeadNW; infer_instance

def deepPackNW : Bool :=
  decide (deepBytesNW.size=44*deepCountNW ∧ deepEntryBytesNW.size=3*11*9*4*11*3) &&
  (List.range deepCountNW).all (padCheckNW deepRowsNW deepCountNW) &&
  (List.range 11).all (fun x => (List.range 9).all (fun a => (List.range 4).all (fun b =>
    (List.range 11).all (fun c => (List.range 3).all (fun d => decide (deepHeadNW x a b c d))))))

theorem deepPackedNW : deepPackNW=true := by native_decide

theorem deepTailOKNW : ∀ j<deepCountNW, padCheckNW deepRowsNW deepCountNW j=true := by
  intro j jj
  have h := deepPackedNW
  simp only [deepPackNW,Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.1.2 j (List.mem_range.mpr jj)

theorem deepHeadOKNW {x a b c d : ℕ}
    (hx : x<11) (ha : a<9) (hb : b<4) (hc : c<11) (hd : d<3) :
    deepHeadNW x a b c d := by
  have h := deepPackedNW
  simp only [deepPackNW,Bool.and_eq_true] at h
  have atX := List.all_eq_true.mp h.2 x (List.mem_range.mpr hx)
  have atA := List.all_eq_true.mp atX a (List.mem_range.mpr ha)
  have atB := List.all_eq_true.mp atA b (List.mem_range.mpr hb)
  have atC := List.all_eq_true.mp atB c (List.mem_range.mpr hc)
  exact of_decide_eq_true (List.all_eq_true.mp atC d (List.mem_range.mpr hd))

attribute [irreducible] deepRowsNW

theorem deepReceiveNW {n : ℕ} (large : 25≤n) {x : ℕ} {y : ℤ} {w q : P}
    (hx : x<11) (ww : -4≤w.1 ∧ w.1≤4 ∧ 4≤w.2 ∧ w.2≤7)
    (qq : 1≤q.1 ∧ q.1≤11 ∧ -3≤q.2 ∧ q.2≤-1)
    (gate : deepGateNW x w q) (low : 15≤y) (high : y+17<n) :
    Win n 24 (shift110 x y w) (shift110 x y q) ((x:ℤ),y) := by
  let a := (w.1+4).toNat
  let b := (w.2-4).toNat
  let c := (q.1-1).toNat
  let d := (q.2+3).toNat
  have W : ((a:ℤ)-4,(b:ℤ)+4)=w := by simp [a,b,Prod.ext_iff];omega
  have Q : ((c:ℤ)+1,(d:ℤ)-3)=q := by simp [c,d,Prod.ext_iff];omega
  have proto := deepHeadOKNW hx (a:=a) (b:=b) (c:=c) (d:=d)
    (by dsimp [a];omega) (by dsimp [b];omega) (by dsimp [c];omega) (by dsimp [d];omega)
  simp only [deepHeadNW,W,Q] at proto
  obtain ⟨idx,xx,w0,q0,rank,np,sp⟩ := proto gate
  let j := deepIdNW x a b c d
  change j<deepCountNW at idx
  change (deepRowsNW j).rank≤24 at rank
  change (deepRowsNW j).x=x at xx
  change (deepRowsNW j).w=w at w0
  change (deepRowsNW j).q=q at q0
  change (deepRowsNW j).north≤15 at np
  change (deepRowsNW j).west≤17 at sp
  have mN : ((deepRowsNW j).north:ℤ)≤y := by omega
  have mS : y+((deepRowsNW j).west:ℤ)<n := by omega
  have v := padSoundNW deepRowsNW deepCountNW deepTailOKNW n large
    (deepRowsNW j).rank (j:=j) (y:=y) idx rfl mN mS
  rw [xx,w0,q0] at v
  exact liftBudget v rank

#print axioms deepPackedNW
#print axioms deepReceiveNW
end OMA.S_oeis_a225551.NearWestTrial
