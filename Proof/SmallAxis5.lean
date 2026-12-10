import SmallAxisTail5
import U111Packed

namespace OMA.S_oeis_a225551.NearWestFifth
open SolUpper110 SolUpper111 KnightRun
open EdgeBridge (atk)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

def axisLinkPads5 (P0 : TailPadRead5) (a : AxisRow111) (d : Exit111) : Prop :=
  (P0 (dockIndex111 a d)).2≤5 ∧
  match d with
  | .north | .northMirror => (P0 (dockIndex111 a d)).1≤16
  | .west | .east => 2*(P0 (dockIndex111 a d)).1+3≤a.r.rank+23

instance (P0 : TailPadRead5) (a : AxisRow111) (d : Exit111) :
    Decidable (axisLinkPads5 P0 a d) := by
  cases d <;> unfold axisLinkPads5 <;> infer_instance

/-- At the target true edge choose whichever reflection has room.
The two north end witnesses never both need 16 far-side files. -/
def axisNorthPair5 (P0 : TailPadRead5) (a : AxisRow111) : Prop :=
  (P0 (dockIndex111 a .north)).1+(P0 (dockIndex111 a .northMirror)).1≤31

instance (P0 : TailPadRead5) (a : AxisRow111) : Decidable (axisNorthPair5 P0 a) := by
  unfold axisNorthPair5
  infer_instance

/-- The same stored endgame, with separate upper-room bounds instead
of deriving both from the full remaining mate length. -/
theorem launchAxisSmall5 (T : Read110) (P0 : TailPadRead5) (NT : ℕ)
    (tails : ∀ j<NT, checkTail111 T NT j=true)
    (pads : ∀ j<NT, tailPadCheckAxis5 T P0 j=true)
    {a : AxisRow111} {d : Exit111} (link : checkAxisLink111 T NT a d=true)
    {n k : ℕ} {x : ℤ} (lo : 7≤x)
    (east : x+((P0 (dockIndex111 a d)).1:ℤ)<n)
    (south : 7+((P0 (dockIndex111 a d)).2:ℤ)<n)
    (cash : 14+a.r.rank≤k+6) :
    Win n k (shift110 x 7 (view111 d a.r.w)) (shift110 x 7 (view111 d a.r.q)) (x,7) := by
  simp only [checkAxisLink111,decide_eq_true_eq] at link
  obtain ⟨idx,left,bottom,rank,bill,w,q⟩ := link
  let j := dockIndex111 a d
  change j<NT at idx
  change (T j).x≤7 at left
  change (T j).y=7 at bottom
  change (T j).rank≤26 at rank
  change (T j).rank+6≤14+a.r.rank at bill
  change (T j).w=view111 d a.r.w at w
  change (T j).q=view111 d a.r.q at q
  have t := tailsSmallAxis5 T P0 NT tails pads n (T j).rank (j:=j) (x:=x) (y:=7)
    idx rfl (by omega) (by rw [bottom];rfl) east south
  rw [w,q] at t
  exact liftBudget t (by omega)

/-- Weakening the padded-board hypothesis does not synthesize new
interior moves. The stronger invariant is only needed at its actual
three possible true-edge exits. -/
theorem axisWinWithPads5 (D : DRead111) (T : Read110) (P0 : TailPadRead5) (N NT : ℕ)
    (moves : ∀ i<N, checkAxis111 D T N NT i=true)
    (tails : ∀ i<NT, checkTail111 T NT i=true)
    (padOK : ∀ i<NT, tailPadCheckAxis5 T P0 i=true)
    (padLink : ∀ i<N, ∀ d, axisLinkPads5 P0 (D i) d)
    (padPair : ∀ i<N, axisNorthPair5 P0 (D i))
    {n : ℕ} (large : 31≤n) :
    ∀ k : ℕ, ∀ {i : ℕ} {x y : ℤ}, i<N → k≤n-3 →
      7≤x → x≤(n:ℤ)-8 → 7≤y → 2*y+((D i).r.rank:ℤ)≤(k:ℤ)+6 →
      Win n k (shift110 x y (D i).r.w) (shift110 x y (D i).r.q) (x,y) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i x y ii cap wx ex north cash
    let a := D i
    let r := a.r
    change 2*y+(r.rank:ℤ)≤(k:ℤ)+6 at cash
    change Win n k (shift110 x y r.w) (shift110 x y r.q) (x,y)
    have linkCash : 14+a.r.rank≤k+6 := by dsimp [r,a] at *;omega
    have Ymax : y+5<n := by omega
    have spec := moves i ii
    simp only [checkAxis111,Bool.and_eq_true] at spec
    rcases spec with ⟨⟨⟨⟨⟨⟨⟨⟨step,u0⟩,v0⟩,live⟩,all⟩,ln⟩,lr⟩,lw⟩,le⟩
    have pw := (padLink i ii .west)
    have pe := (padLink i ii .east)
    have pn := (padLink i ii .north)
    have pm := (padLink i ii .northMirror)
    simp only [axisLinkPads5] at pw pe pn pm
    by_cases x7 : x=7
    · have win := launchAxisSmall5 T P0 NT tails padOK (n:=n) (k:=k) (a:=a) (d:=.west) lw
        (x:=y) north (by dsimp [a,r] at *;omega) (by dsimp [a] at *;omega) linkCash
      have q := swapWin win
      simpa [view111,shift110,Prod.swap,r,x7] using q
    by_cases ex7 : x=(n:ℤ)-8
    · let m := (n:ℤ)-1
      have win := launchAxisSmall5 T P0 NT tails padOK (n:=n) (k:=k) (a:=a) (d:=.east) le
        (x:=y) north (by dsimp [a,r] at *;omega) (by dsimp [a] at *;omega) linkCash
      have q := DeepArrival.FileMirror.rotateWin (swapWin win)
      convert q using 1 <;>
        simp [view111,shift110,Prod.swap,DeepArrival.FileMirror.rot,r,Prod.ext_iff] <;> omega
    by_cases y7 : y=7
    · have both := padPair i ii
      unfold axisNorthPair5 at both
      by_cases plenty : x+((P0 (dockIndex111 a .north)).1:ℤ)<n
      · have win := launchAxisSmall5 T P0 NT tails padOK (n:=n) (k:=k) (a:=a) (d:=.north) ln
          (x:=x) wx plenty (by dsimp [a] at *;omega) linkCash
        simpa [r,view111,y7] using win
      · let m := (n:ℤ)-1-x
        have win := launchAxisSmall5 T P0 NT tails padOK (n:=n) (k:=k) (a:=a) (d:=.northMirror) lr
          (x:=m) (by dsimp [m];omega) (by dsimp [a,m] at *;omega) (by dsimp [a] at *;omega) linkCash
        have q := DeepArrival.FileMirror.rotateWin win
        convert q using 1 <;>
          simp [view111,shift110,DeepArrival.FileMirror.rot,r,m,y7,Prod.ext_iff] <;> omega
    have UB : OnBoard n (shift110 x y r.u) := by
      have h := of_decide_eq_true u0
      simp [OnBoard,shift110]
      dsimp [r,a] at *;omega
    have VB : OnBoard n (shift110 x y r.v) := by
      have h := of_decide_eq_true v0
      simp [OnBoard,shift110]
      dsimp [r,a] at *;omega
    have menu (f : P) : f∈allows110 1 1 r ↔ BMove n (shift110 x y r.u)
        (shift110 x y r.v) (shift110 x y zero110) (shift110 x y f) := by
      rw [←blackShift110 (by simp [zero110];omega)]
      exact menuSat110 (by simp [zero110];omega)
    cases k with
    | zero => omega
    | succ k =>
      have eq : shift110 x y zero110=(x,y) := by simp [shift110,zero110]
      rw [←eq]
      refine ⟨_,_,whiteShift110 UB VB step,?_,?_⟩
      · change (! (allows110 1 1 r).isEmpty)=true at live
        obtain ⟨d,h⟩ := List.exists_mem_of_ne_nil _ (by simpa using live)
        exact Or.inr ⟨shift110 x y d,(menu d).1 h⟩
      · intro z h
        obtain ⟨f,rfl⟩ := unshift110 x y z
        have next := (menu f).2 h
        have near := neighborBounds110 next
        have edge := List.all_eq_true.mp all f next
        simp only [checkAxisStep111,matches110,Bool.and_eq_true,decide_eq_true_eq] at edge
        rcases edge with ⟨⟨j0,nocap,nw,nq⟩,paid⟩
        let j := r.next (slot110 f)
        change j<N at j0
        change (D j).r.w=minus110 r.u f at nw
        change (D j).r.q=minus110 r.v f at nq
        change 1+2*f.2+((D j).r.rank:ℤ)≤(r.rank:ℤ) at paid
        have w := ih k (by omega) (i:=j) (x:=x+f.1) (y:=y+f.2) j0
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [nw,nq,linkShift110,linkShift110] at w
        exact ⟨fun e => nocap (shiftInj110.mp e),w⟩

def smallAxisPadBytes5 : ByteArray := (include_str "axis-pads.txt").toUTF8
def smallAxisPads5 (i : ℕ) : ℕ × ℕ :=
  (digit110 smallAxisPadBytes5 (2*i),digit110 smallAxisPadBytes5 (2*i+1))

def smallAxesCheck5 : Bool :=
  decide (smallAxisPadBytes5.size=2*NAxisTail111) &&
  (List.range NAxisTail111).all (tailPadCheckAxis5 axisTails111 smallAxisPads5) &&
  (List.range NAxis111).all (fun i =>
    decide (axisLinkPads5 smallAxisPads5 (axisRows111 i) .north ∧
      axisLinkPads5 smallAxisPads5 (axisRows111 i) .northMirror ∧
      axisLinkPads5 smallAxisPads5 (axisRows111 i) .west ∧
      axisLinkPads5 smallAxisPads5 (axisRows111 i) .east ∧
      axisNorthPair5 smallAxisPads5 (axisRows111 i)))

theorem smallAxisPack5 : smallAxesCheck5=true := by native_decide

theorem verifiedSmallAxisTails5 : ∀ i<NAxisTail111,
    tailPadCheckAxis5 axisTails111 smallAxisPads5 i=true := by
  intro i idx
  have c := smallAxisPack5
  simp only [smallAxesCheck5,Bool.and_eq_true] at c
  exact List.all_eq_true.mp c.1.2 i (List.mem_range.mpr idx)

theorem verifiedSmallAxisExits5 : ∀ i<NAxis111, ∀ d,
    axisLinkPads5 smallAxisPads5 (axisRows111 i) d := by
  intro i idx d
  have c := smallAxisPack5
  simp only [smallAxesCheck5,Bool.and_eq_true] at c
  have a := of_decide_eq_true (List.all_eq_true.mp c.2 i (List.mem_range.mpr idx))
  cases d
  · exact a.1
  · exact a.2.1
  · exact a.2.2.1
  · exact a.2.2.2.1

theorem verifiedSmallAxisPairs5 : ∀ i<NAxis111, axisNorthPair5 smallAxisPads5 (axisRows111 i) := by
  intro i idx
  have c := smallAxisPack5
  simp only [smallAxesCheck5,Bool.and_eq_true] at c
  have a := of_decide_eq_true (List.all_eq_true.mp c.2 i (List.mem_range.mpr idx))
  exact a.2.2.2.2

theorem axisWinSmall5 {n : ℕ} (large : 31≤n) :
    ∀ k : ℕ, ∀ {i : ℕ} {x y : ℤ}, i<NAxis111 → k≤n-3 →
      7≤x → x≤(n:ℤ)-8 → 7≤y →
      2*y+((axisRows111 i).r.rank:ℤ)≤(k:ℤ)+6 →
      Win n k (shift110 x y (axisRows111 i).r.w) (shift110 x y (axisRows111 i).r.q) (x,y) :=
  axisWinWithPads5 axisRows111 axisTails111 smallAxisPads5 NAxis111 NAxisTail111
    verifiedAxis111 verifiedAxisTail111 verifiedSmallAxisTails5 verifiedSmallAxisExits5 verifiedSmallAxisPairs5 large

#print axioms axisWinWithPads5
#print axioms smallAxisPack5
#print axioms axisWinSmall5
end OMA.S_oeis_a225551.NearWestFifth
