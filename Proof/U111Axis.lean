import U111Tail

namespace OMA.S_oeis_a225551.SolUpper111
open KnightRun SolUpper110
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 12000000

inductive Exit111 | north | northMirror | west | east

def view111 (d : Exit111) (z : P) : P :=
  match d with
  | .north => z
  | .northMirror => (-z.1,z.2)
  | .west => (z.2,z.1)
  | .east => (z.2,-z.1)

structure AxisRow111 where
  r : Row110
  otherNorth : ℕ
  east : ℕ

abbrev DRead111 := ℕ → AxisRow111

def dockIndex111 (a : AxisRow111) (d : Exit111) : ℕ :=
  match d with
  | .north => a.r.north
  | .northMirror => a.otherNorth
  | .west => a.r.west
  | .east => a.east

def checkAxisLink111 (T : Read110) (N : ℕ) (a : AxisRow111) (d : Exit111) : Bool :=
  let j := dockIndex111 a d
  let b := T j
  decide (j<N ∧ b.x≤7 ∧ b.y=7 ∧ b.rank≤26 ∧ b.rank+6≤14+a.r.rank ∧
    b.w=view111 d a.r.w ∧ b.q=view111 d a.r.q)

def checkAxisStep111 (D : DRead111) (N : ℕ) (a : AxisRow111) (f : P) : Bool :=
  let j := a.r.next (slot110 f)
  let b := (D j).r
  decide (j<N) && matches110 a.r b f &&
    decide (1+2*f.2+(b.rank:ℤ)≤(a.r.rank:ℤ))

def checkAxis111 (D : DRead111) (T : Read110) (N NT i : ℕ) : Bool :=
  let a := D i
  let r := a.r
  let full := allows110 1 1 r
  geomWhite110 r.w r.q zero110 r.u r.v &&
  fit110 (-5) 5 r.u && fit110 (-5) 5 r.v &&
  (!full.isEmpty) && full.all (checkAxisStep111 D N a) &&
  checkAxisLink111 T NT a .north && checkAxisLink111 T NT a .northMirror &&
  checkAxisLink111 T NT a .west && checkAxisLink111 T NT a .east

theorem launchAxisTail111 (T : Read110) (NT : ℕ)
    (tails : ∀ j<NT, checkTail111 T NT j=true) {a : AxisRow111} {d : Exit111}
    (link : checkAxisLink111 T NT a d=true) {n k : ℕ} {x : ℤ}
    (lo : 7≤x) (far : x+33<n ∧ 40<(n:ℤ)) (cash : 14+a.r.rank≤k+6) :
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
  have t := tails111 T NT tails n (T j).rank (j:=j) (x:=x) (y:=7)
    idx rfl (by omega) (by rw [bottom];rfl) (by omega) (by omega)
  rw [w,q] at t
  exact liftBudget t (by omega)

/-- Two clock units per rank towards the chosen North. The genuine
side boundaries are alternative stops, not walls of the relative
graph. The six extra units in the presentation are just an encoding
offset for the stored correction, not additional White time. -/
theorem axisWin111 (D : DRead111) (T : Read110) (N NT : ℕ)
    (moves : ∀ i<N, checkAxis111 D T N NT i=true)
    (tails : ∀ i<NT, checkTail111 T NT i=true) {n : ℕ} (large : 75≤n) :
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
    have roomY : y+33<n := by omega
    have Ymax : y+5<n := by omega
    have spec := moves i ii
    simp only [checkAxis111,Bool.and_eq_true] at spec
    rcases spec with ⟨⟨⟨⟨⟨⟨⟨⟨step,u0⟩,v0⟩,live⟩,all⟩,ln⟩,lr⟩,lw⟩,le⟩
    by_cases x7 : x=7
    · have win := launchAxisTail111 T NT tails (n:=n) (k:=k) (a:=a) (d:=.west) lw
        (x:=y) north ⟨roomY,by omega⟩ linkCash
      have q := swapWin win
      simpa [view111,shift110,Prod.swap,r,x7] using q
    by_cases ex7 : x=(n:ℤ)-8
    · let m := (n:ℤ)-1
      have win := launchAxisTail111 T NT tails (n:=n) (k:=k) (a:=a) (d:=.east) le
        (x:=y) north ⟨roomY,by omega⟩ linkCash
      have q := DeepArrival.FileMirror.rotateWin (swapWin win)
      convert q using 1 <;>
        simp [view111,shift110,Prod.swap,DeepArrival.FileMirror.rot,r,Prod.ext_iff] <;> omega
    by_cases y7 : y=7
    · by_cases xx : 2*x≤(n:ℤ)-1
      · have win := launchAxisTail111 T NT tails (n:=n) (k:=k) (a:=a) (d:=.north) ln
          (x:=x) wx ⟨by omega,by omega⟩ linkCash
        simpa [r,view111,y7] using win
      · let m := (n:ℤ)-1-x
        have win := launchAxisTail111 T NT tails (n:=n) (k:=k) (a:=a) (d:=.northMirror) lr
          (x:=m) (by dsimp [m];omega) ⟨by dsimp [m];omega,by omega⟩ linkCash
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

#print axioms launchAxisTail111
#print axioms axisWin111
end OMA.S_oeis_a225551.SolUpper111
