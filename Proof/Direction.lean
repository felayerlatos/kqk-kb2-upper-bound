import Closed
namespace OMA.S_oeis_a225551.AlignedHandoff
open TimedHandoff StraightTurn KnightRun
open EdgeBridge (near raw offset tr up raw_ok)
structure Ext where
  s : Sig
  level : ℕ
  home : ℕ
  west : ℕ
  east : ℕ
  north : ℕ
  deriving Inhabited
structure Kind where
  lag : ℤ
  d : ℕ
  m : ℤ
  level : ℕ
  u : ℕ
  west : ℕ
  east : ℕ
  north : ℕ
  kids : List ℕ
  deriving Inhabited
def Span (n : ℕ) (a h : ℤ) (w e u : ℕ) : Prop :=
  10+(h-4)+w ≤ a ∧ a+10+(h-4)+e < n ∧ h+10+u < n
def Protects (dx dy : ℤ) (w e u W E U : ℕ) : Prop :=
  -dx+dy+W ≤ w ∧ dx+dy+E ≤ e ∧ dy+U ≤ u
instance {dx dy w e u W E U} : Decidable (Protects dx dy w e u W E U) := by unfold Protects;infer_instance
def floorLink (b : Ext) : Prop := b.home < Nsig ∧ b.s.w=(sig b.home).w ∧ b.s.q=(sig b.home).q
instance {b} : Decidable (floorLink b) := by unfold floorLink;infer_instance
def certified (row : ℕ → Ext) (N i : ℕ) : Bool :=
  let b := row i
  sigOK (fun j => (row j).s) N i && decide (b.level≠0 ∨ floorLink b) &&
    b.s.kids.all fun j =>
      let c := row j
      decide (c.level ≤ b.level-1 ∧
        Protects (b.s.W.1-c.s.w.1) (b.s.W.2-c.s.w.2) b.west b.east b.north c.west c.east c.north)

private theorem atFloor {n : ℕ} {a : ℤ} {s : Ext} (link : floorLink s)
    (room : Span n a 4 s.west s.east s.north) :
    Win n 13 (offset a 4 s.s.w) (offset a 4 s.s.q) (a,4) := by
  obtain ⟨hj,hw,hq⟩ := link
  have l := checked_bottom.2
  have f := checked_bottom.1
  simp only [List.all_eq_true,List.mem_range] at f l
  have ok := l s.home hj
  simp only [TimedHandoff.linkOK,decide_eq_true_eq] at ok
  obtain ⟨idx,depth,b,w,q⟩ := ok
  have fit : Fits n a TimedHandoff.frame := by simp [Fits,TimedHandoff.frame];unfold Span at room;omega
  have H := bottom leaf Nleaf f fit 13 _ idx depth
  rw [b,w,q] at H
  rw [hw,hq]
  simpa [offset,tr,up] using H

theorem directional_win (row : ℕ → Ext) (N : ℕ)
    (cert : ∀ i < N, certified row N i=true)
    {n : ℕ} (k i : ℕ) (hi : i < N) (a h : ℤ) (floor : 4+(row i).level ≤ h)
    (bank : 3*(h-4)+(row i).s.u ≤ k)
    (room : Span n a h (row i).west (row i).east (row i).north) :
    Win n (k+13) (offset a h (row i).s.w) (offset a h (row i).s.q) (a,h) := by
  have examine := cert
  simp only [certified,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at examine
  induction k generalizing i a h with
  | zero =>
    have flat : h=4 := by omega
    subst h
    exact atFloor ((examine i hi).1.2.resolve_left (by omega)) room
  | succ k ih =>
    by_cases low : h=4
    · subst h
      exact liftBudget (atFloor ((examine i hi).1.2.resolve_left (by omega)) room) (by omega)
    have ⟨⟨certi,_⟩,moves⟩ := examine i hi
    simp only [sigOK,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,decide_eq_true_eq] at certi
    obtain ⟨⟨wm,live⟩,all⟩ := certi
    have space : 5 ≤ a ∧ a+5 < n ∧ 5 ≤ h ∧ h+5 < n := by unfold Span at room;omega
    have zeroP : offset a h (0,0)=(a,h) := by simp [offset,tr,up]
    rw [Nat.succ_add]
    refine ⟨_,_,by simpa only [zeroP] using whiteFree_ok space wm,?_,?_⟩
    · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ (by simpa using live : raw ((row i).s).W ((row i).s).Q (0,0) ≠ [])
      have st := (EdgeBridge.neighbor_ok.mp (List.mem_filter.mp hz).1)
      simp [near,abs_le] at st
      exact Or.inr ⟨offset a h z,by rw [← zeroP];apply raw_ok.2;exact ⟨by simp [OnBoard,offset,tr,up];omega,hz⟩⟩
    · intro dest move
      let z : Pt := (dest.1-a,dest.2-h)
      have ez : dest=offset a h z := by simp [z,offset,up,tr]
      rw [ez,← zeroP] at move
      have hz := (raw_ok.1 move).2
      obtain ⟨nonq,found⟩ := all z hz
      rw [List.any_eq_true] at found
      obtain ⟨j,hkid,ok⟩ := found
      simp only [decide_eq_true_eq] at ok
      obtain ⟨hj,hw,hq,cost⟩ := ok
      have st := (EdgeBridge.neighbor_ok.mp (List.mem_filter.mp hz).1)
      simp [near,abs_le] at st
      have translate (p : Pt) : offset a h (recenter z p)=offset (a+z.1) (h+z.2) p := by
        simp [offset,tr,up,recenter,add_assoc]
      refine ⟨by rw [ez];simpa [offset] using nonq,?_⟩
      rw [hw,hq,translate,translate,ez]
      have child := moves j hkid
      have dx := congrArg Prod.fst hw
      have dy := congrArg Prod.snd hw
      simp only [recenter] at dx dy
      have ch := child.2
      unfold Protects at ch
      have lev := child.1
      exact ih j hj (a+z.1) (h+z.2) (by omega) (by omega) (by unfold Span at *;omega)
#print axioms directional_win
end OMA.S_oeis_a225551.AlignedHandoff
