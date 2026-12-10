import Direction
namespace OMA.S_oeis_a225551.AlignedHandoff
open TimedHandoff StraightTurn
open EdgeBridge (offset raw tr up raw_ok near After)
def king (g : Kind) : Pt := (g.lag,(g.d:ℤ)+1)
def queen (g : Kind) : Pt := (g.m,g.d)
def gateOK (row : ℕ → Ext) (N : ℕ) (g : Kind) : Bool :=
  let rs := raw (king g) (queen g) (0,0)
  decide (0 < g.level) && !rs.isEmpty && rs.all fun z =>
    decide (z≠queen g) && g.kids.any fun j =>
      let b := row j
      decide (j < N ∧ king g=recenter z b.s.w ∧ queen g=recenter z b.s.q ∧
        b.level+1 ≤ g.level ∧ 3*z.2+b.s.u ≤ g.u ∧
        Protects z.1 z.2 g.west g.east g.north b.west b.east b.north)
theorem after_gate (row : ℕ → Ext) (N : ℕ) (cert : ∀ i < N, certified row N i=true)
    (g : Kind) (valid : gateOK row N g=true) {n : ℕ} (k : ℕ) (x h : ℤ)
    (floor : 4+g.level ≤ h) (bank : 3*(h-4)+g.u ≤ k)
    (room : Span n x h g.west g.east g.north) :
    After n (k+13) (offset x h (king g)) (offset x h (queen g)) (offset x h (0,0)) := by
  simp only [gateOK,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.all_eq_true] at valid
  obtain ⟨⟨lv,live⟩,all⟩ := valid
  refine ⟨?_,?_⟩
  · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ (by simpa using live : raw (king g) (queen g) (0,0) ≠ [])
    have st := EdgeBridge.neighbor_ok.mp (List.mem_filter.mp hz).1
    simp [near,abs_le] at st
    exact Or.inr ⟨offset x h z,raw_ok.2 ⟨by simp [OnBoard,offset,tr,up];unfold Span at room;omega,hz⟩⟩
  · intro dest move
    let z : Pt := (dest.1-x,dest.2-h)
    have ez : dest=offset x h z := by simp [z,offset,up,tr]
    rw [ez] at move
    have hz := (raw_ok.1 move).2
    obtain ⟨nonq,found⟩ := all z hz
    rw [List.any_eq_true] at found
    obtain ⟨j,_,ok⟩ := found
    simp only [decide_eq_true_eq] at ok
    obtain ⟨hj,hw,hq,lev,cost,sides⟩ := ok
    have st := EdgeBridge.neighbor_ok.mp (List.mem_filter.mp hz).1
    simp [near,abs_le] at st
    have translate (p : Pt) : offset x h (recenter z p)=offset (x+z.1) (h+z.2) p := by
      simp [offset,tr,up,recenter,add_assoc]
    refine ⟨by rw [ez];simpa [offset] using nonq,?_⟩
    rw [hw,hq,translate,translate,ez]
    exact directional_win row N cert k j hj (x+z.1) (h+z.2) (by omega) (by omega)
      (by unfold Span at *;unfold Protects at sides;omega)

end OMA.S_oeis_a225551.AlignedHandoff
