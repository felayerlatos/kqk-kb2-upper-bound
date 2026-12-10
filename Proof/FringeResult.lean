import FringeChecked
import Residual
import Declared
namespace OMA.S_oeis_a225551.CornerFringe
open TimedHandoff StraightTurn KnightRun
open NarrowHandoff (rot rotateWin)

theorem aligned_start {n c r : ℕ} (side : 2 ≤ c ∧ c < n) (high : 1 ≤ r ∧ r+1 < n) :
    Start n ((c:ℤ)-2,(r:ℤ)+1) (c,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | (intro h; have := KnightRun.rayShape h; omega) | (simp [OnBoard,KAdj,Prod.ext_iff] <;> omega)

theorem anchored_depth {n c r s e : ℕ} (board : n=c+s) (height : r=c+e)
    (domain : 5 ≤ s ∧ s ≤ 16 ∧ e ≤ 1) (space : fits n (row (rootId s e))) :
    Win n (row (rootId s e)).d ((c:ℤ)-2,(r:ℤ)+1) (c,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  obtain ⟨hi,hw,hq,hb,_,_,_,_⟩ := entries domain
  have H := bottom row count checked (row (rootId s e)).d (rootId s e) hi (by omega) space
  rw [hw,hq,hb] at H
  convert rotateWin H using 1 <;> simp [rot,Prod.ext_iff] <;> omega

/-- A single true-corner certificate for both height classes and all twelve widths. -/
theorem fixed_widths {n c r s e : ℕ} (board : n=c+s) (height : r=c+e)
    (domain : 5 ≤ s ∧ s ≤ 16 ∧ e ≤ 1) (time : minimumC s e  ≤  c) :
    Win n (2*c+r-2) ((c:ℤ)-2,(r:ℤ)+1) (c,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  obtain ⟨hi,hw,hq,hb,south,west,fuel,_⟩ := entries domain
  have room : fits n (row (rootId s e)) := by unfold fits;omega
  have H := bottom row count checked (2*c+r-2) (rootId s e) hi (by omega) room
  rw [hw,hq,hb] at H
  convert rotateWin H using 1 <;> simp [rot,Prod.ext_iff] <;> omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root_moves {s e : ℕ} (domain : 5 ≤ s ∧ s ≤ 16 ∧ e ≤ 1) :
    (row (rootId s e)).W=((s:ℤ)-e-2,(s:ℤ)+1) ∧
    (row (rootId s e)).Q=((s:ℤ)-e-1,(s:ℤ)-2) ∧ (row (rootId s e)).kids.length=4 := by
  obtain ⟨lo,hi,he⟩ := domain
  interval_cases s <;> interval_cases e <;> decide +kernel

theorem paid_reset {n c r s e : ℕ} (board : n=c+s) (height : r=c+e)
    (domain : 5 ≤ s ∧ s ≤ 16 ∧ e ≤ 1) (time : minimumC s e  ≤  c) :
    WMove n ((c:ℤ)-2,(r:ℤ)+1) (c,r) ((c:ℤ)-2,(r:ℤ)-1) ((c:ℤ)-2,(r:ℤ)+1) ((c:ℤ)+1,r) ∧
    EdgeBridge.After n (2*c+r-3) ((c:ℤ)-2,(r:ℤ)+1) ((c:ℤ)+1,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  obtain ⟨hi,hw,hq,hb,south,west,fuel,_⟩ := entries domain
  obtain ⟨mW,mQ,_⟩ := root_moves domain
  have room : fits n (row (rootId s e)) := by unfold fits;omega
  obtain ⟨move,all⟩ := declared row count checked (2*c+r-2) (rootId s e) hi (by omega) room
  rw [hw,hq,hb,mW,mQ] at move
  rw [hb,mW,mQ] at all
  constructor
  · convert NarrowHandoff.white move using 1 <;> simp [rot,Prod.ext_iff] <;> omega
  · convert rotateAfter all using 1 <;> (try simp [rot,Prod.ext_iff]) <;> omega

theorem all_twelve {n c r : ℕ} (deep : 19 ≤ c) (height : c ≤ r ∧ r ≤ c+1)
    (width : 5 ≤ n-c ∧ n-c ≤ 16) :
    Win n (2*c+r-2) ((c:ℤ)-2,(r:ℤ)+1) (c,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  have dom : 5 ≤ n-c ∧ n-c ≤ 16 ∧ r-c ≤ 1 := by omega
  obtain ⟨_,_,_,_,_,_,_,small⟩ := entries dom
  exact fixed_widths (s:=n-c) (e:=r-c) (by omega) (by omega) dom (by omega)

/-- All physically on-board aligned handoffs, including both extreme widths. -/
theorem all_widths {n c r : ℕ} (deep : 32 ≤ c) (height : c ≤ r ∧ r ≤ c+1) (legal_height : r+1 < n) :
    Win n (2*c+r-2) ((c:ℤ)-2,(r:ℤ)+1) (c,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  by_cases band : 5 ≤ n-c ∧ n-c ≤ 16
  · exact all_twelve (by omega) height band
  apply NarrowHandoff.covered_paid (by omega) height (by omega)
  unfold NarrowHandoff.Covered
  omega

theorem control_16 : Win 16 3 (12,11) (12,12) (14,11) := by
  convert rotateWin (control (n:=16) (by decide)) using 1 <;> decide

def Extra (n c r : ℕ) := 5 ≤ n-c ∧ n-c ≤ 16 ∧ minimumC (n-c) (r-c)  ≤  c
theorem remaining {n c r : ℕ} (hc : 11 ≤ c) (hr : 3 ≤ r) (height : r ≤ c+1)
    (room : c+4 < n) (top : r+4 < n)
    (finish : ∀ (t : ℕ) (i x y : ℤ), t ≤ c-1 → (c:ℤ)+2-r ≤ t →
      0 ≤ i → i < n → |i-x| ≤ 1 → Cell c r x y → 2 ≤ x → ¬SixEntry n c r i x y →
      AlignedHandoff.Relative c r t (i-x) ((c:ℤ)-x) ((r:ℤ)-y) →
      ((c:ℤ)+2-r < t → i=(c:ℤ)-t ∧ i-1 ≤ x ∧ x ≤ i) →
      ¬AlignedHandoff.Paid n c r t i x y → ¬AlignedHandoff.FourEntry c r n i x y →
      ¬(i=x ∧ (r:ℤ)-y=1 ∧ (c:ℤ)-x=2 ∧ NarrowHandoff.Covered n c r) →
      ¬(i=x ∧ (r:ℤ)-y=1 ∧ (c:ℤ)-x=2 ∧ Extra n c r) →
      Win n (2*c+r-t) (i,(r:ℤ)+1) (c,r) (x,y)) :
    Win n (2*c+r) ((c:ℤ),(c:ℤ)+3) (c,r) ((c:ℤ)-2,(r:ℤ)-1) := by
  apply NarrowHandoff.straight_remaining hc hr height room top
  intro t i x y clock early wi on lag p side six rel late paid wide cover
  by_cases h : i=x ∧ (r:ℤ)-y=1 ∧ (c:ℤ)-x=2 ∧ Extra n c r
  · obtain ⟨eq,dy,dx,lo,hi,time⟩ := h
    have tt := AlignedHandoff.aligned_only_two (by omega) hr rel (by omega) dx dy
    rw [show i=(c:ℤ)-2 by omega,show x=(c:ℤ)-2 by omega,show y=(r:ℤ)-1 by omega,tt]
    exact fixed_widths (s:=n-c) (e:=r-c) (by omega) (by omega) (by omega) time
  · exact finish t i x y clock early wi on lag p side six rel late paid wide cover h

#print axioms control_16
#print axioms paid_reset
#print axioms fixed_widths
#print axioms all_twelve
#print axioms all_widths
#print axioms remaining
end OMA.S_oeis_a225551.CornerFringe
