import CenterEntry

namespace OMA.S_oeis_a225551.Shared
open KnightRun
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false

-- Re-elaborate the existing CentreGeometry ray lemmas against FinishRules.
def DefenseLine (q s : ℤ × ℤ) : Prop :=
  q.1 = s.1 ∨ q.2 = s.2 ∨ q.1 - q.2 = s.1 - s.2 ∨ q.1 + q.2 = s.1 + s.2

private theorem defense_line_of_slide {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ}
    (h : Slide blk q s) : DefenseLine q s := by
  rcases h with ⟨d, hd, k, _, rfl, _⟩
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [DefenseLine] <;> omega

private theorem defense_safe {wk q b : ℤ × ℤ} (h : ¬ DefenseLine q b) :
    ¬ Attacked wk q b :=
  fun hc => h (defense_line_of_slide (blk := fun x => x = wk) hc)

private theorem defense_attack_box_aux {wk q s d : ℤ × ℤ} {k : ℕ}
    (hd : d ∈ dirs) (hk : 1  ≤  k)
    (he : s = (q.1 + (k : ℤ) * d.1, q.2 + (k : ℤ) * d.2))
    (hOutside : (q.1 < wk.1 ∧ s.1 < wk.1) ∨ (q.2 < wk.2 ∧ s.2 < wk.2)) :
    Attacked wk q s := by
  refine ⟨d, hd, k, hk, he, ?_⟩
  intro j _ hj hh
  have hx := congrArg Prod.fst hh
  have hy := congrArg Prod.snd hh
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  subst s
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp at hx hy hOutside <;> omega

private theorem defense_attack_box {wk q s : ℤ × ℤ} (hLine : DefenseLine q s)
    (hDist : s ≠ q)
    (hOutside : (q.1 < wk.1 ∧ s.1 < wk.1) ∨ (q.2 < wk.2 ∧ s.2 < wk.2)) :
    Attacked wk q s := by
  have hne : q.1 ≠ s.1 ∨ q.2 ≠ s.2 := by
    apply Classical.byContradiction
    intro h
    exact hDist (Prod.ext (by omega) (by omega))
  rcases hLine with hx | hy | hd | hd
  · by_cases h : q.2 < s.2
    · refine defense_attack_box_aux (d := (0, 1)) (k := (s.2 - q.2).toNat)
          (by decide) (by omega) ?_ hOutside
      apply Prod.ext <;> dsimp <;> omega
    · refine defense_attack_box_aux (d := (0, -1)) (k := (q.2 - s.2).toNat)
          (by decide) (by omega) ?_ hOutside
      apply Prod.ext <;> dsimp <;> omega
  · by_cases h : q.1 < s.1
    · refine defense_attack_box_aux (d := (1, 0)) (k := (s.1 - q.1).toNat)
          (by decide) (by omega) ?_ hOutside
      apply Prod.ext <;> dsimp <;> omega
    · refine defense_attack_box_aux (d := (-1, 0)) (k := (q.1 - s.1).toNat)
          (by decide) (by omega) ?_ hOutside
      apply Prod.ext <;> dsimp <;> omega
  · by_cases h : q.1 < s.1
    · refine defense_attack_box_aux (d := (1, 1)) (k := (s.1 - q.1).toNat)
          (by decide) (by omega) ?_ hOutside
      apply Prod.ext <;> dsimp <;> omega
    · refine defense_attack_box_aux (d := (-1, -1)) (k := (q.1 - s.1).toNat)
          (by decide) (by omega) ?_ hOutside
      apply Prod.ext <;> dsimp <;> omega
  · by_cases h : q.1 < s.1
    · refine defense_attack_box_aux (d := (1, -1)) (k := (s.1 - q.1).toNat)
          (by decide) (by omega) ?_ hOutside
      apply Prod.ext <;> dsimp <;> omega
    · refine defense_attack_box_aux (d := (-1, 1)) (k := (q.1 - s.1).toNat)
          (by decide) (by omega) ?_ hOutside
      apply Prod.ext <;> dsimp <;> omega

theorem centre_not_attacked {w q b : ℤ × ℤ} (h : ¬ DefenseLine q b) : ¬ Attacked w q b :=
  defense_safe h

theorem centre_attack_leftBelow {w q s : ℤ × ℤ} (h : DefenseLine q s) (hne : s ≠ q)
    (hW : (w.1 < q.1 ∧ w.1 < s.1) ∨ (w.2 < q.2 ∧ w.2 < s.2)) : Attacked w q s := by
  let phantom : ℤ × ℤ := (max q.1 s.1+1,0)
  have ha : Attacked phantom q s := defense_attack_box h hne (Or.inl (by dsimp [phantom]; omega))
  obtain ⟨d,hd,k,hk,eqn,_⟩ := ha
  refine ⟨d,hd,k,hk,eqn,?_⟩
  intro j _ hj hh
  have hx := congrArg Prod.fst hh
  have hy := congrArg Prod.snd hh
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  subst s
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp at hx hy hW <;> omega

/-- Chase on the second rank after the king has crossed the queen's line. -/
private theorem chase2 {n : ℕ} {u : ℤ} (board : u+2<n) (k : ℕ) (i b : ℤ)
    (bounds : 0 ≤ i ∧ 0 ≤ b ∧ b ≤ u ∧ i ≤ u ∧ i-1 ≤ b) (time : 1 ≤ k ∧ u ≤ i+k) :
    Win n k (i,2) (u+2,1) (b,0) := by
  induction k generalizing i b with
  | zero => omega
  | succ k ih =>
    by_cases near : b ≤ i+1
    · have mv : WMove n (i,2) (u+2,1) (b,0) (i,2) (b,1) := by
        right;refine ⟨rfl,by simp [OnBoard];omega,by simp,by simp,(-1,0),by decide,
          (u+2-b).toNat,by omega,by simp [Prod.ext_iff];omega,?_⟩
        intro j _ _;simp
      have m := Rail.head_no_reply n i b (by simp [abs_le];omega)
      exact ⟨_,_,mv,Or.inl m.1,fun z h => (m.2 z h).elim⟩
    · have mv : WMove n (i,2) (u+2,1) (b,0) (i+1,2) (u+2,1) := by
        left;refine ⟨rfl,by simp [OnBoard];omega,by simp [KAdj,Prod.ext_iff],by simp,by simp,
          by simp [KAdj,Prod.ext_iff]⟩
      have sp := fun x y => Rail.rail_replies n (i+1) (u+2) b x y (r:=2) (Or.inl (by omega)) (by omega) (by decide)
      have live := (sp (b-1) 0).2 (by simp [Rail.Escape,Rail.Far];omega)
      refine ⟨_,_,mv,Or.inr ⟨_,live⟩,?_⟩
      rintro ⟨f,g⟩ bm
      obtain ⟨rfl,h⟩ := (sp f g).1 bm
      unfold Rail.Escape Rail.Far at h
      exact ⟨by simp,ih (i+1) f (by omega) (by omega)⟩

private theorem lowRail {n : ℕ} {a u b f g : ℤ} (board : u+2<n)
    (low : 0 ≤ a ∧ a ≤ 1 ∧ a+3 ≤ b ∧ b ≤ u) :
    BMove n (a,a) (u+2,1) (b,0) (f,g) ↔ g=0 ∧ (f=b-1 ∨ f=b+1) ∧ f ≤ u := by
  constructor
  · rintro ⟨on,adj,_,_,safe⟩
    simp [OnBoard] at on
    simp [KAdj,Prod.ext_iff,abs_le] at adj
    have ne : (f,g)≠(u+2,1) := by simp [Prod.ext_iff];omega
    have miss : ¬DefenseLine (u+2,1) (f,g) := fun h =>
      (safe.resolve_left ne) (centre_attack_leftBelow h ne (Or.inl (by dsimp;omega)))
    simp [DefenseLine] at miss
    omega
  · rintro ⟨rfl,side,le⟩
    exact ⟨by simp [OnBoard];omega,by simp [KAdj,Prod.ext_iff,abs_le];omega,
      by simp [Prod.ext_iff];omega,by simp [KAdj,Prod.ext_iff,abs_le];omega,
      Or.inr (centre_not_attacked (by simp [DefenseLine];omega))⟩

/-- Includes the first actual place. The corner king can cross this line
because no black neighbor is behind it on the crossing move. -/
theorem edgeFromCorner {n : ℕ} {u b : ℤ} {q : Sq} (large : 7 ≤ u) (board : u+2<n)
    (close : u-2 ≤ b ∧ b ≤ u)
    (place : WMove n (0,0) q (b,0) (0,0) (u+2,1)) :
    Win n (u.toNat+1) (0,0) q (b,0) := by
  have sp := fun f g => @lowRail n 0 u b f g board (by omega)
  refine ⟨_,_,place,Or.inr ⟨(b-1,0),(sp _ _).2 (by omega)⟩,?_⟩
  rintro ⟨f,g⟩ bm
  obtain ⟨rfl,hf⟩ := (sp f g).1 bm
  refine ⟨by simp,?_⟩
  let k := u.toNat-2
  rw [show u.toNat=(k+1)+1 by dsimp [k];omega]
  have km : WMove n (0,0) (u+2,1) (f,0) (1,1) (u+2,1) := by
    left;refine ⟨rfl,by simp [OnBoard];omega,by norm_num [KAdj,Prod.ext_iff],by simp [Prod.ext_iff];omega,by simp,
      by simp [KAdj,Prod.ext_iff,abs_le];omega⟩
  have sp1 := fun x y => @lowRail n 1 u f x y board (by omega)
  refine ⟨_,_,km,Or.inr ⟨(f-1,0),(sp1 _ _).2 (by omega)⟩,?_⟩
  rintro ⟨h,y⟩ step
  obtain ⟨rfl,sh⟩ := (sp1 h y).1 step
  refine ⟨by simp,?_⟩
  have km2 : WMove n (1,1) (u+2,1) (h,0) (2,2) (u+2,1) := by
    left;refine ⟨rfl,by simp [OnBoard];omega,by norm_num [KAdj,Prod.ext_iff],by simp,by simp,by simp [KAdj,Prod.ext_iff]⟩
  have sp2 := fun x y => Rail.rail_replies n 2 (u+2) h x y (r:=2) (Or.inl (by omega)) (by omega) (by decide)
  refine ⟨_,_,km2,Or.inr ⟨(h-1,0),(sp2 _ _).2 (by simp [Rail.Escape,Rail.Far];omega)⟩,?_⟩
  rintro ⟨z,y⟩ step2
  obtain ⟨rfl,hz⟩ := (sp2 z y).1 step2
  unfold Rail.Escape Rail.Far at hz
  exact ⟨by simp,chase2 board k 2 z (by omega) (by dsimp [k];omega)⟩
theorem edgeKingOne {n : ℕ} {u b : ℤ} {q : Sq} (large : 7 ≤ u) (board : u+2<n)
    (close : u-2 ≤ b ∧ b ≤ u)
    (place : WMove n (1,1) q (b,0) (1,1) (u+2,1)) :
    Win n u.toNat (1,1) q (b,0) := by
  let k := u.toNat-2
  rw [show u.toNat=(k+1)+1 by dsimp [k];omega]
  have sp := fun x y => @lowRail n 1 u b x y board (by omega)
  refine ⟨_,_,place,Or.inr ⟨(b-1,0),(sp _ _).2 (by omega)⟩,?_⟩
  rintro ⟨f,g⟩ bm
  obtain ⟨rfl,hf⟩ := (sp f g).1 bm
  have km : WMove n (1,1) (u+2,1) (f,0) (2,2) (u+2,1) := by
    left;refine ⟨rfl,by simp [OnBoard];omega,by norm_num [KAdj,Prod.ext_iff],by simp,by simp,by simp [KAdj,Prod.ext_iff]⟩
  have sp2 := fun x y => Rail.rail_replies n 2 (u+2) f x y (r:=2) (Or.inl (by omega)) (by omega) (by decide)
  refine ⟨by simp,_,_,km,Or.inr ⟨(f-1,0),(sp2 _ _).2 (by simp [Rail.Escape,Rail.Far];omega)⟩,?_⟩
  rintro ⟨z,y⟩ step
  obtain ⟨rfl,hz⟩ := (sp2 z y).1 step
  unfold Rail.Escape Rail.Far at hz
  exact ⟨by simp,chase2 board k 2 z (by omega) (by dsimp [k];omega)⟩
#print axioms edgeFromCorner
end OMA.S_oeis_a225551.Shared