import DiagonalResult

-- Source: centre-budget/.build/CentreGeometry.lean
namespace OMA.S_oeis_a225551.RefugeBridge

/-- A queen line ignoring all blockers, including equality of squares. -/
def DefenseLine (q s : ℤ × ℤ) : Prop :=
  q.1 = s.1 ∨ q.2 = s.2 ∨ q.1 - q.2 = s.1 - s.2 ∨ q.1 + q.2 = s.1 + s.2

def DefenseNear2 (q b : ℤ × ℤ) : Prop :=
  |q.1 - b.1| ≤ 2 ∧ |q.2 - b.2| ≤ 2

/-- A pair of safe neighboring squares, both touching one of the two strips. -/
def DefensePair (n : ℕ) (q b : ℤ × ℤ) (d : ℤ) : Prop :=
  ∃ u, OnBoard n u ∧ KAdj b u ∧ ¬ DefenseLine q b ∧ ¬ DefenseLine q u ∧
    (b.1 ≤ d ∨ b.2 ≤ d) ∧ (u.1 ≤ d ∨ u.2 ≤ d)

/-- Geometric certificate for any later queen move: capture, stalemate, or a
two-square safe region in a strip widened by at most one. -/
def DefenseLocal : Prop :=
  ∀ (n : ℕ) (q b : ℤ × ℤ), OnBoard n b → OnBoard n q → q ≠ b →
    b.1 + 2 < (n : ℤ) → b.2 + 2 < (n : ℤ) →
      KAdj b q ∨
      (¬ DefenseLine q b ∧ DefenseNear2 q b ∧
        ∀ s, OnBoard n s → KAdj b s → DefenseLine q s) ∨
      ∃ s, OnBoard n s ∧ KAdj b s ∧ DefensePair n q s (min b.1 b.2 + 1)

/-- Geometric certificate for the first queen move in family B. Both safe
squares in the new pair touch a board edge. -/
def DefenseFirst : Prop :=
  ∀ (n : ℕ) (q : ℤ × ℤ) (y : ℤ), 9 ≤ n → (y = 0 ∨ y = 1) → OnBoard n q →
    ¬ DefenseNear2 q (0, y) →
      ∃ s, OnBoard n s ∧ KAdj (0, y) s ∧ DefensePair n q s 0

private theorem defense_line_of_slide {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ}
    (h : Slide blk q s) : DefenseLine q s := by
  rcases h with ⟨d, hd, k, _, rfl, _⟩
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [DefenseLine] <;> omega

private theorem defense_safe {wk q b : ℤ × ℤ} (h : ¬ DefenseLine q b) :
    ¬ Attacked wk q b :=
  fun hc => h (defense_line_of_slide (blk := fun x => x = wk) hc)

private theorem defense_king_excluded {wk b : ℤ × ℤ} {d : ℤ}
    (hx : d + 2 ≤ wk.1) (hy : d + 2 ≤ wk.2)
    (hb : b.1 ≤ d ∨ b.2 ≤ d) : b ≠ wk ∧ ¬ KAdj b wk := by
  constructor
  · intro he
    subst b
    omega
  · rintro ⟨_, hdx, hdy⟩
    simp only [abs_le] at hdx hdy
    omega

private theorem defense_safe_move {n : ℕ} {wk q b s : ℤ × ℤ} {d : ℤ}
    (hwx : d + 2 ≤ wk.1) (hwy : d + 2 ≤ wk.2)
    (hBoard : OnBoard n s) (hAdj : KAdj b s)
    (hSafe : ¬ DefenseLine q s) (hs : s.1 ≤ d ∨ s.2 ≤ d) :
    BMove n wk q b s ∧ s ≠ q := by
  obtain ⟨hEq, hNAdj⟩ := defense_king_excluded hwx hwy hs
  refine ⟨⟨hBoard, hAdj, hEq, hNAdj, Or.inr (defense_safe hSafe)⟩, ?_⟩
  intro h
  subst s
  exact hSafe (Or.inl rfl)

private theorem defense_pair_mono {n : ℕ} {q b : ℤ × ℤ} {d e : ℤ}
    (h : DefensePair n q b d) (hde : d ≤ e) : DefensePair n q b e := by
  obtain ⟨u, hu, hadj, hbsafe, husafe, hd, hu'⟩ := h
  exact ⟨u, hu, hadj, hbsafe, husafe, by omega, by omega⟩

private theorem defense_adj_symm {b s : ℤ × ℤ} (h : KAdj b s) : KAdj s b := by
  obtain ⟨hneq, hx, hy⟩ := h
  exact ⟨Ne.symm hneq, by simp only [abs_le] at hx ⊢; omega,
    by simp only [abs_le] at hy ⊢; omega⟩

private theorem defense_pair_flip {n : ℕ} {q b : ℤ × ℤ} {d : ℤ}
    (hb : OnBoard n b) (h : DefensePair n q b d) :
    ∃ u, OnBoard n u ∧ KAdj b u ∧ DefensePair n q u d := by
  obtain ⟨u, hu, adj, hbSafe, huSafe, hbLow, huLow⟩ := h
  exact ⟨u, hu, adj, b, hb, defense_adj_symm adj, huSafe, hbSafe, huLow, hbLow⟩

private theorem defense_attack_box_aux {wk q s d : ℤ × ℤ} {k : ℕ}
    (hd : d ∈ dirs) (hk : 1 ≤ k)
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

/-- An aligned ray can only be blocked within the bounding box of its endpoints. -/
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

private theorem defense_stalemate {n : ℕ} {wk q b : ℤ × ℤ} {d : ℤ}
    (hwx : d + 3 ≤ wk.1) (hwy : d + 3 ≤ wk.2)
    (hb : b.1 ≤ d ∨ b.2 ≤ d) (hCap : ¬ KAdj b q)
    (hNear : DefenseNear2 q b)
    (hLine : ∀ s, OnBoard n s → KAdj b s → DefenseLine q s) :
    ¬ ∃ s, BMove n wk q b s := by
  rintro ⟨s, hs, hAdj, _, _, hSafe⟩
  have hnq : s ≠ q := by intro he; subst s; exact hCap hAdj
  have hAligned := hLine s hs hAdj
  obtain ⟨_, hx, hy⟩ := hAdj
  obtain ⟨hqx, hqy⟩ := hNear
  simp only [abs_le] at hx hy hqx hqy
  exact (hSafe.resolve_left hnq)
    (defense_attack_box hAligned hnq (by omega))

private def defenseB_queen (n : ℕ) : ℤ × ℤ := ((n : ℤ) - 1, (n : ℤ) - 4)

private def defenseB_strip (Q : ℕ) : ℤ := (Q : ℤ) - 1

private def DefenseBState (n Q : ℕ) (q b : ℤ × ℤ) : Prop :=
  if Q = 0 then q = defenseB_queen n ∧ b.1 = 0 ∧ (b.2 = 0 ∨ b.2 = 1)
  else DefensePair n q b (defenseB_strip Q)

private theorem defenseB_initial_safe {n : ℕ} {y : ℤ} (hn : 9 ≤ n)
    (hy : y = 0 ∨ y = 1) :
    ¬ DefenseLine (defenseB_queen n) (0, y) := by
  unfold DefenseLine defenseB_queen
  dsimp
  omega

/-- The opening queen cannot land within two king steps of a1 or a2. -/
private theorem defenseB_first_far {n : ℕ} {q : ℤ × ℤ} {y : ℤ} (hn : 9 ≤ n)
    (hy : y = 0 ∨ y = 1) (hq : OnBoard n q) (hLine : DefenseLine (defenseB_queen n) q) :
    ¬ DefenseNear2 q (0, y) := by
  intro hNear
  unfold DefenseNear2 at hNear
  unfold DefenseLine defenseB_queen at hLine
  obtain ⟨hx, hy'⟩ := hNear
  change |q.1 - 0| ≤ 2 at hx
  change |q.2 - y| ≤ 2 at hy'
  obtain ⟨hx0, _, hy0, _⟩ := hq
  dsimp at hLine
  simp only [abs_le] at hx hy'
  omega

private theorem defenseB_swap_corner {n : ℕ} {wk : ℤ × ℤ} {y : ℤ}
    (hn : 9 ≤ n) (hwx : 2 ≤ wk.1) (hwy : 2 ≤ wk.2) (hy : y = 0 ∨ y = 1) :
    BMove n wk (defenseB_queen n) (0, y) (0, 1 - y) ∧ (0, 1 - y) ≠ defenseB_queen n := by
  apply defense_safe_move (d := 0) (by omega) (by omega)
  · change 0 ≤ (0 : ℤ) ∧ (0 : ℤ) < (n : ℤ) ∧ 0 ≤ 1 - y ∧ 1 - y < (n : ℤ)
    omega
  · refine ⟨?_, ?_, ?_⟩
    · intro he
      have h : y = 1 - y := congrArg Prod.snd he
      omega
    · change |(0 : ℤ) - 0| ≤ 1
      rw [abs_le]
      omega
    · change |y - (1 - y)| ≤ 1
      rw [abs_le]
      omega
  · exact defenseB_initial_safe hn (by omega)
  · exact Or.inl (by omega)

private theorem defense_progress {b s : ℤ × ℤ} {t : ℕ}
    (hx : b.1 ≤ (t : ℤ)) (hy : b.2 ≤ (t : ℤ)) (ha : KAdj b s) :
    s.1 ≤ ((t + 1 : ℕ) : ℤ) ∧ s.2 ≤ ((t + 1 : ℕ) : ℤ) := by
  obtain ⟨_, hdx, hdy⟩ := ha
  simp only [abs_le] at hdx hdy
  omega

private theorem defenseB_invariant {n : ℕ} (hn : 9 ≤ n)
    (hLocal : DefenseLocal) (hFirst : DefenseFirst) (r K Q : ℕ)
    {wk q b : ℤ × ℤ}
    (hBudget : K + Q + r ≤ n - 2)
    (hWkx : (n : ℤ) - 1 - (K : ℤ) ≤ wk.1)
    (hWky : (n : ℤ) - 1 - (K : ℤ) ≤ wk.2)
    (hBk : OnBoard n b)
    (hBkx : b.1 ≤ ((K + Q : ℕ) : ℤ))
    (hBky : b.2 ≤ ((K + Q : ℕ) : ℤ))
    (hState : DefenseBState n Q q b) :
    ¬ Win n r wk q b := by
  induction r generalizing K Q wk q b with
  | zero => exact fun h => h
  | succ r ih =>
    rintro ⟨wk', q', hWhite, hLive, hReplies⟩
    have hRoomX : b.1 + 2 < (n : ℤ) := by omega
    have hRoomY : b.2 + 2 < (n : ℤ) := by omega
    rcases hWhite with ⟨hQeq, _, ⟨_, hx, hy⟩, _⟩ |
        ⟨hWeq, hQBoard, _, hQne, hQReach⟩
    · subst q'
      simp only [abs_le] at hx hy
      have hX : (n : ℤ) - 1 - ((K + 1 : ℕ) : ℤ) ≤ wk'.1 := by omega
      have hY : (n : ℤ) - 1 - ((K + 1 : ℕ) : ℤ) ≤ wk'.2 := by omega
      by_cases hQ : Q = 0
      · subst Q
        have hS : q = defenseB_queen n ∧ b.1 = 0 ∧ (b.2 = 0 ∨ b.2 = 1) := by
          exact hState
        obtain ⟨hq, hb0, hys⟩ := hS
        subst q
        have hB' : b = (0, b.2) := Prod.ext hb0 rfl
        by_cases hr : r = 0
        · subst r
          have hcheck : ¬ Attacked wk' (defenseB_queen n) b := by
            rw [hB']
            exact defense_safe (defenseB_initial_safe hn hys)
          obtain ⟨s, hs⟩ := hLive.resolve_left hcheck
          exact (hReplies s hs).2
        · have hs : BMove n wk' (defenseB_queen n) b (0, 1 - b.2) := by
            rw [hB']
            exact (defenseB_swap_corner hn (by omega) (by omega) hys).1
          obtain ⟨hsx, hsy⟩ := defense_progress hBkx hBky hs.2.1
          have hState' : DefenseBState n 0 (defenseB_queen n) (0, 1 - b.2) := by
            change defenseB_queen n = defenseB_queen n ∧ (0 : ℤ) = 0 ∧ (1 - b.2 = 0 ∨ 1 - b.2 = 1)
            exact ⟨rfl, rfl, by omega⟩
          exact ih (K + 1) 0 (by omega) hX hY hs.1 (by omega) (by omega)
            hState' (hReplies _ hs).2
      · have hPair : DefensePair n q b (defenseB_strip Q) := by
          simpa only [DefenseBState, if_neg hQ] using hState
        obtain ⟨u, hu, hAdj, hPair'⟩ := defense_pair_flip hBk hPair
        obtain ⟨v, hv, hav, huSafe, hvSafe, hul, hvl⟩ := hPair'
        have hLowX : defenseB_strip Q + 2 ≤ wk'.1 := by unfold defenseB_strip; omega
        have hLowY : defenseB_strip Q + 2 ≤ wk'.2 := by unfold defenseB_strip; omega
        obtain ⟨hMove, _⟩ := defense_safe_move hLowX hLowY hu hAdj huSafe hul
        obtain ⟨hsx, hsy⟩ := defense_progress hBkx hBky hAdj
        have hState' : DefenseBState n Q q u := by
          simp only [DefenseBState, if_neg hQ]
          exact ⟨v, hv, hav, huSafe, hvSafe, hul, hvl⟩
        exact ih (K + 1) Q (by omega) hX hY hu (by omega) (by omega)
          hState' (hReplies _ hMove).2
    · subst wk'
      have hStripX : defenseB_strip (Q + 1) + 2 ≤ wk.1 := by unfold defenseB_strip; omega
      have hStripY : defenseB_strip (Q + 1) + 2 ≤ wk.2 := by unfold defenseB_strip; omega
      have hContinue : ∀ s, OnBoard n s → KAdj b s →
          DefensePair n q' s (defenseB_strip (Q + 1)) → False := by
        intro s hs hAdj hPair
        obtain ⟨u, hu, hadj, hsSafe, huSafe, hsLow, huLow⟩ := hPair
        obtain ⟨hMove, _⟩ := defense_safe_move hStripX hStripY hs hAdj hsSafe hsLow
        obtain ⟨hsx, hsy⟩ := defense_progress hBkx hBky hAdj
        have hState' : DefenseBState n (Q + 1) q' s := by
          unfold DefenseBState
          rw [if_neg (show Q + 1 ≠ 0 by omega)]
          exact ⟨u, hu, hadj, hsSafe, huSafe, hsLow, huLow⟩
        exact ih K (Q + 1) (by omega) hWkx hWky hs (by omega) (by omega)
          hState' (hReplies _ hMove).2
      by_cases hQ : Q = 0
      · subst Q
        obtain ⟨hq, hb0, hys⟩ := (hState :
          q = defenseB_queen n ∧ b.1 = 0 ∧ (b.2 = 0 ∨ b.2 = 1))
        subst q
        have hB' : b = (0, b.2) := Prod.ext hb0 rfl
        have hFar := defenseB_first_far hn hys hQBoard
          (defense_line_of_slide (blk := fun s => s = wk ∨ s = b) hQReach)
        obtain ⟨s, hs, hAdj, hPair⟩ := hFirst n q' b.2 hn hys hQBoard hFar
        apply hContinue s hs
        · rw [hB']; exact hAdj
        · exact defense_pair_mono hPair (by unfold defenseB_strip; omega)
      · have hPair : DefensePair n q b (defenseB_strip Q) := by
          simpa only [DefenseBState, if_neg hQ] using hState
        obtain ⟨_, _, _, _, _, hbLow, _⟩ := hPair
        rcases hLocal n q' b hBk hQBoard hQne hRoomX hRoomY with hCap | hStale | hSafe
        · have ⟨_, hqx, hqy⟩ := hCap
          simp only [abs_le] at hqx hqy
          have hLow : q'.1 ≤ defenseB_strip (Q + 1) ∨
              q'.2 ≤ defenseB_strip (Q + 1) := by
            unfold defenseB_strip at *
            omega
          obtain ⟨hne, hnAdj⟩ := defense_king_excluded hStripX hStripY hLow
          have hMove : BMove n wk q' b q' := ⟨hQBoard, hCap, hne, hnAdj, Or.inl rfl⟩
          exact (hReplies q' hMove).1 rfl
        · obtain ⟨hSafe, hNear, hAll⟩ := hStale
          by_cases hCap : KAdj b q'
          · have ⟨_, hqx, hqy⟩ := hCap
            simp only [abs_le] at hqx hqy
            have hLow : q'.1 ≤ defenseB_strip (Q + 1) ∨
                q'.2 ≤ defenseB_strip (Q + 1) := by
              unfold defenseB_strip at *
              omega
            obtain ⟨hne, hnAdj⟩ := defense_king_excluded hStripX hStripY hLow
            exact (hReplies q' ⟨hQBoard, hCap, hne, hnAdj, Or.inl rfl⟩).1 rfl
          · have hX : defenseB_strip Q + 3 ≤ wk.1 := by unfold defenseB_strip; omega
            have hY : defenseB_strip Q + 3 ≤ wk.2 := by unfold defenseB_strip; omega
            exact (defense_stalemate hX hY hbLow hCap hNear hAll)
              (hLive.resolve_left (defense_safe hSafe))
        · obtain ⟨s, hs, hAdj, hPair⟩ := hSafe
          have hD : min b.1 b.2 + 1 ≤ defenseB_strip (Q + 1) := by
            unfold defenseB_strip at *
            rcases hbLow with hx | hy
            · have := Int.min_le_left b.1 b.2
              omega
            · have := Int.min_le_right b.1 b.2
              omega
          exact hContinue s hs hAdj (defense_pair_mono hPair hD)

/-- Conditional on the two local geometry certificates, family B cannot be
won in n-2 white moves (or fewer), against all legal White play. -/
theorem corner_family_B_no_win_short {n k : ℕ}
    (hn : 9 ≤ n) (hk : k ≤ n - 2)
    (hLocal : DefenseLocal) (hFirst : DefenseFirst) :
    ¬ Win n k ((n : ℤ) - 1, (n : ℤ) - 1) ((n : ℤ) - 1, (n : ℤ) - 4) (0, 0) := by
  apply defenseB_invariant hn hLocal hFirst k 0 0
  · omega
  · change (n : ℤ) - 1 - 0 ≤ (n : ℤ) - 1
    omega
  · change (n : ℤ) - 1 - 0 ≤ (n : ℤ) - 1
    omega
  · change 0 ≤ (0 : ℤ) ∧ (0 : ℤ) < (n : ℤ) ∧ 0 ≤ (0 : ℤ) ∧ (0 : ℤ) < (n : ℤ)
    omega
  · decide
  · decide
  · exact ⟨rfl, rfl, Or.inl rfl⟩


end OMA.S_oeis_a225551.RefugeBridge
namespace OMA.S_oeis_a225551.RefugeBridge

set_option maxHeartbeats 10000000 in
private theorem defenseLocal_arith_corner (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) 
    (hfar : x ≤ -2 ∨ 2 ≤ x ∨ y ≤ -2 ∨ 2 ≤ y) :
    (¬ DefenseLine (x,y) (0, 1) ∧ ¬ DefenseLine (x,y) (0, 0)) ∨
    (¬ DefenseLine (x,y) (1, 0) ∧ ¬ DefenseLine (x,y) (2, 1)) ∨
    (¬ DefenseLine (x,y) (1, 0) ∧ ¬ DefenseLine (x,y) (0, 0)) ∨
    (¬ DefenseLine (x,y) (0, 1) ∧ ¬ DefenseLine (x,y) (1, 1)) ∨
    (¬ DefenseLine (x,y) (0, 1) ∧ ¬ DefenseLine (x,y) (1, 0)) ∨
    (¬ DefenseLine (x,y) (1, 0) ∧ ¬ DefenseLine (x,y) (1, 1)) ∨
    (¬ DefenseLine (x,y) (0, 1) ∧ ¬ DefenseLine (x,y) (1, 2)) ∨
    ((x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)) := by
  by_cases h0 : x-y = 0
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega))))))
  · by_cases h1 : x = 0
    · by_cases h2 : y = 2
      · exact (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))
      · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))))))
    · by_cases h2 : x+y = 2
      · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega))))))))
      · by_cases h3 : y = 0
        · exact (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))))
        · by_cases h4 : x+y = 3
          · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))))
          · by_cases h5 : x = 1
            · exact (Or.inl (by simp only [DefenseLine]; omega))
            · by_cases h6 : x = 2
              · exact (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega))))
              · by_cases h7 : y = 1
                · exact (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega))))
                · by_cases h8 : y = 2
                  · exact (Or.inl (by simp only [DefenseLine]; omega))
                  · by_cases h9 : x-y = -1
                    · exact (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))
                    · exact (Or.inl (by simp only [DefenseLine]; omega))

set_option maxHeartbeats 10000000 in
private theorem defenseLocal_arith_left (x y : ℤ) (hx : 0 ≤ x) 
    (hfar : x ≤ -2 ∨ 2 ≤ x ∨ y ≤ -2 ∨ 2 ≤ y) :
    (¬ DefenseLine (x,y) (1, (-1)) ∧ ¬ DefenseLine (x,y) (1, 0)) ∨
    (¬ DefenseLine (x,y) (0, 1) ∧ ¬ DefenseLine (x,y) (0, 0)) ∨
    (¬ DefenseLine (x,y) (0, 1) ∧ ¬ DefenseLine (x,y) (1, 1)) ∨
    (¬ DefenseLine (x,y) (0, (-1)) ∧ ¬ DefenseLine (x,y) (0, 0)) ∨
    (¬ DefenseLine (x,y) (1, (-1)) ∧ ¬ DefenseLine (x,y) (0, 0)) ∨
    (¬ DefenseLine (x,y) (1, 0) ∧ ¬ DefenseLine (x,y) (1, 1)) ∨
    (¬ DefenseLine (x,y) (1, 1) ∧ ¬ DefenseLine (x,y) (0, 0)) ∨
    (¬ DefenseLine (x,y) (0, 1) ∧ ¬ DefenseLine (x,y) (1, 2)) := by
  by_cases h0 : x-y = -1
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))))
  · by_cases h1 : x = 1
    · exact (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))
    · by_cases h2 : x-y = 0
      · exact (Or.inl (by simp only [DefenseLine]; omega))
      · by_cases h3 : x-y = 1
        · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega))))))
        · by_cases h4 : x+y = 0
          · exact (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega))))
          · by_cases h5 : x+y = 1
            · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega))))))))
            · by_cases h6 : y = -1
              · exact (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))
              · by_cases h7 : y = 1
                · exact (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))))
                · by_cases h8 : x+y = -1
                  · exact (Or.inl (by simp only [DefenseLine]; omega))
                  · by_cases h9 : x = 0
                    · by_cases h10 : y = 2
                      · exact (Or.inl (by simp only [DefenseLine]; omega))
                      · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))))))
                    · by_cases h10 : y = 0
                      · by_cases h11 : x-y = 2
                        · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp only [DefenseLine]; omega))))))))
                        · exact (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega))))
                      · exact (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))

set_option maxHeartbeats 10000000 in
private theorem defenseLocal_arith_bottom (x y : ℤ) (hy : 0 ≤ y) 
    (hfar : x ≤ -2 ∨ 2 ≤ x ∨ y ≤ -2 ∨ 2 ≤ y) :
    (¬ DefenseLine (x,y) ((-1), 1) ∧ ¬ DefenseLine (x,y) (0, 1)) ∨
    (¬ DefenseLine (x,y) (1, 0) ∧ ¬ DefenseLine (x,y) (0, 0)) ∨
    (¬ DefenseLine (x,y) (1, 0) ∧ ¬ DefenseLine (x,y) (1, 1)) ∨
    (¬ DefenseLine (x,y) ((-1), 0) ∧ ¬ DefenseLine (x,y) (0, 0)) ∨
    (¬ DefenseLine (x,y) ((-1), 1) ∧ ¬ DefenseLine (x,y) (0, 0)) ∨
    (¬ DefenseLine (x,y) (0, 1) ∧ ¬ DefenseLine (x,y) (1, 1)) ∨
    (¬ DefenseLine (x,y) (1, 1) ∧ ¬ DefenseLine (x,y) (0, 0)) ∨
    (¬ DefenseLine (x,y) (1, 0) ∧ ¬ DefenseLine (x,y) (2, 1)) := by
  by_cases h0 : x-y = -1
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega))))))
  · by_cases h1 : x-y = 0
    · exact (Or.inl (by simp only [DefenseLine]; omega))
    · by_cases h2 : x-y = 1
      · exact (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))))
      · by_cases h3 : y = 1
        · exact (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))
        · by_cases h4 : x+y = 0
          · exact (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega))))
          · by_cases h5 : x+y = 1
            · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega))))))))
            · by_cases h6 : x = -1
              · exact (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))
              · by_cases h7 : x = 1
                · exact (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))))
                · by_cases h8 : x+y = -1
                  · exact (Or.inl (by simp only [DefenseLine]; omega))
                  · by_cases h9 : y = 0
                    · by_cases h10 : x = 2
                      · exact (Or.inl (by simp only [DefenseLine]; omega))
                      · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))))))
                    · by_cases h10 : x = 0
                      · by_cases h11 : x-y = -2
                        · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp only [DefenseLine]; omega))))))))
                        · exact (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega))))
                      · exact (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))

set_option maxHeartbeats 10000000 in
private theorem defenseLocal_arith_inside (x y : ℤ) 
    (hfar : x ≤ -2 ∨ 2 ≤ x ∨ y ≤ -2 ∨ 2 ≤ y) :
    (¬ DefenseLine (x,y) ((-1), (-1)) ∧ ¬ DefenseLine (x,y) ((-1), 0)) ∨
    (¬ DefenseLine (x,y) ((-1), 1) ∧ ¬ DefenseLine (x,y) (0, 1)) ∨
    (¬ DefenseLine (x,y) (1, 0) ∧ ¬ DefenseLine (x,y) (0, 0)) ∨
    (¬ DefenseLine (x,y) (1, 1) ∧ ¬ DefenseLine (x,y) (0, 0)) ∨
    (¬ DefenseLine (x,y) ((-1), (-1)) ∧ ¬ DefenseLine (x,y) (0, (-1))) ∨
    (¬ DefenseLine (x,y) ((-1), 0) ∧ ¬ DefenseLine (x,y) ((-1), 1)) ∨
    (¬ DefenseLine (x,y) (0, (-1)) ∧ ¬ DefenseLine (x,y) (1, (-1))) := by
  by_cases h0 : x-y = 0
  · exact (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))
  · by_cases h1 : x+y = 0
    · exact (Or.inl (by simp only [DefenseLine]; omega))
    · by_cases h2 : x+y = 1
      · exact (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))))
      · by_cases h3 : y = -1
        · exact (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega))))
        · by_cases h4 : x-y = -1
          · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega))))))
          · by_cases h5 : x = 0
            · by_cases h6 : x-y = -2
              · exact (Or.inl (by simp only [DefenseLine]; omega))
              · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))))))
            · by_cases h6 : y = 0
              · by_cases h7 : x-y = -2
                · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp only [DefenseLine]; omega)))))))
                · exact (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))
              · by_cases h7 : x-y = 2
                · exact (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega))))
                · by_cases h8 : x-y = -2
                  · exact (Or.inl (by simp only [DefenseLine]; omega))
                  · by_cases h9 : x = 1
                    · exact (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))
                    · by_cases h10 : x-y = 1
                      · by_cases h11 : x = -1
                        · exact (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))))
                        · exact (Or.inl (by simp only [DefenseLine]; omega))
                      · exact (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega))))

private theorem defenseLocal_translate {bx byy qx qy sx sy : ℤ}
    (h : ¬ DefenseLine (qx-bx,qy-byy) (sx,sy)) :
    ¬ DefenseLine (qx,qy) (bx+sx,byy+sy) := by
  simp only [DefenseLine] at *
  omega

private theorem defenseLocal_pair {n : ℕ} {q b s u : ℤ × ℤ}
    (hsafe : ¬ DefenseLine q s) (husafe : ¬ DefenseLine q u)
    (hs : OnBoard n s) (hu : OnBoard n u) (hbs : KAdj b s) (hsu : KAdj s u)
    (hsl : s.1 ≤ min b.1 b.2 + 1 ∨ s.2 ≤ min b.1 b.2 + 1)
    (hul : u.1 ≤ min b.1 b.2 + 1 ∨ u.2 ≤ min b.1 b.2 + 1) :
    ∃ v, OnBoard n v ∧ KAdj b v ∧ DefensePair n q v (min b.1 b.2 + 1) :=
  ⟨s,hs,hbs,u,hu,hsu,hsafe,husafe,hsl,hul⟩

private theorem defenseLocal_adj_num {x y u v : ℤ}
    (hn : x ≠ u ∨ y ≠ v) (hx : -1 ≤ x-u ∧ x-u ≤ 1) (hy : -1 ≤ y-v ∧ y-v ≤ 1) :
    KAdj (x,y) (u,v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have hhx := congrArg Prod.fst he
    have hhy := congrArg Prod.snd he
    dsimp at hhx hhy
    omega
  · simpa only [abs_le] using hx
  · simpa only [abs_le] using hy

private theorem defenseLocal_stale {x y : ℤ} {n : ℕ}
    (h : (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)) :
    ¬ DefenseLine (x,y) (0,0) ∧ DefenseNear2 (x,y) (0,0) ∧
    ∀ s, OnBoard n s → KAdj (0,0) s → DefenseLine (x,y) s := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [DefenseLine]
    omega
  · simp only [DefenseNear2, abs_le]
    omega
  · intro s hb ha
    rcases s with ⟨sx,sy⟩
    rcases hb with ⟨h0,_,h1,_⟩
    rcases ha with ⟨hne,hx,hy⟩
    simp only [abs_le] at hx hy
    have hne' : sx ≠ 0 ∨ sy ≠ 0 := by
      apply Classical.byContradiction; intro hbad
      apply hne
      apply Prod.ext <;> dsimp <;> omega
    simp only [DefenseLine]
    omega

theorem defenseLocal_verified : DefenseLocal := by
  intro n q b hb hq hneq hrx hry
  rcases q with ⟨qx,qy⟩
  rcases b with ⟨bx,byy⟩
  rcases hb with ⟨hb0,_,hb1,_⟩
  rcases hq with ⟨hq0,_,hq1,_⟩
  dsimp at hb0 hb1 hq0 hq1 hrx hry
  by_cases hAdj : KAdj (bx,byy) (qx,qy)
  · exact Or.inl hAdj
  apply Or.inr
  have hFar : qx-bx ≤ -2 ∨ 2 ≤ qx-bx ∨ qy-byy ≤ -2 ∨ 2 ≤ qy-byy := by
    apply Classical.byContradiction; intro h
    apply hAdj
    refine ⟨Ne.symm hneq, ?_, ?_⟩ <;> rw [abs_le] <;> dsimp <;> omega
  by_cases hX : bx = 0
  · by_cases hY : byy = 0

    · rcases defenseLocal_arith_corner (qx-bx) (qy-byy) (by omega) (by omega) hFar with h | h | h | h | h | h | h | h
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (0), byy + (1))) (u := (bx + (0), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (1), byy + (0))) (u := (bx + (2), byy + (1)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (1), byy + (0))) (u := (bx + (0), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (0), byy + (1))) (u := (bx + (1), byy + (1)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (0), byy + (1))) (u := (bx + (1), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (1), byy + (0))) (u := (bx + (1), byy + (1)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (0), byy + (1))) (u := (bx + (1), byy + (2)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inl
        have hs : (qx = 1 ∧ qy = 2) ∨ (qx = 2 ∧ qy = 1) := by omega
        subst bx
        subst byy
        exact defenseLocal_stale hs
    · rcases defenseLocal_arith_left (qx-bx) (qy-byy) (by omega) hFar with h | h | h | h | h | h | h | h
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (1), byy + (-1))) (u := (bx + (1), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (0), byy + (1))) (u := (bx + (0), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (0), byy + (1))) (u := (bx + (1), byy + (1)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (0), byy + (-1))) (u := (bx + (0), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (1), byy + (-1))) (u := (bx + (0), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (1), byy + (0))) (u := (bx + (1), byy + (1)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (1), byy + (1))) (u := (bx + (0), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (0), byy + (1))) (u := (bx + (1), byy + (2)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
  · by_cases hY : byy = 0
    · rcases defenseLocal_arith_bottom (qx-bx) (qy-byy) (by omega) hFar with h | h | h | h | h | h | h | h
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (-1), byy + (1))) (u := (bx + (0), byy + (1)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (1), byy + (0))) (u := (bx + (0), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (1), byy + (0))) (u := (bx + (1), byy + (1)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (-1), byy + (0))) (u := (bx + (0), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (-1), byy + (1))) (u := (bx + (0), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (0), byy + (1))) (u := (bx + (1), byy + (1)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (1), byy + (1))) (u := (bx + (0), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (1), byy + (0))) (u := (bx + (2), byy + (1)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
    · rcases defenseLocal_arith_inside (qx-bx) (qy-byy) hFar with h | h | h | h | h | h | h
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (-1), byy + (-1))) (u := (bx + (-1), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (-1), byy + (1))) (u := (bx + (0), byy + (1)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (1), byy + (0))) (u := (bx + (0), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (1), byy + (1))) (u := (bx + (0), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (-1), byy + (-1))) (u := (bx + (0), byy + (-1)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (-1), byy + (0))) (u := (bx + (-1), byy + (1)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply defenseLocal_pair (s := (bx + (0), byy + (-1))) (u := (bx + (1), byy + (-1)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)


end OMA.S_oeis_a225551.RefugeBridge

namespace OMA.S_oeis_a225551.RefugeBridge

def CentreStale (n : ℕ) (q b : ℤ × ℤ) : Prop :=
  ¬ DefenseLine q b ∧ DefenseNear2 q b ∧ ∀ s, OnBoard n s → KAdj b s → DefenseLine q s

def CentreWindow (b s : ℤ × ℤ) : Prop :=
  b.1-1 ≤ s.1 ∧ s.1 ≤ b.1+2 ∧ b.2-1 ≤ s.2 ∧ s.2 ≤ b.2+2

def CentreLinked (n : ℕ) (q b s u : ℤ × ℤ) : Prop :=
  OnBoard n s ∧ KAdj b s ∧ OnBoard n u ∧ KAdj s u ∧ ¬ DefenseLine q s ∧ ¬ DefenseLine q u

private theorem bounded_witness {n : ℕ} {q b s u : ℤ × ℤ}
    (hsafe : ¬ DefenseLine q s) (husafe : ¬ DefenseLine q u)
    (hs : OnBoard n s) (hu : OnBoard n u) (hbs : KAdj b s) (hsu : KAdj s u)
    (hsx : b.1-1 ≤ s.1) (hsx' : s.1 ≤ b.1+2) (hsy : b.2-1 ≤ s.2) (hsy' : s.2 ≤ b.2+2)
    (hux : b.1-1 ≤ u.1) (hux' : u.1 ≤ b.1+2) (huy : b.2-1 ≤ u.2) (huy' : u.2 ≤ b.2+2) :
    ∃ v t, CentreLinked n q b v t ∧ CentreWindow b v ∧ CentreWindow b t :=
  ⟨s,u,⟨hs,hbs,hu,hsu,hsafe,husafe⟩,⟨hsx,hsx',hsy,hsy'⟩,⟨hux,hux',huy,huy'⟩⟩

theorem centre_local_window : ∀ (n : ℕ) (q b : ℤ × ℤ), OnBoard n b → OnBoard n q → q ≠ b →
    b.1+2 < (n:ℤ) → b.2+2 < (n:ℤ) →
    KAdj b q ∨ CentreStale n q b ∨
    ∃ s u, CentreLinked n q b s u ∧ CentreWindow b s ∧ CentreWindow b u := by

  intro n q b hb hq hneq hrx hry
  rcases q with ⟨qx,qy⟩
  rcases b with ⟨bx,byy⟩
  rcases hb with ⟨hb0,_,hb1,_⟩
  rcases hq with ⟨hq0,_,hq1,_⟩
  dsimp at hb0 hb1 hq0 hq1 hrx hry
  by_cases hAdj : KAdj (bx,byy) (qx,qy)
  · exact Or.inl hAdj
  apply Or.inr
  have hFar : qx-bx ≤ -2 ∨ 2 ≤ qx-bx ∨ qy-byy ≤ -2 ∨ 2 ≤ qy-byy := by
    apply Classical.byContradiction; intro h
    apply hAdj
    refine ⟨Ne.symm hneq, ?_, ?_⟩ <;> rw [abs_le] <;> dsimp <;> omega
  by_cases hX : bx = 0
  · by_cases hY : byy = 0

    · rcases defenseLocal_arith_corner (qx-bx) (qy-byy) (by omega) (by omega) hFar with h | h | h | h | h | h | h | h
      · apply Or.inr
        apply bounded_witness (s := (bx + (0), byy + (1))) (u := (bx + (0), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply bounded_witness (s := (bx + (1), byy + (0))) (u := (bx + (2), byy + (1)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply bounded_witness (s := (bx + (1), byy + (0))) (u := (bx + (0), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply bounded_witness (s := (bx + (0), byy + (1))) (u := (bx + (1), byy + (1)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply bounded_witness (s := (bx + (0), byy + (1))) (u := (bx + (1), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply bounded_witness (s := (bx + (1), byy + (0))) (u := (bx + (1), byy + (1)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply bounded_witness (s := (bx + (0), byy + (1))) (u := (bx + (1), byy + (2)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inl
        have hs : (qx = 1 ∧ qy = 2) ∨ (qx = 2 ∧ qy = 1) := by omega
        subst bx
        subst byy
        exact defenseLocal_stale hs
    · rcases defenseLocal_arith_left (qx-bx) (qy-byy) (by omega) hFar with h | h | h | h | h | h | h | h
      · apply Or.inr
        apply bounded_witness (s := (bx + (1), byy + (-1))) (u := (bx + (1), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply bounded_witness (s := (bx + (0), byy + (1))) (u := (bx + (0), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply bounded_witness (s := (bx + (0), byy + (1))) (u := (bx + (1), byy + (1)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply bounded_witness (s := (bx + (0), byy + (-1))) (u := (bx + (0), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply bounded_witness (s := (bx + (1), byy + (-1))) (u := (bx + (0), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply bounded_witness (s := (bx + (1), byy + (0))) (u := (bx + (1), byy + (1)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply bounded_witness (s := (bx + (1), byy + (1))) (u := (bx + (0), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply bounded_witness (s := (bx + (0), byy + (1))) (u := (bx + (1), byy + (2)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
  · by_cases hY : byy = 0
    · rcases defenseLocal_arith_bottom (qx-bx) (qy-byy) (by omega) hFar with h | h | h | h | h | h | h | h
      · apply Or.inr
        apply bounded_witness (s := (bx + (-1), byy + (1))) (u := (bx + (0), byy + (1)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply bounded_witness (s := (bx + (1), byy + (0))) (u := (bx + (0), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply bounded_witness (s := (bx + (1), byy + (0))) (u := (bx + (1), byy + (1)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply bounded_witness (s := (bx + (-1), byy + (0))) (u := (bx + (0), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply bounded_witness (s := (bx + (-1), byy + (1))) (u := (bx + (0), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply bounded_witness (s := (bx + (0), byy + (1))) (u := (bx + (1), byy + (1)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply bounded_witness (s := (bx + (1), byy + (1))) (u := (bx + (0), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply bounded_witness (s := (bx + (1), byy + (0))) (u := (bx + (2), byy + (1)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
    · rcases defenseLocal_arith_inside (qx-bx) (qy-byy) hFar with h | h | h | h | h | h | h
      · apply Or.inr
        apply bounded_witness (s := (bx + (-1), byy + (-1))) (u := (bx + (-1), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply bounded_witness (s := (bx + (-1), byy + (1))) (u := (bx + (0), byy + (1)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply bounded_witness (s := (bx + (1), byy + (0))) (u := (bx + (0), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply bounded_witness (s := (bx + (1), byy + (1))) (u := (bx + (0), byy + (0)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply bounded_witness (s := (bx + (-1), byy + (-1))) (u := (bx + (0), byy + (-1)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply bounded_witness (s := (bx + (-1), byy + (0))) (u := (bx + (-1), byy + (1)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)
      · apply Or.inr
        apply bounded_witness (s := (bx + (0), byy + (-1))) (u := (bx + (1), byy + (-1)))
        · exact defenseLocal_translate h.1
        · exact defenseLocal_translate h.2
        all_goals first | (unfold OnBoard; dsimp; omega) | (apply defenseLocal_adj_num <;> omega) | (dsimp; omega)

theorem centre_not_attacked {w q b : ℤ × ℤ} (h : ¬ DefenseLine q b) : ¬ Attacked w q b :=
  defense_safe h

theorem centre_king_symm {s b : ℤ × ℤ} (h : KAdj s b) : KAdj b s := defense_adj_symm h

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

end OMA.S_oeis_a225551.RefugeBridge


-- Source: centre-budget/CentreBudget.lean

namespace OMA.S_oeis_a225551.RefugeBridge

private def fl (i : Bool) (z x : ℤ) := if i then z-x else x
private def frame (i j : Bool) (z : ℤ) (p : ℤ × ℤ) :=
  (fl i z p.1, fl j z p.2)
private def face (n : ℕ) (x : ℤ) : Bool := decide ((n:ℤ)-2 ≤ x)

@[simp] private theorem frame_twice (i j : Bool) (z : ℤ) (p : ℤ × ℤ) :
    frame i j z (frame i j z p) = p := by
  rcases p with ⟨x,y⟩; cases i <;> cases j <;> simp [frame,fl]

private theorem frame_board {n : ℕ} (i j : Bool) (p : ℤ × ℤ) :
    OnBoard n (frame i j ((n:ℤ)-1) p) ↔ OnBoard n p := by
  cases i <;> cases j <;> simp [frame,fl,OnBoard] <;> omega

private theorem frame_adj (i j : Bool) (z : ℤ) (p s : ℤ × ℤ) :
    KAdj (frame i j z p) (frame i j z s) ↔ KAdj p s := by
  cases i <;> cases j <;> simp [frame,fl,KAdj,Prod.ext_iff,abs_le] <;> omega

private theorem frame_near (i j : Bool) (z : ℤ) (p s : ℤ × ℤ) :
    DefenseNear2 (frame i j z p) (frame i j z s) ↔ DefenseNear2 p s := by
  cases i <;> cases j <;> simp [frame,fl,DefenseNear2,abs_le] <;> omega

private theorem frame_line (i j : Bool) (z : ℤ) (p s : ℤ × ℤ) :
    DefenseLine (frame i j z p) (frame i j z s) ↔ DefenseLine p s := by
  cases i <;> cases j <;> simp [frame,fl,DefenseLine] <;> omega

private theorem face_room {n : ℕ} {v : ℤ} (hn : 5 ≤ n) (hv : 0 ≤ v ∧ v < (n:ℤ)) :
    fl (face n v) ((n:ℤ)-1) v + 2 < (n:ℤ) := by
  by_cases h : (n:ℤ)-2 ≤ v <;> simp [fl,face,h] <;> omega

private theorem face_floor {n : ℕ} {v s l : ℤ} (hcap : l ≤ (n:ℤ)-3) (hl : l ≤ v)
    (h₁ : fl (face n v) ((n:ℤ)-1) v-1 ≤ s)
    (h₂ : s ≤ fl (face n v) ((n:ℤ)-1) v+2) :
    l-1 ≤ fl (face n v) ((n:ℤ)-1) s := by
  by_cases h : (n:ℤ)-2 ≤ v <;> simp [fl,face,h] at h₁ h₂ ⊢ <;> omega

def CentreAbove (l b : ℤ × ℤ) : Prop := l.1 ≤ b.1 ∧ l.2 ≤ b.2
def CentreDrop (l : ℤ × ℤ) : ℤ × ℤ := (l.1-1,l.2-1)

/-- On a queen change the two ends of an escape pair can both keep BOTH
coordinate floors, at cost one, if each floor is at most n-3. -/
theorem centre_reserve_reset {n : ℕ} {l q b : ℤ × ℤ} (hn : 5 ≤ n)
    (hb : OnBoard n b) (hq : OnBoard n q) (hne : q ≠ b) (hl : CentreAbove l b)
    (hcx : l.1 ≤ (n:ℤ)-3) (hcy : l.2 ≤ (n:ℤ)-3) :
    KAdj b q ∨ CentreStale n q b ∨
    ∃ s u, CentreLinked n q b s u ∧ CentreAbove (CentreDrop l) s ∧
      CentreAbove (CentreDrop l) u := by
  let i := face n b.1
  let j := face n b.2
  let z : ℤ := (n:ℤ)-1
  let f := frame i j z
  have ff (p : ℤ × ℤ) : f (f p) = p := frame_twice i j z p
  have ha (p s : ℤ × ℤ) : KAdj (f p) (f s) ↔ KAdj p s := frame_adj i j z p s
  have hline (p s : ℤ × ℤ) : DefenseLine (f p) (f s) ↔ DefenseLine p s := frame_line i j z p s
  have hboard (p : ℤ × ℤ) : OnBoard n (f p) ↔ OnBoard n p := frame_board i j p
  have hneq : f q ≠ f b := by
    intro h; have e := congrArg f h; rw [ff,ff] at e; exact hne e
  have h₁ : (f b).1+2 < (n:ℤ) := face_room hn ⟨hb.1,hb.2.1⟩
  have h₂ : (f b).2+2 < (n:ℤ) := face_room hn hb.2.2
  have floors (s : ℤ × ℤ) (h : CentreWindow (f b) s) : CentreAbove (CentreDrop l) (f s) :=
    ⟨face_floor hcx hl.1 h.1 h.2.1,face_floor hcy hl.2 h.2.2.1 h.2.2.2⟩
  rcases centre_local_window n (f q) (f b) ((hboard b).2 hb) ((hboard q).2 hq) hneq h₁ h₂ with h|h|h
  · exact Or.inl ((ha b q).1 h)
  · refine Or.inr (Or.inl ⟨fun h' => h.1 ((hline q b).2 h'),(frame_near i j z q b).1 h.2.1,?_⟩)
    intro s hs hbs; exact (hline q s).1 (h.2.2 (f s) ((hboard s).2 hs) ((ha b s).2 hbs))
  · obtain ⟨s,u,⟨hs,hbs,hu,hsu,hqs,hqu⟩,hw₁,hw₂⟩ := h
    refine Or.inr (Or.inr ⟨f s,f u,?_,floors s hw₁,floors u hw₂⟩)
    refine ⟨(hboard s).2 hs,?_,(hboard u).2 hu,(ha s u).2 hsu,?_,?_⟩
    · have h := (ha (f b) s).2 hbs; simpa only [ff] using h
    · intro h; apply hqs; have h' := (hline q (f s)).2 h; simpa only [ff] using h'
    · intro h; apply hqu; have h' := (hline q (f u)).2 h; simpa only [ff] using h'

def CentreReserve (n : ℕ) (q b l : ℤ × ℤ) : Prop :=
  ∃ u, OnBoard n u ∧ KAdj b u ∧ ¬ DefenseLine q b ∧ ¬ DefenseLine q u ∧
       CentreAbove l b ∧ CentreAbove l u

/-- One coordinate gap suffices; the two coordinate floors of the pair
are preserved together, so they can be used later for other predicates. -/
def CentreGap (w l : ℤ × ℤ) (r : ℕ) : Prop :=
  w.1+(r:ℤ)+2 ≤ l.1 ∨ w.2+(r:ℤ)+2 ≤ l.2

private theorem centre_separate {w s : ℤ × ℤ} (h : w.1+2 ≤ s.1 ∨ w.2+2 ≤ s.2) :
    s ≠ w ∧ ¬ KAdj s w := by
  constructor
  · intro eq; subst s; omega
  · intro a; obtain ⟨_,hx,hy⟩ := a; simp only [abs_le] at hx hy; omega

private theorem centre_respond {n : ℕ} {w q b s l : ℤ × ℤ} {r : ℕ}
    (hg : CentreGap w l r) (hs : CentreAbove l s) (hboard : OnBoard n s)
    (ha : KAdj b s) (hsafe : ¬ DefenseLine q s) : BMove n w q b s := by
  obtain ⟨h₁,h₂⟩ := centre_separate (w := w) (s := s) (by
    have ⟨hx,hy⟩ := hs; unfold CentreGap at hg; omega)
  exact ⟨hboard,ha,h₁,h₂,Or.inr (centre_not_attacked hsafe)⟩

/-- A depth-indexed invariant for arbitrary White play, not just a restricted
sequence of king moves. This theorem is independent of all tablebase values. -/
theorem centre_reserve_no_win {n r : ℕ} {w q b l : ℤ × ℤ} (hn : 5 ≤ n)
    (hb : OnBoard n b) (hcx : l.1 ≤ (n:ℤ)-3) (hcy : l.2 ≤ (n:ℤ)-3)
    (hp : CentreReserve n q b l) (hg : CentreGap w l r) : ¬ Win n r w q b := by
  induction r generalizing w q b l with
  | zero => exact fun h => h
  | succ r ih =>
    rintro ⟨w',q',move,live,all⟩
    obtain ⟨v,hv,hbv,hsB,hsV,hbL,hvL⟩ := hp
    rcases move with ⟨rfl,_,⟨_,hx,hy⟩,_⟩ | ⟨heq,hq,_,hne,_⟩
    · have gap' : CentreGap w' l r := by
        simp only [abs_le] at hx hy; unfold CentreGap at *; omega
      have bm := centre_respond gap' hvL hv hbv hsV
      exact ih hv hcx hcy ⟨b,hb,centre_king_symm hbv,hsV,hsB,hvL,hbL⟩ gap' (all v bm).2
    · subst w'
      have gap' : CentreGap w (CentreDrop l) r := by
        unfold CentreGap CentreDrop at *; dsimp at *; omega
      rcases centre_reserve_reset hn hb hq hne hbL hcx hcy with hadj|hst|hs
      · have ⟨_,hx,hy⟩ := hadj
        simp only [abs_le] at hx hy
        obtain ⟨h₁,h₂⟩ := centre_separate (s := q') (w := w) (by
          have ⟨hl₁,hl₂⟩ := hbL; unfold CentreGap at hg; omega)
        exact (all q' ⟨hq,hadj,h₁,h₂,Or.inl rfl⟩).1 rfl
      · obtain ⟨s,hm⟩ := live.resolve_left (centre_not_attacked hst.1)
        have hne' := (all s hm).1
        have hnatt := hm.2.2.2.2.resolve_left hne'
        apply hnatt
        refine centre_attack_leftBelow (hst.2.2 s hm.1 hm.2.1) hne' ?_
        have ⟨_,hx,hy⟩ := hm.2.1
        have ⟨qx,qy⟩ := hst.2.1
        have ⟨hl₁,hl₂⟩ := hbL
        simp only [abs_le] at hx hy qx qy; unfold CentreGap at hg; omega
      · obtain ⟨s,u,⟨hsB',hbs,hu,hsu,h₁,h₂⟩,hsL,huL⟩ := hs
        have bm := centre_respond gap' hsL hsB' hbs h₁
        exact ih hsB' (by dsimp [CentreDrop]; omega) (by dsimp [CentreDrop]; omega)
          ⟨u,hu,hsu,h₁,h₂,hsL,huL⟩ gap' (all s bm).2


private theorem centre_diag_reserve {n : ℕ} {t e : ℤ} (ht : 3 ≤ t)
    (he : e = 0 ∨ e = 1) (hroom : t+e+1 < (n:ℤ)) :
    CentreReserve n (1,0) (t,t+e) (t,t+e) := by
  refine ⟨(t+1,t+e+1),?_,?_,?_,?_,?_,?_⟩
  · simp [OnBoard]; omega
  · simp [KAdj,Prod.ext_iff,abs_le] <;> omega
  · simp [DefenseLine] <;> omega
  · simp [DefenseLine] <;> omega
  · simp [CentreAbove]
  · simp [CentreAbove]

/-- Unconditional lower bound on the specified two candidate starts,
not a lower bound inferred from their finite tablebase distances. -/
theorem centre_opening_no_win {n : ℕ} (hn : 9 ≤ n) (e : ℤ) (he : e = 0 ∨ e = 1) :
    let c := (n+1)/2
    ¬ Win n (c-2) (0,0) (1,0) ((c:ℤ),(c:ℤ)+e) := by
  dsimp
  let t : ℤ := (((n+1)/2 : ℕ):ℤ)
  have h₁ : 3 ≤ t := by dsimp [t]; omega
  have h₂ : t+e ≤ (n:ℤ)-3 := by dsimp [t]; omega
  apply centre_reserve_no_win (l := (t,t+e)) (by omega)
  · simp [OnBoard,t]; omega
  · dsimp; omega
  · dsimp; omega
  · exact centre_diag_reserve h₁ he (by omega)
  · left; dsimp [t]; omega

/-- Against any adjacent opening White king square from a1 the NE answer
remains legal and White cannot mate in the next c-2 White moves. -/
theorem centre_king_opening_NE {n : ℕ} (hn : 9 ≤ n) {w : ℤ × ℤ} (hw : KAdj (0,0) w) :
    let c := (n+1)/2
    let t : ℤ := (c:ℤ)+1
    BMove n w (1,0) ((c:ℤ),(c:ℤ)) (t,t) ∧ ¬ Win n (c-2) w (1,0) (t,t) := by
  dsimp
  let c : ℤ := (((n+1)/2 : ℕ):ℤ)
  have hc : 4 ≤ c := by dsimp [c]; omega
  have head : c+1 ≤ (n:ℤ)-3 := by dsimp [c]; omega
  have ⟨_,hx,hy⟩ := hw
  simp only [abs_le] at hx hy; try dsimp at hx hy
  change BMove n w (1,0) (c,c) (c+1,c+1) ∧ _
  have bo : OnBoard n (c+1,c+1) := by simp [OnBoard]; omega
  have hq : ¬ DefenseLine (1,0) (c+1,c+1) := by simp [DefenseLine]; omega
  have a : KAdj (c,c) (c+1,c+1) := by simp [KAdj,Prod.ext_iff,abs_le] <;> omega
  obtain ⟨hne,hnadj⟩ := centre_separate (s := (c+1,c+1)) (w := w) (Or.inl (by dsimp; omega))
  refine ⟨⟨bo,a,hne,hnadj,Or.inr (centre_not_attacked hq)⟩,?_⟩
  apply centre_reserve_no_win (l := (c+1,c+1)) (by omega) bo head head
  · simpa only [add_zero] using (centre_diag_reserve (n := n) (t := c+1) (e := 0)
        (by omega) (Or.inl rfl) (by omega))
  · left; dsimp [c]; omega

/-- An actual legal queen reply, not a hypothetical placement. -/
theorem centre_knight_cut_legal {n : ℕ} {t : ℤ} (ht : 4 ≤ t) (hn : t+2 < (n:ℤ)) :
    WMove n (1,1) (1,0) (t,t) (1,1) (t+2,t+1) := by
  apply Or.inr; refine ⟨rfl,?_,?_,?_,?_⟩
  · simp [OnBoard]; omega
  · simp [Prod.ext_iff]; omega
  · simp [Prod.ext_iff] <;> omega
  · refine ⟨(1,1),by decide,(t+1).toNat,by omega,?_,?_⟩
    · apply Prod.ext <;> dsimp <;> omega
    · intro j hj _ hh; rcases hh with h | h <;>
        simp [Prod.ext_iff] at h <;> omega

/-- After the knight-offset queen cut there are EXACTLY three replies. It is
impossible to preserve both original floors, already at the first queen move. -/
theorem centre_knight_cut_replies {n : ℕ} {t : ℤ} (ht : 4 ≤ t) (hn : t+2 < (n:ℤ))
    (s : ℤ × ℤ) : BMove n (1,1) (t+2,t+1) (t,t) s ↔
      s=(t-1,t-1) ∨ s=(t-1,t) ∨ s=(t+1,t-1) := by
  rcases s with ⟨x,y⟩
  constructor
  · rintro ⟨_,⟨hne,hx,hy⟩,_,_,hblack⟩
    simp only [abs_le] at hx hy; try dsimp at hx hy
    have hne' : (x,y) ≠ (t+2,t+1) := by simp [Prod.ext_iff]; omega
    have no := hblack.resolve_left hne'
    have hline : ¬ DefenseLine (t+2,t+1) (x,y) := fun h =>
      no (centre_attack_leftBelow h hne' (Or.inl (by dsimp; omega)))
    have xs : x=t-1 ∨ x=t ∨ x=t+1 := by omega
    have ys : y=t-1 ∨ y=t ∨ y=t+1 := by omega
    rcases xs with h|h|h <;> rcases ys with h'|h'|h' <;> subst x <;> subst y <;>
      simp_all [DefenseLine,Prod.ext_iff] <;> omega
  · rintro (h|h|h) <;> simp only [Prod.ext_iff] at h <;>
      obtain ⟨rfl,rfl⟩ := h <;>
      refine ⟨?_,?_,?_,?_,Or.inr (centre_not_attacked ?_)⟩ <;>
      simp [OnBoard,KAdj,Prod.ext_iff,abs_le,DefenseLine] <;> omega

end OMA.S_oeis_a225551.RefugeBridge


-- Source: centre-budget/.build/CentreDiagonal.lean
namespace OMA.S_oeis_a225551.RefugeBridge

private theorem diagonal_cases (x y : ℤ) (hfar : x ≤ -2 ∨ 2 ≤ x ∨ y ≤ -2 ∨ 2 ≤ y) :
  (¬ DefenseLine (x,y) ((-1), 1) ∧ ¬ DefenseLine (x,y) (0, 0)) ∨
  (¬ DefenseLine (x,y) (1, (-1)) ∧ ¬ DefenseLine (x,y) (1, 0)) ∨
  (¬ DefenseLine (x,y) (0, 1) ∧ ¬ DefenseLine (x,y) (1, 1)) ∨
  (¬ DefenseLine (x,y) (1, (-1)) ∧ ¬ DefenseLine (x,y) (0, 0)) ∨
  (¬ DefenseLine (x,y) ((-1), 1) ∧ ¬ DefenseLine (x,y) (0, 1)) ∨
  (¬ DefenseLine (x,y) (0, 1) ∧ ¬ DefenseLine (x,y) (0, 0)) ∨
  (¬ DefenseLine (x,y) (1, 0) ∧ ¬ DefenseLine (x,y) (0, 0)) ∨
  (¬ DefenseLine (x,y) (1, 0) ∧ ¬ DefenseLine (x,y) (1, 1)) := by
  by_cases h0 : x-y = -1
  · exact (Or.inl (by simp only [DefenseLine]; omega))
  · by_cases h1 : x-y = 0
    · exact (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))
    · by_cases h2 : x-y = 1
      · exact (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))))
      · by_cases h3 : x+y = 0
        · exact (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega))))
        · by_cases h4 : x = 1
          · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))))))
          · by_cases h5 : y = 1
            · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega))))))))
            · by_cases h6 : x = 0
              · by_cases h7 : x-y = -2
                · exact (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))
                · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp only [DefenseLine]; omega))))))))
              · by_cases h7 : x-y = -2
                · exact (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega))))
                · by_cases h8 : y = 0
                  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega))))))
                  · by_cases h9 : x+y = 1
                    · by_cases h10 : x = -1
                      · exact (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))))
                      · exact (Or.inl (by simp only [DefenseLine]; omega))
                    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [DefenseLine]; omega)))))))

private theorem diagonal_translate {x y qx qy a b : ℤ} (h : ¬ DefenseLine (qx-x,qy-y) (a,b)) :
    ¬ DefenseLine (qx,qy) (x+a,y+b) := by simp only [DefenseLine] at *; omega

private theorem diagonal_pair {n : ℕ} {b q s u : ℤ × ℤ} (hs : ¬ DefenseLine q s) (hu : ¬ DefenseLine q u)
    (bs : OnBoard n s) (bu : OnBoard n u) (ha : KAdj b s) (ha' : KAdj s u)
    (h₁ : b.1+b.2 ≤ s.1+s.2) (h₂ : b.1+b.2 ≤ u.1+u.2) :
    ∃ v t, CentreLinked n q b v t ∧ b.1+b.2 ≤ v.1+v.2 ∧ b.1+b.2 ≤ t.1+t.2 :=
  ⟨s,u,⟨bs,ha,bu,ha',hs,hu⟩,h₁,h₂⟩

/-- Zero loss in the DIAGONAL score on any queen relocation at a physical interior
point. A pair is needed because the following white move may keep the queen fixed. -/
theorem centre_interior_diagonal {n : ℕ} {b q : ℤ × ℤ} (hne : q ≠ b)
    (hx₁ : 1 ≤ b.1) (hy₁ : 1 ≤ b.2) (hx₂ : b.1+1 < (n:ℤ)) (hy₂ : b.2+1 < (n:ℤ)) :
    KAdj b q ∨ ∃ s u, CentreLinked n q b s u ∧ b.1+b.2 ≤ s.1+s.2 ∧ b.1+b.2 ≤ u.1+u.2 := by
  rcases b with ⟨x,y⟩; rcases q with ⟨qx,qy⟩
  by_cases ha : KAdj (x,y) (qx,qy)
  · exact Or.inl ha
  right
  dsimp at hx₁ hy₁ hx₂ hy₂
  have hfar : qx-x ≤ -2 ∨ 2 ≤ qx-x ∨ qy-y ≤ -2 ∨ 2 ≤ qy-y := by
    simp [KAdj,Prod.ext_iff,abs_le] at ha hne
    omega
  rcases diagonal_cases (qx-x) (qy-y) hfar with h | h | h | h | h | h | h | h
  · apply diagonal_pair (s := (x+(-1),y+(1))) (u := (x+(0),y+(0)))
    · exact diagonal_translate h.1
    · exact diagonal_translate h.2
    all_goals first | (unfold OnBoard; dsimp; omega) | (simp [KAdj,Prod.ext_iff,abs_le] <;> omega) | (dsimp; omega)
  · apply diagonal_pair (s := (x+(1),y+(-1))) (u := (x+(1),y+(0)))
    · exact diagonal_translate h.1
    · exact diagonal_translate h.2
    all_goals first | (unfold OnBoard; dsimp; omega) | (simp [KAdj,Prod.ext_iff,abs_le] <;> omega) | (dsimp; omega)
  · apply diagonal_pair (s := (x+(0),y+(1))) (u := (x+(1),y+(1)))
    · exact diagonal_translate h.1
    · exact diagonal_translate h.2
    all_goals first | (unfold OnBoard; dsimp; omega) | (simp [KAdj,Prod.ext_iff,abs_le] <;> omega) | (dsimp; omega)
  · apply diagonal_pair (s := (x+(1),y+(-1))) (u := (x+(0),y+(0)))
    · exact diagonal_translate h.1
    · exact diagonal_translate h.2
    all_goals first | (unfold OnBoard; dsimp; omega) | (simp [KAdj,Prod.ext_iff,abs_le] <;> omega) | (dsimp; omega)
  · apply diagonal_pair (s := (x+(-1),y+(1))) (u := (x+(0),y+(1)))
    · exact diagonal_translate h.1
    · exact diagonal_translate h.2
    all_goals first | (unfold OnBoard; dsimp; omega) | (simp [KAdj,Prod.ext_iff,abs_le] <;> omega) | (dsimp; omega)
  · apply diagonal_pair (s := (x+(0),y+(1))) (u := (x+(0),y+(0)))
    · exact diagonal_translate h.1
    · exact diagonal_translate h.2
    all_goals first | (unfold OnBoard; dsimp; omega) | (simp [KAdj,Prod.ext_iff,abs_le] <;> omega) | (dsimp; omega)
  · apply diagonal_pair (s := (x+(1),y+(0))) (u := (x+(0),y+(0)))
    · exact diagonal_translate h.1
    · exact diagonal_translate h.2
    all_goals first | (unfold OnBoard; dsimp; omega) | (simp [KAdj,Prod.ext_iff,abs_le] <;> omega) | (dsimp; omega)
  · apply diagonal_pair (s := (x+(1),y+(0))) (u := (x+(1),y+(1)))
    · exact diagonal_translate h.1
    · exact diagonal_translate h.2
    all_goals first | (unfold OnBoard; dsimp; omega) | (simp [KAdj,Prod.ext_iff,abs_le] <;> omega) | (dsimp; omega)


/-- In the post-White-move position Black can reset an interior refuge
without loss of x+y: conservative gap 5 covers either capture or a safe pair. -/
theorem centre_interior_response {n : ℕ} {b q w : ℤ × ℤ} (hq : OnBoard n q) (hne : q ≠ b)
    (hx₁ : 1 ≤ b.1) (hy₁ : 1 ≤ b.2) (hx₂ : b.1+1 < (n:ℤ)) (hy₂ : b.2+1 < (n:ℤ))
    (gap : w.1+w.2+5 ≤ b.1+b.2) :
    BMove n w q b q ∨ ∃ s u, BMove n w q b s ∧ CentreLinked n q b s u ∧
      b.1+b.2 ≤ s.1+s.2 ∧ b.1+b.2 ≤ u.1+u.2 := by
  have apart (v : ℤ × ℤ) (h : w.1+w.2+3 ≤ v.1+v.2) : v ≠ w ∧ ¬ KAdj v w := by
    constructor
    · intro e; subst v; omega
    · rintro ⟨_,hx,hy⟩; simp only [abs_le] at hx hy; omega
  rcases centre_interior_diagonal hne hx₁ hy₁ hx₂ hy₂ with ha | ⟨s,u,hp,hs,hu⟩
  · have ⟨_,hx,hy⟩ := ha; simp only [abs_le] at hx hy
    obtain ⟨h₁,h₂⟩ := apart q (by omega)
    exact Or.inl ⟨hq,ha,h₁,h₂,Or.inl rfl⟩
  · have ⟨h₁,h₂⟩ := apart s (by omega)
    exact Or.inr ⟨s,u,⟨hp.1,hp.2.1,h₁,h₂,Or.inr (centre_not_attacked hp.2.2.2.2.1)⟩,hp,hs,hu⟩

end OMA.S_oeis_a225551.RefugeBridge


-- Source: centre-budget/CentreFlowCore.lean


namespace OMA.S_oeis_a225551.RefugeBridge

/-- Interface to the independently proved near-edge constraint on a White win. -/
def CentreFaceStatement : Prop := ∀ {n r : ℕ} {w q b : ℤ × ℤ}, 5 ≤ n → OnBoard n b → w ≠ b → ¬ KAdj w b → Win n r w q b → w.1 ≤ (r:ℤ)+2 ∨ w.2 ≤ (r:ℤ)+2 ∨ (n:ℤ)-3 ≤ w.1+(r:ℤ) ∨ (n:ℤ)-3 ≤ w.2+(r:ℤ)

/-- Interior phase: both ends of the refuge retain the same diagonal threshold. -/
def CentreFlow (n : ℕ) (q b : ℤ × ℤ) (D : ℤ) : Prop :=
  ∃ v, OnBoard n v ∧ KAdj b v ∧ ¬ DefenseLine q b ∧ ¬ DefenseLine q v ∧
    D ≤ b.1+b.2 ∧ D ≤ v.1+v.2

private theorem flow_apart {w v : ℤ × ℤ} (h : w.1+w.2+3 ≤ v.1+v.2) :
    v ≠ w ∧ ¬ KAdj v w := by
  constructor
  · intro eq; subst v; omega
  · rintro ⟨_,hx,hy⟩; simp only [abs_le] at hx hy; omega

/-- Two phases, counted in White moves. An interior Black reply preserves
diagonal score. Reaching a high edge switches to the clipped coordinate
reserve. A short winning prefix cannot bring the White king far enough into
the centre *and* subsequently back within mating range of an edge. -/
theorem centre_flow_no_win_of_face (faceRule : CentreFaceStatement) {n j r : ℕ} {w q b : ℤ × ℤ} {D : ℤ} (hn : 5 ≤ n)
    (hD : (n:ℤ) ≤ D) (hTop : (j:ℤ)+r+5 ≤ n) (hLow : (j:ℤ)+r+7 ≤ D)
    (hwx : w.1 ≤ j) (hwy : w.2 ≤ j) (hb : OnBoard n b)
    (hwb : w ≠ b) (hKa : ¬ KAdj w b) (hp : CentreFlow n q b D) : ¬ Win n r w q b := by
  induction r generalizing w q b j with
  | zero => exact fun h => h
  | succ r ih =>
    intro win
    obtain ⟨v,hv,hab,hbs,hvs,hsb,hsv⟩ := hp
    obtain ⟨hbx₀,hbx₁,hby₀,hby₁⟩ := hb
    have hbBoard : OnBoard n b := ⟨hbx₀,hbx₁,hby₀,hby₁⟩
    have ⟨_,hdx,hdy⟩ := hab
    simp only [abs_le] at hdx hdy
    by_cases hiX : b.1+1 < (n:ℤ)
    · by_cases hiY : b.2+1 < (n:ℤ)
      · have loX : 1 ≤ b.1 := by omega
        have loY : 1 ≤ b.2 := by omega
        have face := faceRule hn hbBoard hwb hKa win
        have wsum : w.1+w.2+5 ≤ D := by omega
        rcases win with ⟨w',q',white,_,all⟩
        have next {s q₁ w₁ : ℤ × ℤ} (bm : BMove n w₁ q₁ b s)
            (wx : w₁.1 ≤ (j:ℤ)+1) (wy : w₁.2 ≤ (j:ℤ)+1)
            (flow : CentreFlow n q₁ s D) : ¬ Win n r w₁ q₁ s := by
          apply ih (j := j+1) (by omega) (by omega) (by omega) (by omega) bm.1
            (Ne.symm bm.2.2.1) (fun h => bm.2.2.2.1 (centre_king_symm h)) flow
        rcases white with ⟨eq,_,⟨_,wx,wy⟩,_⟩ | ⟨eq,hq,_,hne,_⟩
        · subst q'
          simp only [abs_le] at wx wy
          obtain ⟨h₁,h₂⟩ := flow_apart (w := w') (v := v) (by omega)
          have bm : BMove n w' q b v := ⟨hv,hab,h₁,h₂,Or.inr (centre_not_attacked hvs)⟩
          exact next bm (by omega) (by omega) ⟨b,hbBoard,centre_king_symm hab,hvs,hbs,hsv,hsb⟩ (all v bm).2
        · subst w'
          rcases centre_interior_response hq hne loX loY hiX hiY (by omega : w.1+w.2+5 ≤ b.1+b.2)
            with cap | ⟨s,u,bm,link,hs,hu⟩
          · exact (all q' cap).1 rfl
          · rcases link with ⟨_,_,hub,hsu,hqs,hqu⟩
            exact next bm (by omega) (by omega)
              ⟨u,hub,hsu,hqs,hqu,by omega,by omega⟩ (all s bm).2
      · have hy := hv.1
        apply centre_reserve_no_win (l := (0,(n:ℤ)-3)) hn hbBoard (by dsimp; omega) (by dsimp; omega) ?_ ?_ win
        · exact ⟨v,hv,hab,hbs,hvs,⟨hbx₀,by dsimp; omega⟩,⟨hy,by dsimp; omega⟩⟩
        · right; dsimp; omega
    · have hy := hv.2.2.1
      apply centre_reserve_no_win (l := ((n:ℤ)-3,0)) hn hbBoard (by dsimp; omega) (by dsimp; omega) ?_ ?_ win
      · exact ⟨v,hv,hab,hbs,hvs,⟨by dsimp; omega,hby₀⟩,⟨by dsimp; omega,hy⟩⟩
      · left; dsimp; omega

theorem centre_opening_two_phase_of_face (faceRule : CentreFaceStatement) {n k : ℕ} (hn : 9 ≤ n) (e : ℤ) (he : e=0 ∨ e=1)
    (hTop : (k:ℤ)+5 ≤ n) (hLow : (k:ℤ)+7 ≤ 2*(((n+1)/2:ℕ):ℤ)+e) :
    let c := (((n+1)/2:ℕ):ℤ)
    ¬ Win n k (0,0) (1,0) (c,c+e) := by
  let c := (((n+1)/2:ℕ):ℤ)
  change ¬ Win n k (0,0) (1,0) (c,c+e)
  have hc : 4 ≤ c := by dsimp [c]; omega
  have room : c+e+1 < (n:ℤ) := by dsimp [c]; omega
  apply centre_flow_no_win_of_face faceRule (D := 2*c+e) (j := 0) (by omega) (by dsimp [c]; omega)
    (by simpa using hTop) (by simpa [c] using hLow) (by decide) (by decide)
  · simp [OnBoard]; omega
  · simp [Prod.ext_iff]; omega
  · simp [KAdj,Prod.ext_iff,abs_le]; omega
  · refine ⟨(c+1,c+e+1),?_,?_,?_,?_,?_,?_⟩
    · simp [OnBoard]; omega
    · simp [KAdj,Prod.ext_iff,abs_le] <;> omega
    · simp [DefenseLine]; omega
    · simp [DefenseLine]; omega
    · dsimp; omega
    · dsimp; omega

end OMA.S_oeis_a225551.RefugeBridge


-- Source: centre-budget/EdgeTime.lean

namespace OMA.S_oeis_a225551.RefugeBridge

private theorem edgeTime_blocked {n : ℕ} {w q b s : ℤ × ℤ}
    (hno : ∀ s, ¬ BMove n w q b s) (hb : OnBoard n s) (ha : KAdj b s)
    (hs : s = q ∨ ¬ DefenseLine q s) :
    |s.1 - w.1| ≤ 1 ∧ |s.2 - w.2| ≤ 1 := by
  by_cases hEq : s = w
  · subst s
    simp
  · by_cases hka : KAdj s w
    · exact hka.2
    · rcases hs with hq | hsafe
      · exact (hno s ⟨hb, ha, hEq, hka, Or.inl hq⟩).elim
      · exact (hno s ⟨hb, ha, hEq, hka, Or.inr (centre_not_attacked hsafe)⟩).elim

private theorem edgeTime_not_mate_inside {n : ℕ} {w q b : ℤ × ℤ}
    (hx0 : 1 ≤ b.1) (hx1 : b.1 + 1 < (n : ℤ))
    (hy0 : 1 ≤ b.2) (hy1 : b.2 + 1 < (n : ℤ))
    (hwb : w ≠ b) (hka : ¬ KAdj w b) (hc : Attacked w q b)
    (hno : ∀ s, ¬ BMove n w q b s) : False := by
  have hwFar :
      ¬ ((-1 ≤ w.1 - b.1 ∧ w.1 - b.1 ≤ 1) ∧ (-1 ≤ w.2 - b.2 ∧ w.2 - b.2 ≤ 1)) :=
    fun h => hka ⟨hwb, abs_le.mpr h.1, abs_le.mpr h.2⟩
  have covered (u v : ℤ) (hu : -1 ≤ u ∧ u ≤ 1) (hv : -1 ≤ v ∧ v ≤ 1)
      (hnz : u ≠ 0 ∨ v ≠ 0)
      (hs : (b.1 + u, b.2 + v) = q ∨ ¬ DefenseLine q (b.1 + u, b.2 + v)) :
      (-1 ≤ b.1 + u - w.1 ∧ b.1 + u - w.1 ≤ 1) ∧
      (-1 ≤ b.2 + v - w.2 ∧ b.2 + v - w.2 ≤ 1) := by
    have hb : OnBoard n (b.1 + u, b.2 + v) := by
      unfold OnBoard
      dsimp
      omega
    have ha : KAdj b (b.1 + u, b.2 + v) := by
      refine ⟨?_, ?_, ?_⟩
      · intro h
        have hx : b.1 = b.1 + u := congrArg Prod.fst h
        have hy : b.2 = b.2 + v := congrArg Prod.snd h
        omega
      · apply abs_le.mpr
        dsimp
        omega
      · apply abs_le.mpr
        dsimp
        omega
    obtain ⟨hx, hy⟩ := edgeTime_blocked hno hb ha hs
    exact ⟨abs_le.mp hx, abs_le.mp hy⟩
  obtain ⟨d, hd, k, hk, he, _⟩ := hc
  have hX := congrArg Prod.fst he
  have hY := congrArg Prod.snd he
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with hd | hd | hd | hd | hd | hd | hd | hd <;> subst d <;>
    dsimp at hX hY
  · have hA := covered 1 (-1) (by decide) (by decide) (by decide)
      (Or.inr (by unfold DefenseLine; dsimp; omega))
    have hB := covered 1 1 (by decide) (by decide) (by decide)
      (Or.inr (by unfold DefenseLine; dsimp; omega))
    by_cases hk' : k = 1
    · have hC := covered (-1) 0 (by decide) (by decide) (by decide)
        (Or.inl (by apply Prod.ext <;> dsimp <;> omega))
      omega
    · have hC := covered 0 1 (by decide) (by decide) (by decide)
        (Or.inr (by unfold DefenseLine; dsimp; omega))
      omega
  · have hA := covered (-1) (-1) (by decide) (by decide) (by decide)
      (Or.inr (by unfold DefenseLine; dsimp; omega))
    have hB := covered (-1) 1 (by decide) (by decide) (by decide)
      (Or.inr (by unfold DefenseLine; dsimp; omega))
    by_cases hk' : k = 1
    · have hC := covered 1 0 (by decide) (by decide) (by decide)
        (Or.inl (by apply Prod.ext <;> dsimp <;> omega))
      omega
    · have hC := covered 0 1 (by decide) (by decide) (by decide)
        (Or.inr (by unfold DefenseLine; dsimp; omega))
      omega
  · have hA := covered (-1) 1 (by decide) (by decide) (by decide)
      (Or.inr (by unfold DefenseLine; dsimp; omega))
    have hB := covered 1 1 (by decide) (by decide) (by decide)
      (Or.inr (by unfold DefenseLine; dsimp; omega))
    by_cases hk' : k = 1
    · have hC := covered 0 (-1) (by decide) (by decide) (by decide)
        (Or.inl (by apply Prod.ext <;> dsimp <;> omega))
      omega
    · have hC := covered 1 0 (by decide) (by decide) (by decide)
        (Or.inr (by unfold DefenseLine; dsimp; omega))
      omega
  · have hA := covered (-1) (-1) (by decide) (by decide) (by decide)
      (Or.inr (by unfold DefenseLine; dsimp; omega))
    have hB := covered 1 (-1) (by decide) (by decide) (by decide)
      (Or.inr (by unfold DefenseLine; dsimp; omega))
    by_cases hk' : k = 1
    · have hC := covered 0 1 (by decide) (by decide) (by decide)
        (Or.inl (by apply Prod.ext <;> dsimp <;> omega))
      omega
    · have hC := covered 1 0 (by decide) (by decide) (by decide)
        (Or.inr (by unfold DefenseLine; dsimp; omega))
      omega
  · have hA := covered 1 0 (by decide) (by decide) (by decide)
      (Or.inr (by unfold DefenseLine; dsimp; omega))
    have hB := covered 0 1 (by decide) (by decide) (by decide)
      (Or.inr (by unfold DefenseLine; dsimp; omega))
    omega
  · have hA := covered 1 0 (by decide) (by decide) (by decide)
      (Or.inr (by unfold DefenseLine; dsimp; omega))
    have hB := covered 0 (-1) (by decide) (by decide) (by decide)
      (Or.inr (by unfold DefenseLine; dsimp; omega))
    omega
  · have hA := covered (-1) 0 (by decide) (by decide) (by decide)
      (Or.inr (by unfold DefenseLine; dsimp; omega))
    have hB := covered 0 1 (by decide) (by decide) (by decide)
      (Or.inr (by unfold DefenseLine; dsimp; omega))
    omega
  · have hA := covered (-1) 0 (by decide) (by decide) (by decide)
      (Or.inr (by unfold DefenseLine; dsimp; omega))
    have hB := covered 0 (-1) (by decide) (by decide) (by decide)
      (Or.inr (by unfold DefenseLine; dsimp; omega))
    omega

private theorem edgeTime_attack_claim {w q s : ℤ × ℤ} (h : Attacked w q s) :
    s ≠ q ∧ DefenseLine q s := by
  rcases h with ⟨d, hd, k, hk, rfl, _⟩
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  have hp : (1 : ℤ) ≤ (k : ℤ) := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [DefenseLine, Prod.ext_iff] <;> omega

set_option maxHeartbeats 2000000 in
private theorem edgeTime_queen_unit_box {qx qy x y : ℤ}
    (h00 : DefenseLine (qx, qy) (x, y))
    (h01 : DefenseLine (qx, qy) (x, y + 1))
    (h10 : DefenseLine (qx, qy) (x + 1, y))
    (h11 : DefenseLine (qx, qy) (x + 1, y + 1)) :
    (qx = x ∨ qx = x + 1) ∧ (qy = y ∨ qy = y + 1) := by
  simp only [DefenseLine] at h00 h01 h10 h11
  rcases h00 with h00 | h00 | h00 | h00 <;>
    rcases h01 with h01 | h01 | h01 | h01 <;>
    rcases h10 with h10 | h10 | h10 | h10 <;>
    rcases h11 with h11 | h11 | h11 | h11 <;> omega

-- Reuse the unit-box argument for mate_king_coord_bounds without importing the
-- whole KQKResearch module (it shares names with CentreGeometry).
private theorem edgeTime_mate_gap {n : ℕ} {w q b : ℤ × ℤ}
    (hn : 2 ≤ n) (hb : OnBoard n b) (hc : Attacked w q b)
    (hno : ∀ s, ¬ BMove n w q b s) :
    (-2 ≤ w.1 - b.1 ∧ w.1 - b.1 ≤ 2) ∧
    (-2 ≤ w.2 - b.2 ∧ w.2 - b.2 ≤ 2) := by
  apply Classical.byContradiction
  intro hfar
  let x := if b.1 + 1 < (n : ℤ) then b.1 else b.1 - 1
  let y := if b.2 + 1 < (n : ℤ) then b.2 else b.2 - 1
  obtain ⟨hx0, hx1, hy0, hy1⟩ := hb
  have hx : 0 ≤ x ∧ x + 1 < (n : ℤ) ∧ (b.1 = x ∨ b.1 = x + 1) := by
    dsimp [x]
    split <;> omega
  have hy : 0 ≤ y ∧ y + 1 < (n : ℤ) ∧ (b.2 = y ∨ b.2 = y + 1) := by
    dsimp [y]
    split <;> omega
  have corner (s : ℤ × ℤ) (hxs : s.1 = x ∨ s.1 = x + 1)
      (hys : s.2 = y ∨ s.2 = y + 1) : s ≠ q ∧ DefenseLine q s := by
    by_cases hs : s = b
    · subst s
      exact edgeTime_attack_claim hc
    have hBoard : OnBoard n s := by unfold OnBoard; omega
    have hAdj : KAdj b s := ⟨Ne.symm hs, abs_le.mpr (by omega), abs_le.mpr (by omega)⟩
    constructor
    · intro hEq
      obtain ⟨hdx, hdy⟩ := edgeTime_blocked hno hBoard hAdj (Or.inl hEq)
      simp only [abs_le] at hdx hdy
      omega
    · apply Classical.byContradiction
      intro hSafe
      obtain ⟨hdx, hdy⟩ := edgeTime_blocked hno hBoard hAdj (Or.inr hSafe)
      simp only [abs_le] at hdx hdy
      omega
  have h00 := corner (x, y) (Or.inl rfl) (Or.inl rfl)
  have h01 := corner (x, y + 1) (Or.inl rfl) (Or.inr rfl)
  have h10 := corner (x + 1, y) (Or.inr rfl) (Or.inl rfl)
  have h11 := corner (x + 1, y + 1) (Or.inr rfl) (Or.inr rfl)
  obtain ⟨hqx, hqy⟩ := edgeTime_queen_unit_box h00.2 h01.2 h10.2 h11.2
  rcases hqx with hqx | hqx <;> rcases hqy with hqy | hqy
  · exact h00.1 (Prod.ext hqx.symm hqy.symm)
  · exact h01.1 (Prod.ext hqx.symm hqy.symm)
  · exact h10.1 (Prod.ext hqx.symm hqy.symm)
  · exact h11.1 (Prod.ext hqx.symm hqy.symm)

private theorem edgeTime_mate_face {n : ℕ} {w q b : ℤ × ℤ}
    (hn : 5 ≤ n) (hb : OnBoard n b) (hwb : w ≠ b) (hka : ¬ KAdj w b)
    (hc : Attacked w q b) (hno : ∀ s, ¬ BMove n w q b s) :
    w.1 ≤ 2 ∨ w.2 ≤ 2 ∨ (n : ℤ) - 3 ≤ w.1 ∨ (n : ℤ) - 3 ≤ w.2 := by
  have hEdge : b.1 = 0 ∨ b.2 = 0 ∨ b.1 = (n : ℤ) - 1 ∨ b.2 = (n : ℤ) - 1 := by
    by_contra h
    obtain ⟨hx0, hx1, hy0, hy1⟩ := hb
    exact edgeTime_not_mate_inside (by omega) (by omega) (by omega) (by omega) hwb hka hc hno
  have ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ := edgeTime_mate_gap (by omega) hb hc hno
  omega

/-- A forced win requires that White's king can get within two squares
of at least one edge in its move budget, independently of the queen. -/
theorem centre_win_face {n r : ℕ} {w q b : ℤ × ℤ}
    (hn : 5 ≤ n) (hb : OnBoard n b) (hwb : w ≠ b) (hka : ¬ KAdj w b)
    (hwin : Win n r w q b) :
    w.1 ≤ (r : ℤ) + 2 ∨ w.2 ≤ (r : ℤ) + 2 ∨
      (n : ℤ) - 3 ≤ w.1 + (r : ℤ) ∨ (n : ℤ) - 3 ≤ w.2 + (r : ℤ) := by
  induction r generalizing w q b with
  | zero => exact False.elim hwin
  | succ r ih =>
    obtain ⟨w', q', hMove, hLive, hReply⟩ := hwin
    have hStep :
        (w' ≠ b ∧ ¬ KAdj w' b) ∧
        (-1 ≤ w.1 - w'.1 ∧ w.1 - w'.1 ≤ 1) ∧
        (-1 ≤ w.2 - w'.2 ∧ w.2 - w'.2 ≤ 1) := by
      rcases hMove with ⟨_, _, ⟨_, hx, hy⟩, _, hneq, hNot⟩ |
          ⟨he, _⟩
      · exact ⟨⟨hneq, hNot⟩, abs_le.mp hx, abs_le.mp hy⟩
      · subst w'
        exact ⟨⟨hwb, hka⟩, by omega⟩
    by_cases hSome : ∃ s, BMove n w' q' b s
    · obtain ⟨s, hs⟩ := hSome
      have hWS : ¬ KAdj w' s := fun ha => hs.2.2.2.1 (centre_king_symm ha)
      have hFace := ih hs.1 (Ne.symm hs.2.2.1) hWS (hReply s hs).2
      omega
    · have hNo : ∀ s, ¬ BMove n w' q' b s := fun s h => hSome ⟨s, h⟩
      have hFace := edgeTime_mate_face hn hb hStep.1.1 hStep.1.2 (hLive.resolve_right hSome) hNo
      omega


end OMA.S_oeis_a225551.RefugeBridge

-- Source: centre-budget/CentreFlow.lean
namespace OMA.S_oeis_a225551.RefugeBridge

theorem centre_root_start {n : ℕ} (hn : 9 ≤ n) (e : ℤ) (he : e=0 ∨ e=1) :
    let c := (((n+1)/2:ℕ):ℤ)
    Start n (0,0) (1,0) (c,c+e) := by
  let c := (((n+1)/2:ℕ):ℤ)
  change Start n (0,0) (1,0) (c,c+e)
  have h : 4 ≤ c := by dsimp [c]; omega
  have h' : c+e < (n:ℤ) := by dsimp [c]; omega
  refine ⟨?_,?_,?_,by decide,?_,?_,?_,centre_not_attacked ?_⟩ <;>
    simp [OnBoard,KAdj,Prod.ext_iff,abs_le,DefenseLine] <;> omega

/-- Two-phase centre-family lower bound; no conditional face rule remains. -/
theorem centre_opening_two_phase {n k : ℕ} (hn : 9 ≤ n) (e : ℤ) (he : e=0 ∨ e=1)
    (hTop : (k:ℤ)+5 ≤ n) (hLow : (k:ℤ)+7 ≤ 2*(((n+1)/2:ℕ):ℤ)+e) :
    let c := (((n+1)/2:ℕ):ℤ)
    ¬ Win n k (0,0) (1,0) (c,c+e) :=
  centre_opening_two_phase_of_face (fun h₁ h₂ h₃ h₄ h₅ => centre_win_face h₁ h₂ h₃ h₄ h₅) hn e he hTop hLow

/-- Direct inequality on the actual White win budget, not an assertion that
the positions achieve the diameter or an assumption that every start wins. -/
theorem centre_winning_budget_lower {n k : ℕ} (hn : 9 ≤ n) (e : ℤ) (he : e=0 ∨ e=1)
    (win : Win n k (0,0) (1,0) ((((n+1)/2:ℕ):ℤ),(((n+1)/2:ℕ):ℤ)+e)) :
    min ((n:ℤ)-4) (2*(((n+1)/2:ℕ):ℤ)+e-6) ≤ (k:ℤ) := by
  by_contra h; exact centre_opening_two_phase hn e he (by omega) (by omega) win

/-- Budgets including the opening Kb2. a=0 denotes the straight-up answer,
a=1 the NE answer. This does not assert NE is the sharp reply for every n. -/
theorem centre_after_Kb2_lower {n k : ℕ} (hn : 9 ≤ n) (a : ℤ) (ha : a=0 ∨ a=1)
    (win : Win n k (1,1) (1,0) ((((n+1)/2:ℕ):ℤ)+a,(((n+1)/2:ℕ):ℤ)+1)) :
    min ((n:ℤ)-4) (2*(((n+1)/2:ℕ):ℤ)+a-5) ≤ 1+(k:ℤ) := by
  let c : ℤ := (((n+1)/2:ℕ):ℤ)
  have hc : 4 ≤ c := by dsimp [c]; omega
  have room : c+3 < (n:ℤ) := by dsimp [c]; omega
  by_contra bad
  have claim : ¬ Win n k (1,1) (1,0) (c+a,c+1) := by
    apply centre_flow_no_win_of_face (fun h₁ h₂ h₃ h₄ h₅ => centre_win_face h₁ h₂ h₃ h₄ h₅)
      (D := 2*c+a+1) (j := 1) (by omega) (by dsimp [c]; omega) (by dsimp; omega)
      (by dsimp [c]; omega) (by decide) (by decide)
    · simp [OnBoard]; omega
    · simp [Prod.ext_iff]; omega
    · simp [KAdj,Prod.ext_iff,abs_le]; omega
    · refine ⟨(c+a+1,c+2),?_,?_,?_,?_,?_,?_⟩
      · simp [OnBoard]; omega
      · simp [KAdj,Prod.ext_iff,abs_le] <;> omega
      · simp [DefenseLine]; omega
      · simp [DefenseLine]; omega
      · dsimp; omega
      · dsimp; omega
  exact claim win

/-- The sole diagonal-score-preserving response to the physical knight cut. -/
theorem centre_cut_keep_score {n : ℕ} {t : ℤ} (ht : 4 ≤ t) (hn : t+2 < (n:ℤ))
    (s : ℤ × ℤ) : (BMove n (1,1) (t+2,t+1) (t,t) s ∧ 2*t ≤ s.1+s.2) ↔
    s=(t+1,t-1) := by
  rw [centre_knight_cut_replies ht hn]
  constructor
  · rintro ⟨h,hs⟩
    rcases h with rfl | rfl | rfl <;> dsimp at hs <;> first | rfl | omega
  · rintro rfl
    exact ⟨Or.inr (Or.inr rfl),by dsimp; omega⟩

/-- After Kb2, ...NE, the legal knight cut and this answer, White's king
has made only one move; hence this branch takes at least n-3 White moves
INCLUDING the two already played. It is not a claim White must choose the cut. -/
theorem centre_after_cut_budget {n k : ℕ} (hn : 9 ≤ n) :
    let t := (((n+1)/2:ℕ):ℤ)+1
    Win n k (1,1) (t+2,t+1) (t+1,t-1) → (n:ℤ)-5 ≤ (k:ℤ) := by
  let t : ℤ := (((n+1)/2:ℕ):ℤ)+1
  change Win n k (1,1) (t+2,t+1) (t+1,t-1) → _
  intro win
  have ht : 4 ≤ t := by dsimp [t]; omega
  have hnr : t+2 < (n:ℤ) := by dsimp [t]; omega
  have hd : (n:ℤ)+2 ≤ 2*t := by dsimp [t]; omega
  by_contra bad
  apply centre_flow_no_win_of_face (fun h₁ h₂ h₃ h₄ h₅ => centre_win_face h₁ h₂ h₃ h₄ h₅)
    (D := 2*t) (j := 1) (by omega) (by omega) (by dsimp; omega) (by dsimp; omega)
    (by decide) (by decide) (w := (1,1)) (q := (t+2,t+1)) (b := (t+1,t-1)) ?_ ?_ ?_ ?_ win
  · simp [OnBoard]; omega
  · simp [Prod.ext_iff]; omega
  · simp [KAdj,Prod.ext_iff,abs_le]; omega
  · refine ⟨(t,t),?_,?_,?_,?_,?_,?_⟩
    · simp [OnBoard]; omega
    · simp [KAdj,Prod.ext_iff,abs_le] <;> omega
    · simp [DefenseLine] <;> omega
    · simp [DefenseLine] <;> omega
    · dsimp; omega
    · dsimp; omega

/-- Count the first tempo separately. A first queen move leaves j=0; a
first king move lets Black step NE and raise the diagonal threshold by 2.
Both branches cover every legal White opening. -/
theorem centre_opening_tempo_lower {n k : ℕ} (hn : 9 ≤ n) (e : ℤ) (he : e=0 ∨ e=1)
    (win : Win n k (0,0) (1,0) ((((n+1)/2:ℕ):ℤ),(((n+1)/2:ℕ):ℤ)+e)) :
    min ((n:ℤ)-4) (2*(((n+1)/2:ℕ):ℤ)+e-5) ≤ (k:ℤ) := by
  let c : ℤ := (((n+1)/2:ℕ):ℤ)
  have hc : 4 ≤ c := by dsimp [c]; omega
  have room : c+3 < (n:ℤ) := by dsimp [c]; omega
  have hD : (n:ℤ) ≤ 2*c+e := by dsimp [c]; omega
  change Win n k (0,0) (1,0) (c,c+e) at win
  change min ((n:ℤ)-4) (2*c+e-5) ≤ (k:ℤ)
  by_contra bad
  cases k with
  | zero => exact win
  | succ r =>
    rcases win with ⟨w,q,white,_,every⟩
    let faceRule : CentreFaceStatement := fun h₁ h₂ h₃ h₄ h₅ => centre_win_face h₁ h₂ h₃ h₄ h₅
    rcases white with ⟨qe,_,⟨_,hx,hy⟩,_⟩ | ⟨we,hq,_,hne,_⟩
    · subst q; simp only [abs_le] at hx hy
      let s : ℤ × ℤ := (c+1,c+e+1)
      let u : ℤ × ℤ := (c+2,c+e+2)
      have bs : OnBoard n s := by dsimp [OnBoard,s]; omega
      have bu : OnBoard n u := by dsimp [OnBoard,u]; omega
      have safe : ¬ DefenseLine (1,0) s := by simp [DefenseLine,s]; omega
      have safe' : ¬ DefenseLine (1,0) u := by simp [DefenseLine,u]; omega
      have hsep : w ≠ s ∧ ¬ KAdj w s := by simp [KAdj,Prod.ext_iff,abs_le,s] <;> omega
      have step : BMove n w (1,0) (c,c+e) s :=
        ⟨bs,by simp [KAdj,Prod.ext_iff,abs_le,s] <;> omega,Ne.symm hsep.1,
        fun h => hsep.2 (centre_king_symm h),Or.inr (centre_not_attacked safe)⟩
      apply centre_flow_no_win_of_face faceRule (D := 2*c+e+2) (j := 1)
        (by omega) (by omega) (by omega) (by omega) (by dsimp; omega) (by dsimp; omega)
        bs hsep.1 hsep.2 ?_ (every s step).2
      refine ⟨u,bu,?_,safe,safe',?_,?_⟩
      · simp [KAdj,Prod.ext_iff,abs_le,s,u] <;> omega
      · dsimp [s]; omega
      · dsimp [u]; omega
    · subst w
      have resp := centre_interior_response (b := (c,c+e)) (w := (0,0)) hq hne
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      rcases resp with capture|⟨s,u,bm,hp,hs,hu⟩
      · exact (every q capture).1 rfl
      · obtain ⟨bs,_,bu,adj,hqs,hqu⟩ := hp
        apply centre_flow_no_win_of_face faceRule (D := 2*c+e) (j := 0)
          (by omega) hD (by omega) (by omega) (by decide) (by decide) bs (Ne.symm bm.2.2.1)
          (fun h => bm.2.2.2.1 (centre_king_symm h)) ?_ (every s bm).2
        refine ⟨u,bu,adj,hqs,hqu,?_,?_⟩ <;> dsimp at hs hu <;> omega

end OMA.S_oeis_a225551.RefugeBridge


-- Source: layer-dominance/FinalQueen.lean
namespace OMA.S_oeis_a225551.RefugeBridge.LayerDominance
set_option linter.unnecessarySeqFocus false

/-- Moving the king can uncover check, but there is then a legal black reply. -/
theorem uncovered {n : ℕ} {w u q b : ℤ × ℤ} (hn : 2≤n) (hb : OnBoard n b) (hq : OnBoard n q)
    (before : ¬Attacked w q b) (kingStep : KAdj w u) (apart : ¬ KAdj w b)
    (distinct : u≠b) (legal : ¬ KAdj u b) (after_ : Attacked u q b) :
    ∃ z, BMove n u q b z := by
  classical
  by_contra no
  have none (z) : ¬ BMove n u q b z := fun h => no ⟨z,h⟩
  obtain ⟨dir,hd,l,len,loc,_⟩:=after_
  have blocker : ∃ j : ℕ, 1≤j ∧ j<l ∧
      (q.1+(j:ℤ)*dir.1,q.2+(j:ℤ)*dir.2)=w := by
    by_contra h
    exact before ⟨dir,hd,l,len,loc,fun j h1 h2 e => h ⟨j,h1,h2,e⟩⟩
  obtain ⟨j,hj,jl,wloc⟩:=blocker
  let sx : ℤ := if b.1+1<n then 1 else -1
  let sy : ℤ := if b.2+1<n then 1 else -1
  have xr : (sx=1 ∨ sx= -1) ∧ 0≤b.1+sx ∧ b.1+sx<n := by
    dsimp [sx];unfold OnBoard at hb;split <;> omega
  have yr : (sy=1 ∨ sy= -1) ∧ 0≤b.2+sy ∧ b.2+sy<n := by
    dsimp [sy];unfold OnBoard at hb;split <;> omega
  have cover (z : ℤ × ℤ) (ob : OnBoard n z) (adj : KAdj b z) (miss : ¬ DefenseLine q z) :=
    edgeTime_blocked none ob adj (Or.inr miss)
  unfold OnBoard at hb hq
  simp [KAdj,Prod.ext_iff,abs_le] at apart legal kingStep distinct
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp [Prod.ext_iff] at loc wloc
    have h0:=cover (b.1,b.2+sy) (by simp [OnBoard];omega) (by simp [KAdj,Prod.ext_iff,abs_le] <;> omega) (by simp [DefenseLine];omega)
    simp [abs_le] at h0
    omega
  · simp [Prod.ext_iff] at loc wloc
    have h0:=cover (b.1,b.2+sy) (by simp [OnBoard];omega) (by simp [KAdj,Prod.ext_iff,abs_le] <;> omega) (by simp [DefenseLine];omega)
    simp [abs_le] at h0
    omega
  · simp [Prod.ext_iff] at loc wloc
    have h0:=cover (b.1+sx,b.2) (by simp [OnBoard];omega) (by simp [KAdj,Prod.ext_iff,abs_le] <;> omega) (by simp [DefenseLine];omega)
    simp [abs_le] at h0
    omega
  · simp [Prod.ext_iff] at loc wloc
    have h0:=cover (b.1+sx,b.2) (by simp [OnBoard];omega) (by simp [KAdj,Prod.ext_iff,abs_le] <;> omega) (by simp [DefenseLine];omega)
    simp [abs_le] at h0
    omega
  · simp [Prod.ext_iff] at loc wloc
    have h0:=cover (b.1-(1:ℤ),b.2) (by simp [OnBoard];omega) (by simp [KAdj,Prod.ext_iff,abs_le] <;> omega) (by simp [DefenseLine];omega)
    simp [abs_le] at h0
    have h1:=cover (b.1,b.2-(1:ℤ)) (by simp [OnBoard];omega) (by simp [KAdj,Prod.ext_iff,abs_le] <;> omega) (by simp [DefenseLine];omega)
    simp [abs_le] at h1
    omega
  · simp [Prod.ext_iff] at loc wloc
    have h0:=cover (b.1-(1:ℤ),b.2) (by simp [OnBoard];omega) (by simp [KAdj,Prod.ext_iff,abs_le] <;> omega) (by simp [DefenseLine];omega)
    simp [abs_le] at h0
    have h1:=cover (b.1,b.2-(-1:ℤ)) (by simp [OnBoard];omega) (by simp [KAdj,Prod.ext_iff,abs_le] <;> omega) (by simp [DefenseLine];omega)
    simp [abs_le] at h1
    omega
  · simp [Prod.ext_iff] at loc wloc
    have h0:=cover (b.1-(-1:ℤ),b.2) (by simp [OnBoard];omega) (by simp [KAdj,Prod.ext_iff,abs_le] <;> omega) (by simp [DefenseLine];omega)
    simp [abs_le] at h0
    have h1:=cover (b.1,b.2-(1:ℤ)) (by simp [OnBoard];omega) (by simp [KAdj,Prod.ext_iff,abs_le] <;> omega) (by simp [DefenseLine];omega)
    simp [abs_le] at h1
    omega
  · simp [Prod.ext_iff] at loc wloc
    have h0:=cover (b.1-(-1:ℤ),b.2) (by simp [OnBoard];omega) (by simp [KAdj,Prod.ext_iff,abs_le] <;> omega) (by simp [DefenseLine];omega)
    simp [abs_le] at h0
    have h1:=cover (b.1,b.2-(-1:ℤ)) (by simp [OnBoard];omega) (by simp [KAdj,Prod.ext_iff,abs_le] <;> omega) (by simp [DefenseLine];omega)
    simp [abs_le] at h1
    omega

theorem sharpFace {n r : ℕ} {w q b : ℤ × ℤ}
    (hn : 5 ≤ n) (hb : OnBoard n b) (hwb : w ≠ b) (hka : ¬ KAdj w b)
    (hq : OnBoard n q) (safe : ¬Attacked w q b) (hwin : Win n r w q b) :
    w.1 ≤ (r : ℤ) + 1 ∨ w.2 ≤ (r : ℤ) + 1 ∨
      (n : ℤ) - 2 ≤ w.1 + (r : ℤ) ∨ (n : ℤ) - 2 ≤ w.2 + (r : ℤ) := by
  induction r generalizing w q b with
  | zero => exact False.elim hwin
  | succ r ih =>
    obtain ⟨w', q', hMove, hLive, hReply⟩ := hwin
    have hStep :
        (w' ≠ b ∧ ¬ KAdj w' b) ∧
        (-1 ≤ w.1 - w'.1 ∧ w.1 - w'.1 ≤ 1) ∧
        (-1 ≤ w.2 - w'.2 ∧ w.2 - w'.2 ≤ 1) := by
      rcases hMove with ⟨_, _, ⟨_, hx, hy⟩, _, hneq, hNot⟩ |
          ⟨he, _⟩
      · exact ⟨⟨hneq, hNot⟩, abs_le.mp hx, abs_le.mp hy⟩
      · subst w'
        exact ⟨⟨hwb, hka⟩, by omega⟩
    by_cases hSome : ∃ s, BMove n w' q' b s
    · obtain ⟨s, hs⟩ := hSome
      have hWS : ¬ KAdj w' s := fun ha => hs.2.2.2.1 (centre_king_symm ha)
      have qOn : OnBoard n q' := by
        rcases hMove with ⟨e,_⟩|⟨_,o,_⟩
        · simpa [e] using hq
        · exact o
      have hFace := ih hs.1 (Ne.symm hs.2.2.1) hWS qOn (hs.2.2.2.2.resolve_left (hReply s hs).1) (hReply s hs).2
      omega
    · have hNo : ∀ s, ¬ BMove n w' q' b s := fun s h => hSome ⟨s, h⟩
      have hFace := edgeTime_mate_face hn hb hStep.1.1 hStep.1.2 (hLive.resolve_right hSome) hNo
      rcases hMove with ⟨eq,_,walk,_,ne,sep⟩|⟨eq,_⟩
      · subst q';exact (hSome (uncovered (by omega) hb hq safe walk hka ne sep (hLive.resolve_right hSome))).elim
      · subst w';omega
end OMA.S_oeis_a225551.RefugeBridge.LayerDominance


-- Source: layer-dominance/CentralLower.lean
namespace OMA.S_oeis_a225551.RefugeBridge.LayerDominance
/-- The strengthened face condition buys one unit of diagonal score. -/
theorem flow {n j r : ℕ} {w q b : ℤ × ℤ} {D : ℤ} (hn : 5 ≤ n)
    (hD : (n:ℤ) ≤ D) (hTop : (j:ℤ)+r+5 ≤ n) (hLow : (j:ℤ)+r+6 ≤ D)
    (hwx : w.1 ≤ j) (hwy : w.2 ≤ j) (hb : OnBoard n b)
    (hwb : w ≠ b) (hKa : ¬ KAdj w b) (qOn : OnBoard n q) (hp : CentreFlow n q b D) : ¬ Win n r w q b := by
  induction r generalizing w q b j with
  | zero => exact fun h => h
  | succ r ih =>
    intro win
    obtain ⟨v,hv,hab,hbs,hvs,hsb,hsv⟩ := hp
    obtain ⟨hbx₀,hbx₁,hby₀,hby₁⟩ := hb
    have hbBoard : OnBoard n b := ⟨hbx₀,hbx₁,hby₀,hby₁⟩
    have ⟨_,hdx,hdy⟩ := hab
    simp only [abs_le] at hdx hdy
    by_cases hiX : b.1+1 < (n:ℤ)
    · by_cases hiY : b.2+1 < (n:ℤ)
      · have loX : 1 ≤ b.1 := by omega
        have loY : 1 ≤ b.2 := by omega
        have face := sharpFace hn hbBoard hwb hKa qOn (centre_not_attacked hbs) win
        have wsum : w.1+w.2+5 ≤ D := by omega
        rcases win with ⟨w',q',white,_,all⟩
        have next {s q₁ w₁ : ℤ × ℤ} (bm : BMove n w₁ q₁ b s)
            (wx : w₁.1 ≤ (j:ℤ)+1) (wy : w₁.2 ≤ (j:ℤ)+1)
            (onQ : OnBoard n q₁) (flow : CentreFlow n q₁ s D) : ¬ Win n r w₁ q₁ s := by
          apply ih (j := j+1) (by omega) (by omega) (by omega) (by omega) bm.1
            (Ne.symm bm.2.2.1) (fun h => bm.2.2.2.1 (centre_king_symm h)) onQ flow
        rcases white with ⟨eq,_,⟨_,wx,wy⟩,_⟩ | ⟨eq,hq,_,hne,_⟩
        · subst q'
          simp only [abs_le] at wx wy
          obtain ⟨h₁,h₂⟩ := flow_apart (w := w') (v := v) (by omega)
          have bm : BMove n w' q b v := ⟨hv,hab,h₁,h₂,Or.inr (centre_not_attacked hvs)⟩
          exact next bm (by omega) (by omega) qOn ⟨b,hbBoard,centre_king_symm hab,hvs,hbs,hsv,hsb⟩ (all v bm).2
        · subst w'
          rcases centre_interior_response hq hne loX loY hiX hiY (by omega : w.1+w.2+5 ≤ b.1+b.2)
            with cap | ⟨s,u,bm,link,hs,hu⟩
          · exact (all q' cap).1 rfl
          · rcases link with ⟨_,_,hub,hsu,hqs,hqu⟩
            exact next bm (by omega) (by omega) hq
              ⟨u,hub,hsu,hqs,hqu,by omega,by omega⟩ (all s bm).2
      · have hy := hv.1
        apply centre_reserve_no_win (l := (0,(n:ℤ)-3)) hn hbBoard (by dsimp; omega) (by dsimp; omega) ?_ ?_ win
        · exact ⟨v,hv,hab,hbs,hvs,⟨hbx₀,by dsimp; omega⟩,⟨hy,by dsimp; omega⟩⟩
        · right; dsimp; omega
    · have hy := hv.2.2.1
      apply centre_reserve_no_win (l := ((n:ℤ)-3,0)) hn hbBoard (by dsimp; omega) (by dsimp; omega) ?_ ?_ win
      · exact ⟨v,hv,hab,hbs,hvs,⟨by dsimp; omega,hby₀⟩,⟨by dsimp; omega,hy⟩⟩
      · left; dsimp; omega


/-- Both central roots resist every white strategy through n-5 white moves. -/
theorem rootLower {n k : ℕ} (hn : 9 ≤ n) (e : ℤ) (he : e=0 ∨ e=1)
    (win : Win n k (0,0) (1,0) ((((n+1)/2:ℕ):ℤ),(((n+1)/2:ℕ):ℤ)+e)) :
    (n:ℤ)-4 ≤ (k:ℤ) := by
  let c : ℤ := (((n+1)/2:ℕ):ℤ)
  have hc : 4 ≤ c := by dsimp [c]; omega
  have room : c+3 < (n:ℤ) := by dsimp [c]; omega
  have hD : (n:ℤ) ≤ 2*c+e := by dsimp [c]; omega
  change Win n k (0,0) (1,0) (c,c+e) at win
  change (n:ℤ)-4 ≤ (k:ℤ)
  by_contra bad
  cases k with
  | zero => exact win
  | succ r =>
    rcases win with ⟨w,q,white,_,every⟩
    rcases white with ⟨qe,_,⟨_,hx,hy⟩,_⟩ | ⟨we,hq,_,hne,_⟩
    · subst q; simp only [abs_le] at hx hy
      let s : ℤ × ℤ := (c+1,c+e+1)
      let u : ℤ × ℤ := (c+2,c+e+2)
      have bs : OnBoard n s := by dsimp [OnBoard,s]; omega
      have bu : OnBoard n u := by dsimp [OnBoard,u]; omega
      have safe : ¬ DefenseLine (1,0) s := by simp [DefenseLine,s]; omega
      have safe' : ¬ DefenseLine (1,0) u := by simp [DefenseLine,u]; omega
      have hsep : w ≠ s ∧ ¬ KAdj w s := by simp [KAdj,Prod.ext_iff,abs_le,s] <;> omega
      have step : BMove n w (1,0) (c,c+e) s :=
        ⟨bs,by simp [KAdj,Prod.ext_iff,abs_le,s] <;> omega,Ne.symm hsep.1,
        fun h => hsep.2 (centre_king_symm h),Or.inr (centre_not_attacked safe)⟩
      apply flow (D := 2*c+e+2) (j := 1)
        (by omega) (by omega) (by omega) (by omega) (by dsimp; omega) (by dsimp; omega)
        bs hsep.1 hsep.2 (by simp [OnBoard];omega) ?_ (every s step).2
      refine ⟨u,bu,?_,safe,safe',?_,?_⟩
      · simp [KAdj,Prod.ext_iff,abs_le,s,u] <;> omega
      · dsimp [s]; omega
      · dsimp [u]; omega
    · subst w
      have resp := centre_interior_response (b := (c,c+e)) (w := (0,0)) hq hne
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      rcases resp with capture|⟨s,u,bm,hp,hs,hu⟩
      · exact (every q capture).1 rfl
      · obtain ⟨bs,_,bu,adj,hqs,hqu⟩ := hp
        apply flow (D := 2*c+e) (j := 0)
          (by omega) hD (by omega) (by omega) (by decide) (by decide) bs (Ne.symm bm.2.2.1)
          (fun h => bm.2.2.2.1 (centre_king_symm h)) hq ?_ (every s bm).2
        refine ⟨u,bu,adj,hqs,hqu,?_,?_⟩ <;> dsimp at hs hu <;> omega


end OMA.S_oeis_a225551.RefugeBridge.LayerDominance


-- Source: boundary-strip/RefugeClock.lean
namespace OMA.S_oeis_a225551.RefugeBridge.BoundaryStrip

abbrev Pt := ℤ × ℤ
def Cap (m : ℤ) (p : Pt) := p.1 ≤ m ∧ p.2 ≤ m
def Pair (n : ℕ) (D m : ℤ) (q b : Pt) := ∃ v, OnBoard n v ∧ KAdj b v ∧
  ¬DefenseLine q b ∧ ¬DefenseLine q v ∧ D ≤ b.1+b.2 ∧ D ≤ v.1+v.2 ∧ Cap m b ∧ Cap m v

def Far (w b : Pt) := w.1+4 ≤ b.1 ∨ b.1+4 ≤ w.1 ∨ w.2+4 ≤ b.2 ∨ b.2+4 ≤ w.2

private theorem separate {D : ℤ} {w b u s : Pt} (mode : w.1+w.2+5 ≤ D ∨ Far w b)
    (score : w.1+w.2+5 ≤ D → u.1+u.2+3 ≤ s.1+s.2)
    (ux : |u.1-w.1| ≤ 1) (uy : |u.2-w.2| ≤ 1) (sx : |s.1-b.1| ≤ 1) (sy : |s.2-b.2| ≤ 1) :
    s≠u ∧ ¬KAdj s u := by
  rcases mode with low|far
  · exact flow_apart (score low)
  · unfold Far at far
    simp only [abs_le] at *
    constructor
    · rintro rfl;omega
    · rintro ⟨_,hx,hy⟩;simp only [abs_le] at hx hy;omega

private theorem reset {n : ℕ} {q b w : Pt} {D m : ℤ} (hq : OnBoard n q) (ne : q≠b)
    (bx : 1 ≤ b.1 ∧ b.1+1<n) (by_ : 1 ≤ b.2 ∧ b.2+1<n)
    (cap : Cap m b) (score : D ≤ b.1+b.2) (apart : w.1+w.2+5 ≤ D ∨ Far w b) :
    BMove n w q b q ∨ ∃ s, BMove n w q b s ∧ Pair n D (m+1) q s := by
  obtain ⟨x,y⟩:=b
  obtain ⟨qx,qy⟩:=q
  dsimp at bx by_ score
  by_cases adj : KAdj (x,y) (qx,qy)
  · have aa:=adj
    simp only [KAdj,abs_le] at aa
    obtain ⟨nw,far⟩:=separate (u:=w) (s:=(qx,qy)) apart (by dsimp at *;omega) (by simp) (by simp) (by dsimp;rw [abs_le];omega) (by dsimp;rw [abs_le];omega)
    exact Or.inl ⟨hq,adj,nw,far,Or.inl rfl⟩
  right
  have choice (a b c d : ℤ) (da : -1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 ∧ (a≠0 ∨ b≠0) ∧ 0 ≤ a+b)
      (dc : -1 ≤ c ∧ c ≤ 1 ∧ -1 ≤ d ∧ d ≤ 1 ∧ 0 ≤ c+d) (link : KAdj (a,b) (c,d))
      (safe : ¬DefenseLine (qx-x,qy-y) (a,b) ∧ ¬DefenseLine (qx-x,qy-y) (c,d)) :
      ∃ s, BMove n w (qx,qy) (x,y) s ∧ Pair n D (m+1) (qx,qy) s := by
    have hs:=diagonal_translate safe.1
    have hu:=diagonal_translate safe.2
    have cut:=separate (u:=w) (s:=(x+a,y+b)) apart (by dsimp;omega) (by simp) (by simp) (by dsimp;rw [abs_le];omega) (by dsimp;rw [abs_le];omega)
    refine ⟨(x+a,y+b),⟨by simp [OnBoard];omega,by simp [KAdj,abs_le,Prod.ext_iff];omega,
      cut.1,cut.2,Or.inr (centre_not_attacked hs)⟩,(x+c,y+d),by simp [OnBoard];omega,
      by simp [KAdj,abs_le,Prod.ext_iff] at link ⊢;omega,hs,hu,by dsimp;omega,by dsimp;omega,?_,?_⟩ <;>
      simp [Cap] at cap ⊢ <;> omega
  have far : qx-x ≤ -2 ∨ 2 ≤ qx-x ∨ qy-y ≤ -2 ∨ 2 ≤ qy-y := by simp [KAdj,abs_le,Prod.ext_iff] at adj ne;omega
  rcases diagonal_cases (qx-x) (qy-y) far with h|h|h|h|h|h|h|h <;>
    exact choice _ _ _ _ (by decide) (by decide) (by unfold KAdj; decide) h

abbrev High (n : ℕ) (b : Pt) := b.1=(n:ℤ)-1 ∨ b.2=(n:ℤ)-1

def Meeting (n : ℕ) (t z : ℤ) (w q b : Pt) :=
  ¬Far w b ∧ 2*t-5 ≤ w.1+w.2 ∧ Pair n (2*t-1) (t+z) q b

theorem contactWindow {n : ℕ} {t z : ℤ} {w q b : Pt} (h : Meeting n t z w q b) :
    t-z-4 ≤ w.1 ∧ w.1 ≤ t+z+3 ∧ t-z-4 ≤ w.2 ∧ w.2 ≤ t+z+3 := by
  obtain ⟨near,_,v,_,_,_,_,score,_,cap,_⟩:=h
  unfold Far at near
  unfold Cap at cap
  omega

/-- A winning strategy avoiding the contact threshold at WHITE-to-move nodes
until the first high edge. After that edge normal Win has no restriction. -/
def Avoid (n : ℕ) (t : ℤ) : ℕ → ℤ → Pt → Pt → Pt → Prop
  | 0,_,_,_,_ => False
  | k+1,z,w,q,b => if High n b then Win n (k+1) w q b else
      (¬Meeting n t z w q b) ∧ ∃ u v, WMove n w q b u v ∧ (Attacked u v b ∨ ∃ z, BMove n u v b z) ∧
        ∀ f, BMove n u v b f → f≠v ∧ Avoid n t k (if u=w then z+1 else z) u v f


private theorem clock {n : ℕ} (t : ℤ) (br : (n:ℤ)=2*t) (big : 5 ≤ t)
    (r : ℕ) (j z : ℤ) (w q b : Pt) (hj : w.1 ≤ j ∧ w.2 ≤ j)
    (bank : (r:ℤ)+j+z ≤ 3*t-6) (hb : OnBoard n b) (pair : Pair n (2*t-1) (t+z) q b) :
    ¬Avoid n t r z w q b := by
  induction r generalizing j z w q b with
  | zero => exact fun h=>h
  | succ r ih =>
    rintro strat
    have keep:=pair
    obtain ⟨v,hv,adj,hbq,hvq,hD,hDv,cap,capv⟩:=pair
    have bounds:=hb;rcases bounds with ⟨xl,xh,yl,yh⟩
    simp only [Avoid] at strat
    by_cases high : High n b
    · rw [if_pos high] at strat
      have ad:=adj
      simp only [KAdj,abs_le] at ad
      have off:=cap
      unfold Cap at off
      rcases high with hx|hy
      · apply centre_reserve_no_win (l:=((n:ℤ)-3,0)) (by omega) hb (by dsimp;omega) (by dsimp;omega) ?_ ?_ strat
        · exact ⟨v,hv,adj,hbq,hvq,⟨by dsimp;omega,yl⟩,⟨by dsimp;omega,hv.2.2.1⟩⟩
        · left;dsimp;omega
      · apply centre_reserve_no_win (l:=(0,(n:ℤ)-3)) (by omega) hb (by dsimp;omega) (by dsimp;omega) ?_ ?_ strat
        · exact ⟨v,hv,adj,hbq,hvq,⟨xl,by dsimp;omega⟩,⟨hv.1,by dsimp;omega⟩⟩
        · right;dsimp;omega
    · rw [if_neg high] at strat
      obtain ⟨avoid,u,p,move,_,all⟩:=strat
      have apart : w.1+w.2+5 ≤ 2*t-1 ∨ Far w b := by
        by_contra bad
        exact avoid ⟨by tauto,by omega,keep⟩
      unfold High at high
      rcases move with ⟨eq,_,⟨walk,dx,dy⟩,_⟩|⟨eq,on,_,ne,_⟩
      · subst p
        simp only [abs_le] at dx dy
        obtain ⟨nw,far⟩:=separate (u:=u) (s:=v) apart (by omega) (by rw [abs_le];omega) (by rw [abs_le];omega) (by have h:=adj.2.1;rw [abs_le] at h ⊢;omega) (by have h:=adj.2.2;rw [abs_le] at h ⊢;omega)
        have bm : BMove n u q b v := ⟨hv,adj,nw,far,Or.inr (centre_not_attacked hvq)⟩
        exact ih (j+1) z u q v (by omega) (by omega) hv
          ⟨b,hb,centre_king_symm adj,hvq,hbq,hDv,hD,capv,cap⟩ (by simpa [Ne.symm walk] using (all v bm).2)
      · subst u
        obtain hit|⟨s,bm,newPair⟩:=reset on ne (by omega) (by omega) cap hD apart
        · exact (all p hit).1 rfl
        · apply ih j (z+1) w p s hj (by omega) bm.1 ?_ (by simpa using (all s bm).2)
          simpa [add_assoc] using newPair

/-- Any full winning strategy that postpones contact until the first high edge
costs at least 3t-5 on the original diagonal root of the even board. -/
theorem contactOrCost (t k : ℕ) (big : 5 ≤ t)
    (policy : Avoid (2*t) (t:ℤ) k 0 (0,0) (1,0) ((t:ℤ),(t:ℤ))) :
    3*(t:ℤ)-5 ≤ k := by
  by_contra small
  apply clock (n:=2*t) (t:ℤ) (by omega) (by omega) k 0 0 (0,0) (1,0) ((t:ℤ),(t:ℤ))
    (by decide) (by omega) (by simp [OnBoard];omega) ?_ policy
  refine ⟨((t:ℤ)-1,(t:ℤ)),?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [OnBoard,KAdj,Prod.ext_iff,abs_le,DefenseLine,Cap] <;> omega
/-- With the queen stationary this particular black policy permits a real contact
prefix. Index l counts completed white king steps; idleB t 0 is the root. -/
def idleB (t l : ℤ) : Pt := (t-l%2,t)

theorem quietStep {n : ℕ} (t l : ℤ) (board : (n:ℤ)=2*t) (big : 5 ≤ t) (time : 0 ≤ l ∧ l<t-2) :
    WMove n (l,l) (1,0) (idleB t l) (l+1,l+1) (1,0) ∧
    BMove n (l+1,l+1) (1,0) (idleB t l) (idleB t (l+1)) := by
  constructor
  · left;refine ⟨rfl,?_,?_,?_,?_,?_⟩ <;> simp [idleB,OnBoard,KAdj,Prod.ext_iff,abs_le] <;> omega
  · refine ⟨?_,?_,?_,?_,Or.inr (centre_not_attacked ?_)⟩ <;>
      simp [idleB,OnBoard,KAdj,Prod.ext_iff,abs_le,DefenseLine] <;> omega

theorem firstQuietContact {n : ℕ} (t : ℤ) (board : (n:ℤ)=2*t) (big : 5 ≤ t) :
    Meeting n t 0 (t-2,t-2) (1,0) (idleB t (t-2)) ∧
    ∀ l : ℤ, 0 ≤ l → l<t-2 → ¬Meeting n t 0 (l,l) (1,0) (idleB t l) := by
  constructor
  · refine ⟨by simp [Far,idleB];omega,by dsimp;omega,idleB t (t-1),?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [idleB,OnBoard,KAdj,Prod.ext_iff,abs_le,DefenseLine,Cap] <;> omega
  · intro l lo hi met
    have h:=met.2.1
    dsimp at h;omega


theorem oldClockSharp {k : ℕ} (h : Win 28 k (16,16) (21,26) (24,27)) : 10 ≤ k := by
  have bound:=LayerDominance.sharpFace (by decide : 5≤28) (b:=(24,27)) (w:=(16,16)) (q:=(21,26))
    (by simp [OnBoard]) (by decide) (by simp [KAdj]) (by simp [OnBoard])
    (centre_not_attacked (by simp [DefenseLine])) h
  dsimp at bound;omega

end OMA.S_oeis_a225551.RefugeBridge.BoundaryStrip


-- Source: contact-refuge/LocalEscape.lean
namespace OMA.S_oeis_a225551.RefugeBridge.ContactRefuge
set_option linter.unusedSimpArgs false
abbrev Pt := ℤ × ℤ
abbrev plus (p q : Pt) : Pt := (p.1+q.1,p.2+q.2)
abbrev sub (p q : Pt) : Pt := (p.1-q.1,p.2-q.2)
abbrev moves : List Pt := [(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)]
abbrev signs : List Pt := [(-1,-1),(-1,1),(1,-1),(1,1)]
abbrev Apart (p q : Pt) := p.1+2 ≤ q.1 ∨ q.1+2 ≤ p.1 ∨ p.2+2 ≤ q.2 ∨ q.2+2 ≤ p.2
abbrev Free (q p : Pt) := q.1≠p.1 ∧ q.2≠p.2 ∧ q.1-q.2≠p.1-p.2 ∧ q.1+q.2≠p.1+p.2
abbrev Clean (q s d : Pt) := Free q s ∧ Free q (plus s (d.1,0)) ∧ Free q (plus s (0,d.2)) ∧ Free q (plus s d)

inductive Plan : ℕ → Pt → Pt → Prop where
| take {k q w} (a : q∈moves) (z : Apart w q) : Plan k q w
| enter {k q w} (s d : Pt) (hs : s∈moves) (hd : d∈signs) (z : Apart w s)
    (clean : Clean q s d) : Plan k q w
| wait {k q w} (s : Pt) (hs : s∈moves) (z : Apart w s) (free : Free q s)
    (next : ∀ e∈moves, plus w e≠q → Apart (plus w e) s → Plan k (sub q s) (sub (plus w e) s)) :
    Plan (k+1) q w

private def test : ℕ → Pt → Pt → Bool
  | k,q,w => decide (q∈moves ∧ Apart w q) || moves.any fun s =>
    decide (Apart w s) && ((signs.any fun d => decide (Clean q s d)) ||
       match k with
       | 0 => false
       | l+1 => decide (Free q s) && moves.all fun e =>
           !(decide (plus w e≠q ∧ Apart (plus w e) s)) || test l (sub q s) (sub (plus w e) s))

private theorem testSound (k : ℕ) (q w : Pt) (ok : test k q w=true) : Plan k q w := by
  induction k generalizing q w with
  | zero =>
    rw [test] at ok
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,
      Bool.or_false] at ok
    rcases ok with ⟨a,z⟩|⟨s,hs,z,d,hd,good⟩
    · exact .take a z
    · exact .enter s d hs hd z good
  | succ k ih =>
    rw [test] at ok
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.all_eq_true] at ok
    rcases ok with ⟨a,z⟩|⟨s,hs,z,choice⟩
    · exact .take a z
    rcases choice with ⟨d,hd,good⟩|⟨free,all⟩
    · exact .enter s d hs hd z good
    · apply Plan.wait s hs z free
      intro e he ne far
      apply ih
      simpa [ne,far] using all e he

private theorem two {k : ℕ} {q w : Pt} (hw : Apart w (0,0))
    (s d u f : Pt) (hs : s∈moves) (hd : d∈signs) (hu : u∈moves) (hf : f∈signs)
    (spread : ∀ a : Pt, Apart a (0,0) → Apart a s ∨ Apart a u)
    (clean : Clean q s d ∧ Clean q u f) : Plan k q w := by
  rcases spread w hw with h|h
  · exact .enter s d hs hd h clean.1
  · exact .enter u f hu hf h clean.2
private theorem farQueen {k : ℕ} (qx qy : ℤ) (w : Pt) (hw : Apart w (0,0))
    (far : qx ≤ -3 ∨ 3 ≤ qx ∨ qy ≤ -3 ∨ 3 ≤ qy) : Plan k (qx,qy) w := by
  by_cases h0 : qx-qy = 0
  · apply two hw (-1,0) (-1,1) (0,-1) (1,-1) (by decide) (by decide) (by decide) (by decide)
    · intro a h;simp only [Apart] at *;dsimp at *;omega
    · simp [Clean,Free,plus];omega
  · by_cases h1 : qx-qy = -1
    · apply two hw (-1,1) (-1,1) (0,-1) (1,1) (by decide) (by decide) (by decide) (by decide)
      · intro a h;simp only [Apart] at *;dsimp at *;omega
      · simp [Clean,Free,plus];omega
    · by_cases h2 : qx-qy = 1
      · apply two hw (-1,0) (1,1) (0,1) (-1,-1) (by decide) (by decide) (by decide) (by decide)
        · intro a h;simp only [Apart] at *;dsimp at *;omega
        · simp [Clean,Free,plus];omega
      · by_cases h3 : qx+qy = -1
        · apply two hw (-1,-1) (-1,-1) (0,1) (1,-1) (by decide) (by decide) (by decide) (by decide)
          · intro a h;simp only [Apart] at *;dsimp at *;omega
          · simp [Clean,Free,plus];omega
        · by_cases h4 : qx+qy = 0
          · apply two hw (-1,-1) (-1,-1) (0,1) (1,1) (by decide) (by decide) (by decide) (by decide)
            · intro a h;simp only [Apart] at *;dsimp at *;omega
            · simp [Clean,Free,plus];omega
          · by_cases h5 : qx = -1
            · by_cases h6 : qx+qy = -4
              · apply two hw (0,1) (1,-1) (1,0) (-1,1) (by decide) (by decide) (by decide) (by decide)
                · intro a h;simp only [Apart] at *;dsimp at *;omega
                · simp [Clean,Free,plus];omega
              · apply two hw (0,-1) (1,1) (1,0) (-1,-1) (by decide) (by decide) (by decide) (by decide)
                · intro a h;simp only [Apart] at *;dsimp at *;omega
                · simp [Clean,Free,plus];omega
            · by_cases h6 : qy = -1
              · by_cases h7 : qx+qy = -4
                · apply two hw (0,1) (1,-1) (1,0) (-1,1) (by decide) (by decide) (by decide) (by decide)
                  · intro a h;simp only [Apart] at *;dsimp at *;omega
                  · simp [Clean,Free,plus];omega
                · apply two hw (-1,0) (1,1) (0,1) (-1,-1) (by decide) (by decide) (by decide) (by decide)
                  · intro a h;simp only [Apart] at *;dsimp at *;omega
                  · simp [Clean,Free,plus];omega
              · by_cases h7 : qx+qy = -2
                · by_cases h8 : qy = 1
                  · apply two hw (0,-1) (1,1) (1,0) (-1,-1) (by decide) (by decide) (by decide) (by decide)
                    · intro a h;simp only [Apart] at *;dsimp at *;omega
                    · simp [Clean,Free,plus];omega
                  · apply two hw (-1,0) (1,1) (0,1) (-1,-1) (by decide) (by decide) (by decide) (by decide)
                    · intro a h;simp only [Apart] at *;dsimp at *;omega
                    · simp [Clean,Free,plus];omega
                · by_cases h8 : qy = 0
                  · by_cases h9 : qx+qy = -3
                    · apply two hw (0,-1) (1,-1) (0,1) (1,1) (by decide) (by decide) (by decide) (by decide)
                      · intro a h;simp only [Apart] at *;dsimp at *;omega
                      · simp [Clean,Free,plus];omega
                    · apply two hw (-1,-1) (1,-1) (0,1) (-1,1) (by decide) (by decide) (by decide) (by decide)
                      · intro a h;simp only [Apart] at *;dsimp at *;omega
                      · simp [Clean,Free,plus];omega
                  · by_cases h9 : qx = 0
                    · by_cases h10 : qx+qy = -3
                      · apply two hw (-1,0) (-1,1) (1,0) (1,1) (by decide) (by decide) (by decide) (by decide)
                        · intro a h;simp only [Apart] at *;dsimp at *;omega
                        · simp [Clean,Free,plus];omega
                      · apply two hw (-1,-1) (-1,1) (1,0) (1,-1) (by decide) (by decide) (by decide) (by decide)
                        · intro a h;simp only [Apart] at *;dsimp at *;omega
                        · simp [Clean,Free,plus];omega
                    · apply two hw (-1,0) (1,-1) (0,-1) (-1,1) (by decide) (by decide) (by decide) (by decide)
                      · intro a h;simp only [Apart] at *;dsimp at *;omega
                      · simp [Clean,Free,plus];omega
private theorem farKing (qx qy : ℤ) (w : Pt) (wx : w.1 ≤ -3 ∨ 3 ≤ w.1 ∨ w.2 ≤ -3 ∨ 3 ≤ w.2)
    (small : -2 ≤ qx ∧ qx ≤ 2 ∧ -2 ≤ qy ∧ qy ≤ 2) (ne : (qx,qy)≠(0,0)) : Plan 2 (qx,qy) w := by
  by_cases hit1 : (qx,qy)=(-2,-2)
  · rcases Prod.mk.inj hit1 with ⟨rfl,rfl⟩
    exact .enter (-1,1) (1,1) (by decide) (by decide) (by simp [Apart];omega) (by decide)
  by_cases hit2 : (qx,qy)=(-2,-1)
  · rcases Prod.mk.inj hit2 with ⟨rfl,rfl⟩
    exact .enter (1,0) (1,1) (by decide) (by decide) (by simp [Apart];omega) (by decide)
  by_cases hit3 : (qx,qy)=(-2,0)
  · rcases Prod.mk.inj hit3 with ⟨rfl,rfl⟩
    exact .enter (1,-1) (1,-1) (by decide) (by decide) (by simp [Apart];omega) (by decide)
  by_cases hit4 : (qx,qy)=(-2,1)
  · rcases Prod.mk.inj hit4 with ⟨rfl,rfl⟩
    exact .enter (1,-1) (1,1) (by decide) (by decide) (by simp [Apart];omega) (by decide)
  by_cases hit5 : (qx,qy)=(-2,2)
  · rcases Prod.mk.inj hit5 with ⟨rfl,rfl⟩
    exact .enter (-1,-1) (1,-1) (by decide) (by decide) (by simp [Apart];omega) (by decide)
  by_cases hit6 : (qx,qy)=(-1,-2)
  · rcases Prod.mk.inj hit6 with ⟨rfl,rfl⟩
    exact .enter (0,1) (1,1) (by decide) (by decide) (by simp [Apart];omega) (by decide)
  by_cases hit7 : (qx,qy)=(-1,-1)
  · rcases Prod.mk.inj hit7 with ⟨rfl,rfl⟩
    exact .take (by decide) (by simp [Apart];omega)
  by_cases hit8 : (qx,qy)=(-1,0)
  · rcases Prod.mk.inj hit8 with ⟨rfl,rfl⟩
    exact .take (by decide) (by simp [Apart];omega)
  by_cases hit9 : (qx,qy)=(-1,1)
  · rcases Prod.mk.inj hit9 with ⟨rfl,rfl⟩
    exact .take (by decide) (by simp [Apart];omega)
  by_cases hit10 : (qx,qy)=(-1,2)
  · rcases Prod.mk.inj hit10 with ⟨rfl,rfl⟩
    exact .enter (0,-1) (1,-1) (by decide) (by decide) (by simp [Apart];omega) (by decide)
  by_cases hit11 : (qx,qy)=(0,-2)
  · rcases Prod.mk.inj hit11 with ⟨rfl,rfl⟩
    exact .enter (-1,1) (-1,1) (by decide) (by decide) (by simp [Apart];omega) (by decide)
  by_cases hit12 : (qx,qy)=(0,-1)
  · rcases Prod.mk.inj hit12 with ⟨rfl,rfl⟩
    exact .take (by decide) (by simp [Apart];omega)
  by_cases hit13 : (qx,qy)=(0,1)
  · rcases Prod.mk.inj hit13 with ⟨rfl,rfl⟩
    exact .take (by decide) (by simp [Apart];omega)
  by_cases hit14 : (qx,qy)=(0,2)
  · rcases Prod.mk.inj hit14 with ⟨rfl,rfl⟩
    exact .enter (-1,-1) (-1,-1) (by decide) (by decide) (by simp [Apart];omega) (by decide)
  by_cases hit15 : (qx,qy)=(1,-2)
  · rcases Prod.mk.inj hit15 with ⟨rfl,rfl⟩
    exact .enter (-1,1) (1,1) (by decide) (by decide) (by simp [Apart];omega) (by decide)
  by_cases hit16 : (qx,qy)=(1,-1)
  · rcases Prod.mk.inj hit16 with ⟨rfl,rfl⟩
    exact .take (by decide) (by simp [Apart];omega)
  by_cases hit17 : (qx,qy)=(1,0)
  · rcases Prod.mk.inj hit17 with ⟨rfl,rfl⟩
    exact .take (by decide) (by simp [Apart];omega)
  by_cases hit18 : (qx,qy)=(1,1)
  · rcases Prod.mk.inj hit18 with ⟨rfl,rfl⟩
    exact .take (by decide) (by simp [Apart];omega)
  by_cases hit19 : (qx,qy)=(1,2)
  · rcases Prod.mk.inj hit19 with ⟨rfl,rfl⟩
    exact .enter (-1,-1) (1,-1) (by decide) (by decide) (by simp [Apart];omega) (by decide)
  by_cases hit20 : (qx,qy)=(2,-2)
  · rcases Prod.mk.inj hit20 with ⟨rfl,rfl⟩
    exact .enter (-1,-1) (-1,1) (by decide) (by decide) (by simp [Apart];omega) (by decide)
  by_cases hit21 : (qx,qy)=(2,-1)
  · rcases Prod.mk.inj hit21 with ⟨rfl,rfl⟩
    exact .enter (-1,0) (-1,1) (by decide) (by decide) (by simp [Apart];omega) (by decide)
  by_cases hit22 : (qx,qy)=(2,0)
  · rcases Prod.mk.inj hit22 with ⟨rfl,rfl⟩
    exact .enter (-1,-1) (-1,-1) (by decide) (by decide) (by simp [Apart];omega) (by decide)
  by_cases hit23 : (qx,qy)=(2,1)
  · rcases Prod.mk.inj hit23 with ⟨rfl,rfl⟩
    exact .enter (-1,-1) (-1,1) (by decide) (by decide) (by simp [Apart];omega) (by decide)
  by_cases hit24 : (qx,qy)=(2,2)
  · rcases Prod.mk.inj hit24 with ⟨rfl,rfl⟩
    exact .enter (-1,0) (-1,1) (by decide) (by decide) (by simp [Apart];omega) (by decide)
  rcases small with ⟨a,b,c,d⟩
  interval_cases qx <;> interval_cases qy <;> simp_all

private def grid : List Pt :=
  [-2,-1,0,1,2].flatMap fun (x : ℤ) => [-2,-1,0,1,2].map fun (y : ℤ) => (x,y)
private theorem gridMem {p : Pt} (h : -2 ≤ p.1 ∧ p.1 ≤ 2 ∧ -2 ≤ p.2 ∧ p.2 ≤ 2) : p∈grid := by
  rcases p with ⟨x,y⟩
  apply List.mem_flatMap.mpr
  refine ⟨x,by simp;dsimp at h;omega,List.mem_map.mpr ⟨y,by simp;dsimp at h;omega,rfl⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallCheck : grid.all (fun q => grid.all (fun w =>
    !(decide (q≠(0,0) ∧ Apart w (0,0))) || test 2 q w))=true := by decide +kernel

theorem localEscape (q w : Pt) (ne : q≠(0,0)) (hw : Apart w (0,0)) : Plan 2 q w := by
  obtain ⟨x,y⟩:=q
  by_cases f : x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y
  · exact farQueen x y w hw f
  by_cases g : w.1 ≤ -3 ∨ 3 ≤ w.1 ∨ w.2 ≤ -3 ∨ 3 ≤ w.2
  · exact farKing x y w g (by omega) ne
  have a:=List.all_eq_true.mp smallCheck (x,y) (gridMem (by dsimp;omega))
  have b:=List.all_eq_true.mp a w (gridMem (by omega))
  exact testSound _ _ _ (by simpa [ne,hw] using b)
end OMA.S_oeis_a225551.RefugeBridge.ContactRefuge


-- Source: contact-refuge/KingClock.lean
namespace OMA.S_oeis_a225551.RefugeBridge.ContactRefuge
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def Edge (n : ℕ) (m : ℤ) (b : Pt) := m ≤ b.1 ∧ b.1+m<n ∧ m ≤ b.2 ∧ b.2+m<n
def InCell (i j : ℤ) (b : Pt) := i ≤ b.1 ∧ b.1 ≤ i+1 ∧ j ≤ b.2 ∧ b.2 ≤ j+1
def Box (n : ℕ) (m : ℤ) (q b : Pt) := ∃ i j, InCell i j b ∧
    ∀ s, InCell i j s → Edge n m s ∧ Free q s

/-- Black can keep the stated depth for r future white king moves as long as the queen stays fixed. -/
def Hold (n : ℕ) (m : ℤ) (q : Pt) : ℕ → Pt → Pt → Prop
  | 0,_,b => Edge n m b
  | r+1,w,b => Edge n m b ∧ ∀ u, KAdj w u → u≠q → Apart u b →
      ∃ f, BMove n u q b f ∧ (f=q ∨ Hold n m q r u f)

private theorem stepOf {s : Pt} (mem : s∈moves) :
    (-1 ≤ s.1 ∧ s.1 ≤ 1) ∧ (-1 ≤ s.2 ∧ s.2 ≤ 1) ∧ (s.1≠0 ∨ s.2≠0) := by
  simp [moves] at mem
  rcases mem with h|h|h|h|h|h|h|h <;> rw [h] <;> decide

private theorem mkReply {n : ℕ} {w q b f : Pt} (on : OnBoard n f) (adj : KAdj b f)
    (far : Apart w f) (safe : f=q ∨ Free q f) : BMove n w q b f := by
  refine ⟨on,adj,?_,?_,?_⟩
  · rintro rfl;unfold Apart at far;omega
  · unfold Apart at far;simp [KAdj,abs_le];omega
  · rcases safe with h|h
    · exact Or.inl h
    · exact Or.inr (centre_not_attacked (by simp [DefenseLine,Free] at *;tauto))

private theorem pick {i j : ℤ} {b w : Pt} (inside : InCell i j b) (gap : Apart w b) :
    ∃ s, InCell i j s ∧ KAdj b s ∧ Apart w s := by
  unfold InCell at inside
  by_cases out : w.1 < i ∨ i+1 < w.1
  · refine ⟨(if w.1 < i then i+1 else i,2*j+1-b.2),?_⟩
    split <;> simp [InCell,KAdj,abs_le,Prod.ext_iff,Apart] <;> omega
  · refine ⟨(2*i+1-b.1,if w.2 < j then j+1 else j),?_⟩
    unfold Apart at gap
    split <;> simp [InCell,KAdj,abs_le,Prod.ext_iff,Apart] <;> omega

private theorem boxHold {n : ℕ} {m : ℤ} (nonneg : 0 ≤ m) (r : ℕ) {w q b : Pt}
    (p : Box n m q b) : Hold n m q r w b := by
  induction r generalizing w b with
  | zero => obtain ⟨i,j,s,good⟩:=p;exact (good b s).1
  | succ r ih =>
    obtain ⟨i,j,s,good⟩:=p
    refine ⟨(good b s).1,?_⟩
    intro u _ _ far
    obtain ⟨f,atF,adj,sep⟩:=pick s far
    have ⟨edge,free⟩:=good f atF
    exact ⟨f,mkReply (by unfold Edge at edge;unfold OnBoard;omega) adj sep (Or.inr free),
      Or.inr (ih ⟨i,j,atF,good⟩)⟩

private theorem placeBox {n : ℕ} {m k : ℤ} {b q s d : Pt}
    (deep : Edge n (m+k+2) b) (pos : 0 ≤ k) (hs : s∈moves) (hd : d∈signs) (clean : Clean q s d) :
    Box n m (plus b q) (plus b s) := by
  let a:=plus b s
  let i:=min a.1 (a.1+d.1)
  let j:=min a.2 (a.2+d.2)
  have inc:=stepOf hs
  have sign : (d.1= -1 ∨ d.1=1) ∧ (d.2= -1 ∨ d.2=1) := by
    simp [signs] at hd;rcases hd with h|h|h|h <;> rw [h] <;> decide
  refine ⟨i,j,by dsimp [i,j,a,InCell,plus];omega,?_⟩
  intro p inside
  have xx : p.1=b.1+s.1 ∨ p.1=b.1+s.1+d.1 := by dsimp [InCell,i,j,a,plus] at inside;omega
  have yy : p.2=b.2+s.2 ∨ p.2=b.2+s.2+d.2 := by dsimp [InCell,i,j,a,plus] at inside;omega
  exact ⟨by unfold Edge at *;omega,by simp [Clean,Free,plus] at *;omega⟩

private theorem shiftAdj (b : Pt) {s : Pt} (h : s∈moves) : KAdj b (plus b s) := by
  have st:=stepOf h;simp [KAdj,plus,Prod.ext_iff,abs_le];omega
private theorem shiftFar (b : Pt) {w s : Pt} (h : Apart w s) : Apart (plus b w) (plus b s) := by
  simp [Apart,plus] at *;omega
private theorem shiftFree (b : Pt) {q s : Pt} (h : Free q s) : Free (plus b q) (plus b s) := by
  simp [Free,plus] at *;omega
private theorem shiftBoard {n : ℕ} {b s : Pt} {d : ℤ} (h : s∈moves) (hd : 1 ≤ d) (edge : Edge n d b) :
    OnBoard n (plus b s) := by
  have st:=stepOf h;simp [OnBoard,Edge,plus] at *;omega

set_option maxHeartbeats 1500000 in
private theorem planReply {k : ℕ} {q w : Pt} (p : Plan k q w) : ∀ {n : ℕ} (m : ℤ) (b : Pt) (r : ℕ),
    0 ≤ m → Edge n (m+(k:ℤ)+2) b →
    ∃ f, BMove n (plus b w) (plus b q) b f ∧ (f=plus b q ∨ Hold n m (plus b q) r (plus b w) f) := by
  induction p with
  | @take k q w a z =>
    intro n m b r nonneg edge
    have st:=stepOf a
    refine ⟨plus b q,mkReply (shiftBoard a (by omega) edge) (shiftAdj b a) (shiftFar b z) (Or.inl rfl),Or.inl rfl⟩
  | @enter k q w s d hs hd z clean =>
    intro n m b r nonneg edge
    have st:=stepOf hs
    have live:=placeBox edge (by omega) hs hd clean
    refine ⟨plus b s,mkReply (shiftBoard hs (by omega) edge) (shiftAdj b hs) (shiftFar b z) ?_,Or.inr (boxHold nonneg r live)⟩
    exact Or.inr (shiftFree b clean.1)
  | @wait k q w s hs z free next ih =>
    intro n m b r nonneg edge
    have st:=stepOf hs
    have eb : Edge n (m+(k:ℤ)+2) (plus b s) := by simp [Edge,plus] at *;omega
    have keep : Edge n m (plus b s) := by unfold Edge at *;omega
    refine ⟨plus b s,mkReply (shiftBoard hs (by omega) edge) (shiftAdj b hs) (shiftFar b z) (Or.inr (shiftFree b free)),Or.inr ?_⟩
    cases r with
    | zero => exact keep
    | succ r =>
      refine ⟨keep,?_⟩
      intro u adj neq gap
      let e:=sub u (plus b w)
      have mem : e∈moves := by
        simp [moves,e,sub,plus,Prod.ext_iff,KAdj,abs_le] at adj ⊢;omega
      have different : plus w e≠q := by simp [e,plus,sub,Prod.ext_iff] at neq ⊢;omega
      have sep : Apart (plus w e) s := by simp [e,plus,sub,Apart] at gap ⊢;omega
      have res:=ih e mem different sep m (plus b s) r nonneg eb
      have ew : plus (plus b s) (sub (plus w e) s)=u := by simp [e,plus,sub,Prod.ext_iff];omega
      have eq : plus (plus b s) (sub q s)=plus b q := by simp [plus,sub,Prod.ext_iff] <;> omega
      simpa only [ew,eq] using res

private theorem resetHold {n : ℕ} {m : ℤ} {w q b : Pt} (r : ℕ) (nonneg : 0 ≤ m)
    (deep : Edge n (m+4) b) (ne : q≠b) (gap : Apart w b) :
    ∃ f, BMove n w q b f ∧ (f=q ∨ Hold n m q r w f) := by
  have p:=localEscape (sub q b) (sub w b) (by simp [sub,Prod.ext_iff] at *;omega)
    (by simp [sub,Apart] at *;omega)
  have res:=planReply p (n:=n) m b r nonneg (by unfold Edge at *;omega)
  simpa [plus,sub] using res

private theorem kingSeparation {w b : Pt} (ne : w≠b) (sep : ¬KAdj w b) : Apart w b := by
  simp [KAdj,abs_le,Prod.ext_iff,Apart] at *;omega

private theorem reach {n : ℕ} (hn : 5 ≤ n) {w q b : Pt} {k : ℕ} {e m : ℤ}
    (nonneg : 0 ≤ m) (hw : Edge n e w) (hb : OnBoard n b) (hq : OnBoard n q)
    (apart : Apart w b) (safe : ¬Attacked w q b) (held : Hold n m q k w b)
    (win : Win n k w q b) : 4*e+m-7 ≤ 4*(k:ℤ) := by
  induction k generalizing e m w q b with
  | zero => exact win.elim
  | succ k ih =>
    by_cases shallow : m ≤ 3
    · have face:=LayerDominance.sharpFace hn hb (by rintro rfl;unfold Apart at apart;omega)
        (by simp [Apart,KAdj,abs_le] at *;omega) hq safe win
      unfold Edge at hw;omega
    obtain ⟨base,stay⟩:=held
    obtain ⟨u,v,move,_,all⟩:=win
    rcases move with ⟨eq,_,walk,ne,no,sep⟩|⟨eq,on,ne,other,_⟩
    · subst v
      obtain ⟨f,bm,p⟩:=stay u walk ne (kingSeparation no sep)
      have ⟨miss,tail⟩:=all f bm
      have gap:=kingSeparation (Ne.symm bm.2.2.1) (fun h=>bm.2.2.2.1 (centre_king_symm h))
      have inc := walk
      simp only [KAdj,abs_le] at inc
      have lower:=ih (e:=e-1) (m:=m) nonneg (by unfold Edge at *;omega) bm.1 hq gap
        (bm.2.2.2.2.resolve_left miss) (p.resolve_left miss) tail
      omega
    · subst u
      obtain ⟨f,bm,p⟩:=resetHold k (m:=m-4) (by omega) (by simpa using base) other apart
      have ⟨miss,tail⟩:=all f bm
      have gap:=kingSeparation (Ne.symm bm.2.2.1) (fun h=>bm.2.2.2.1 (centre_king_symm h))
      have lower:=ih (e:=e) (m:=m-4) (by omega) hw bm.1 on gap
        (bm.2.2.2.2.resolve_left miss) (p.resolve_left miss) tail
      omega

theorem interiorClock {n k : ℕ} (hn : 5 ≤ n) {w q b : Pt} {e g : ℤ}
    (hw : Edge n e w) (hg : Edge n g b) (hb : OnBoard n b) (hq : OnBoard n q)
    (qb : q≠b) (apart : Apart w b) (safe : ¬Attacked w q b) (win : Win n k w q b) :
    4*e+g-11 ≤ 4*(k:ℤ) := by
  by_cases shallow : g ≤ 3
  · have face:=LayerDominance.sharpFace hn hb (by rintro rfl;unfold Apart at apart;omega)
      (by simp [Apart,KAdj,abs_le] at *;omega) hq safe win
    unfold Edge at hw;omega
  have pos : 0 ≤ g-4 := by omega
  have fresh : Hold n (g-4) q k w b := by
    have base : Edge n (g-4) b := by unfold Edge at *;omega
    cases k with
    | zero => exact base
    | succ k =>
      refine ⟨base,?_⟩
      intro u _ _ far
      exact resetHold k pos (by simpa using hg) qb far
  have lower:=reach hn pos hw hb hq apart safe fresh win
  omega
end OMA.S_oeis_a225551.RefugeBridge.ContactRefuge


-- Source: contact-refuge/ContactResult.lean
namespace OMA.S_oeis_a225551.RefugeBridge.ContactRefuge
open BoundaryStrip (Meeting Avoid High)
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-- At an actual contact charge all the white moves on this same branch.
j is an upper bound on each white king coordinate (the number of king moves
from a1 suffices). z is the number of queen moves that funded the refuge. -/
theorem meetingCost {n r : ℕ} {t j z : ℤ} {w q b : Pt} (br : (n:ℤ)=2*t) (big : 5 ≤ t)
    (wk : w.1 ≤ j ∧ w.2 ≤ j) (onB : OnBoard n b) (onQ : OnBoard n q)
    (qb : q≠b) (apart : Apart w b) (safe : ¬Attacked w q b)
    (met : Meeting n t z w q b) (win : Win n r w q b) :
    9*t+3*z-32 ≤ 4*(j+z+(r:ℤ)) := by
  obtain ⟨_,sum,v,_,_,_,_,bscore,_,cap,_⟩:=met
  unfold BoundaryStrip.Cap at cap
  have lower:=interiorClock (e:=2*t-5-j) (g:=t-z-1) (by omega) (w:=w) (q:=q) (b:=b)
    (by unfold Edge;omega) (by unfold Edge;omega) onB onQ qb apart safe win
  omega

private theorem avoidsIfShort {n : ℕ} {t : ℤ} (br : (n:ℤ)=2*t) (big : 5 ≤ t)
    (r : ℕ) (j z : ℤ) (w q b : Pt) (wBound : w.1 ≤ j ∧ w.2 ≤ j)
    (count : 0 ≤ z) (short : 4*(j+z+(r:ℤ))<9*t-32)
    (onB : OnBoard n b) (onQ : OnBoard n q) (qb : q≠b) (gap : Apart w b)
    (safe : ¬Attacked w q b) (win : Win n r w q b) : Avoid n t r z w q b := by
  induction r generalizing j z w q b with
  | zero => exact win
  | succ r ih =>
    rw [Avoid]
    split
    · exact win
    have never : ¬Meeting n t z w q b := by
      intro met
      have lo:=meetingCost br big wBound onB onQ qb gap safe met win
      omega
    obtain ⟨u,v,move,live,all⟩:=win
    refine ⟨never,u,v,move,live,?_⟩
    intro f bm
    have ⟨miss,tail⟩:=all f bm
    have nextGap : Apart u f := by
      have nw:=bm.2.2.1;have sep:=bm.2.2.2.1
      simp [KAdj,abs_le,Prod.ext_iff,Apart] at *;omega
    have safe':=bm.2.2.2.2.resolve_left miss
    refine ⟨miss,?_⟩
    rcases move with ⟨same,_,⟨walk,dx,dy⟩,_⟩|⟨same,on,_,_,_⟩
    · subst v
      rw [if_neg (Ne.symm walk)]
      simp only [abs_le] at dx dy
      exact ih (j+1) z u q f (by omega) count (by omega) bm.1 onQ (Ne.symm miss) nextGap safe' tail
    · subst u
      rw [if_pos rfl]
      exact ih j (z+1) w v f wBound (by omega) (by omega) bm.1 on (Ne.symm miss) nextGap safe' tail

theorem diagonalLower (t k : ℕ) (big : 5 ≤ t)
    (win : Win (2*t) k (0,0) (1,0) ((t:ℤ),(t:ℤ))) :
    9*(t:ℤ)-32 ≤ 4*(k:ℤ) := by
  by_contra short
  have policy:=avoidsIfShort (n:=2*t) (t:=(t:ℤ)) (by omega) (by omega) k 0 0
    (0,0) (1,0) ((t:ℤ),(t:ℤ)) (by decide) (by decide) (by omega)
    (by simp [OnBoard];omega) (by simp [OnBoard];omega) (by simp [Prod.ext_iff];omega)
    (by simp [Apart];omega) (centre_not_attacked (by simp [DefenseLine];omega)) win
  have prior:=BoundaryStrip.contactOrCost t k big policy
  omega
end OMA.S_oeis_a225551.RefugeBridge.ContactRefuge

