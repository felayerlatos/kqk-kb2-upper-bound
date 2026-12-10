import Round10Seam1New
import Round10Seam2
import SixReplyOriginal

namespace OMA.S_oeis_a225551.Round10SurgicalMarch
open KnightRun Shared SolLower45 SolUpper94 Round10Seam1New Round10Seam2 WindowsSol
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000

/-- Exact SW box invariant matching `SolUpper100.sw100`. -/
def swBox (n : ℕ) (u v x y : ℤ) : Prop :=
  OnBoard n (x,y) ∧ x < u ∧ y < v ∧ x - y ≠ u - v

/-- Exact king file tracker matching `SolUpper100.pressFile100`. -/
def pressFile (i x : ℤ) : ℤ :=
  max (i - 1) (min (i + 1) x)

/-- Exact residual four seams from `SixthPlusRoot.localRemainingFour`. -/
def localRemainingFour (h c j : ℤ) : Prop :=
  (h = 1 ∧ c = 5 ∧ j = -1) ∨
  (h = 1 ∧ c = 5 ∧ j = 1) ∨
  (h = 2 ∧ c = 5 ∧ j = -1) ∨
  (h = 2 ∧ c = 5 ∧ j = 1)

/-- All `wideFiveTail75` states EXCEPT the 4 old seams (`localRemainingFour`).
Every state satisfying this predicate is already proved at original clock `2*t-5`
by `SixthWideScope.wideFiveTailIfFinite75` + `SixthPlusRoot.provedSubset`. -/
def wideFiveNonLocal75 (t : ℕ) : Prop :=
  ∀ i x y : ℤ, OnBoard (2*t-1) (i, (t:ℤ)-1) →
    min ((t:ℤ)-1) (x-1) ≤ i → i ≤ x+1 → i ≤ (t:ℤ)-1 →
    swBox (2*t-1) ((t:ℤ)+3) ((t:ℤ)-2) x y →
    ¬ localRemainingFour ((t:ℤ)-2-y) ((t:ℤ)+3-x) (i-x) →
    Win (2*t-1) (2*t-5) (i, (t:ℤ)-1) ((t:ℤ)+3, (t:ℤ)-2) (x, y)

private theorem flipYWin {n k : ℕ} {w q b : P45}
    (h : Win n k w q b) :
    Win n k (w.1, (n:ℤ)-1-w.2) (q.1, (n:ℤ)-1-q.2) (b.1, (n:ℤ)-1-b.2) := by
  have r := swapWin (DeepArrival.FileMirror.rotateWin (swapWin h))
  convert r using 1 <;> (try simp [DeepArrival.FileMirror.rot, Prod.swap, Prod.ext_iff]) <;> omega

/-- All 5 non-`wideFiveNonLocal75` seam positions proved unconditionally at exact
original clock `2*t-5` for all odd `n = 2*t-1 ≥ 75` (`38 ≤ t`), in `SixthWider` coordinates. -/
theorem seam1_orig {t : ℕ} (T : 38 ≤ t) :
    Win (2*t-1) (2*t-5) ((t:ℤ)-3, (t:ℤ)-1) ((t:ℤ)+3, (t:ℤ)-2) ((t:ℤ)-2, (t:ℤ)-3) := by
  have h := flipYWin (seam1_policy_orig T)
  convert h using 1 <;> (try simp [Prod.ext_iff]) <;> omega

theorem seam2_orig {t : ℕ} (T : 38 ≤ t) :
    Win (2*t-1) (2*t-5) ((t:ℤ)-3, (t:ℤ)-1) ((t:ℤ)+3, (t:ℤ)-2) ((t:ℤ)-2, (t:ℤ)-4) := by
  have h := flipYWin (seam2_policy_orig T)
  convert h using 1 <;> (try simp [Prod.ext_iff]) <;> omega

theorem new_h1_orig {t : ℕ} (T : 38 ≤ t) :
    Win (2*t-1) (2*t-5) ((t:ℤ)-2, (t:ℤ)-1) ((t:ℤ)+3, (t:ℤ)-2) ((t:ℤ), (t:ℤ)-3) := by
  have h := flipYWin (new_h1_policy_orig T)
  convert h using 1 <;> (try simp [Prod.ext_iff]) <;> omega

theorem new_h2_orig {t : ℕ} (T : 38 ≤ t) :
    Win (2*t-1) (2*t-5) ((t:ℤ)-2, (t:ℤ)-1) ((t:ℤ)+3, (t:ℤ)-2) ((t:ℤ), (t:ℤ)-4) := by
  have h := flipYWin (new_h2_policy_orig T)
  convert h using 1 <;> (try simp [Prod.ext_iff]) <;> omega

theorem new_h4_orig {t : ℕ} (T : 38 ≤ t) :
    Win (2*t-1) (2*t-5) ((t:ℤ)-2, (t:ℤ)-1) ((t:ℤ)+3, (t:ℤ)-2) ((t:ℤ), (t:ℤ)-6) := by
  have h := flipYWin (new_h4_policy_orig T)
  convert h using 1 <;> (try simp [Prod.ext_iff]) <;> omega

private theorem reachLine {f : P45 → Prop} {q z : P45} (h : Reach f q z) :
    q.1 = z.1 ∨ q.2 = z.2 ∨ q.1 - z.1 = q.2 - z.2 ∨ q.1 - z.1 = z.2 - q.2 := by
  obtain ⟨d, hd, k, _, e, _⟩ := h
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Prod.ext_iff] at e <;> omega

private theorem swAttacked {i h u v f g : ℤ} (above : v < h)
    (fx : f ≤ u) (fy : g ≤ v) (ne : (f, g) ≠ (u, v))
    (ray : f = u ∨ g = v ∨ f - g = u - v) :
    Attacked (i, h) (u, v) (f, g) := by
  rcases ray with rfl | rfl | diag
  · refine ⟨(0, -1), by decide, (v - g).toNat, by simp [Prod.ext_iff] at ne; omega, ?_, ?_⟩
    · simp [Prod.ext_iff] at ne ⊢; omega
    · intro j _ _ blk; simp [Prod.ext_iff] at blk; omega
  · refine ⟨(-1, 0), by decide, (u - f).toNat, by simp [Prod.ext_iff] at ne; omega, ?_, ?_⟩
    · simp [Prod.ext_iff] at ne ⊢; omega
    · intro j _ _ blk; simp [Prod.ext_iff] at blk; omega
  · refine ⟨(-1, -1), by decide, (u - f).toNat, by simp [Prod.ext_iff] at ne; omega, ?_, ?_⟩
    · simp [Prod.ext_iff] at ne ⊢; omega
    · intro j _ _ blk; simp [Prod.ext_iff] at blk; omega

private theorem swReplies {n : ℕ} {i h u v x y f g : ℤ} (above : v < h)
    (band : swBox n u v x y) :
    BMove n (i, h) (u, v) (x, y) (f, g) ↔ KAdj (x, y) (f, g) ∧ swBox n u v f g := by
  constructor
  · rintro ⟨on, adj, neq, _, safe⟩
    have hbox : f ≤ u ∧ g ≤ v ∧ (f, g) ≠ (u, v) := by
      simp [swBox, KAdj, abs_le, Prod.ext_iff] at band adj neq ⊢; omega
    have notRay : ¬ (f = u ∨ g = v ∨ f - g = u - v) := by
      intro ray
      exact (safe.resolve_left hbox.2.2) (swAttacked above hbox.1 hbox.2.1 hbox.2.2 ray)
    exact ⟨adj, ⟨on, by omega, by omega, by omega⟩⟩
  · rintro ⟨adj, c⟩
    refine ⟨c.1, adj, ?_, ?_, Or.inr ?_⟩
    · simp [swBox, KAdj, abs_le, Prod.ext_iff] at band adj c ⊢; omega
    · simp [swBox, KAdj, abs_le, Prod.ext_iff] at band adj c ⊢; omega
    · intro att
      have rl := reachLine att
      simp [swBox] at c
      omega

private theorem swLive {n : ℕ} {u v x y : ℤ}
    (sz : 3 ≤ u ∧ 3 ≤ v ∧ u < (n:ℤ) ∧ v < (n:ℤ)) (band : swBox n u v x y) :
    ∃ f g, KAdj (x, y) (f, g) ∧ swBox n u v f g := by
  simp [swBox, OnBoard, KAdj, abs_le, Prod.ext_iff] at band ⊢
  by_cases nw : x + 1 < u ∧ y + 1 < v
  · exact ⟨x+1, y+1, by omega⟩
  by_cases se : 0 < x ∧ 0 < y
  · exact ⟨x-1, y-1, by omega⟩
  by_cases col : x = 0
  · exact ⟨x+1, y, by omega⟩
  · exact ⟨x-1, y, by omega⟩

private theorem pressCatch {i x c f : ℤ} (step : |x - f| ≤ 1)
    (lo : min c (x - 1) ≤ i) (hi : i ≤ x + 1) :
    min (c + 1) (f - 1) ≤ pressFile i x ∧ pressFile i x ≤ f + 1 := by
  simp [pressFile, min_def, max_def, abs_le] at lo step ⊢
  repeat split
  all_goals omega

private theorem pressGeOfEq {i x m : ℤ} (h : pressFile i x = m) (hi : i ≤ m - 1) : m ≤ x := by
  simp [pressFile, min_def, max_def] at h
  repeat split at h
  all_goals omega

/-- **THE SURGICAL 1-LINE MARCH STEP AT `m = 1` (`y_W = t → t-1`)**:
When `x = t-1` and `(t-2) - y ≤ 3`, step White's King to `((t:ℤ)-2, (t:ℤ)-1)` instead of
`pressFile i x = t-1`. This completely eliminates `Seam3` and `Seam4` by pure `omega`,
while every resulting state is either in `wideFiveNonLocal75 t` or one of our 5
unconditionally proved original-clock theorems (`seam1_orig`, `seam2_orig`, `new_h1_orig`,
`new_h2_orig`, `new_h4_orig`)! -/
theorem surgicalStepAtOne {t : ℕ} (T : 38 ≤ t) (nonLocal : wideFiveNonLocal75 t)
    {i x y : ℤ}
    (wo : OnBoard (2*t-1) (i, (t:ℤ)))
    (lo : min ((t:ℤ)-2) (x-1) ≤ i) (hi : i ≤ x + 1)
    (cap : i + 1 ≤ (t:ℤ)-1)
    (band : swBox (2*t-1) ((t:ℤ)+3) ((t:ℤ)-2) x y) :
    Win (2*t-1) (2*t-4) (i, (t:ℤ)) ((t:ℤ)+3, (t:ℤ)-2) (x, y) := by
  have wall : 3 ≤ (t:ℤ)+3 ∧ 3 ≤ (t:ℤ)-2 ∧ (t:ℤ)+3 < ((2*t-1:ℕ):ℤ) ∧ (t:ℤ)-2 < ((2*t-1:ℕ):ℤ) := by omega
  obtain ⟨f0, g0, adj0, ok0⟩ := swLive wall band
  rw [show 2*t-4 = (2*t-5)+1 by omega]
  by_cases trig : x = (t:ℤ)-1 ∧ (t:ℤ)-2 - y ≤ 3
  · -- Surgical move: K -> (t-2, t-1) (here i = t-2!)
    have iEq : i = (t:ℤ)-2 := by
      simp [min_def] at lo
      split at lo <;> omega
    have wm : WMove (2*t-1) (i, (t:ℤ)) ((t:ℤ)+3, (t:ℤ)-2) (x, y) ((t:ℤ)-2, (t:ℤ)-1) ((t:ℤ)+3, (t:ℤ)-2) := by
      left
      simp [OnBoard, KAdj, abs_le, Prod.ext_iff, swBox] at wo band ⊢
      omega
    refine ⟨((t:ℤ)-2, (t:ℤ)-1), ((t:ℤ)+3, (t:ℤ)-2), wm,
      Or.inr ⟨(f0, g0), (swReplies (by omega) band).2 ⟨adj0, ok0⟩⟩, ?_⟩
    rintro ⟨F, G⟩ m
    obtain ⟨close, nb⟩ := (swReplies (by omega) band).1 m
    refine ⟨by intro e; simp [Prod.ext_iff] at e; simp [swBox] at nb; omega, ?_⟩
    have fRange : F = (t:ℤ)-2 ∨ F = (t:ℤ)-1 ∨ F = (t:ℤ) := by
      simp [KAdj, abs_le] at close; omega
    rcases fRange with rfl | rfl | rfl
    · exact nonLocal ((t:ℤ)-2) ((t:ℤ)-2) G (by simp [OnBoard]; omega)
        (by simp [min_def] <;> omega) (by omega) (by omega) nb
        (by unfold localRemainingFour; omega)
    · exact nonLocal ((t:ℤ)-2) ((t:ℤ)-1) G (by simp [OnBoard]; omega)
        (by simp [min_def] <;> omega) (by omega) (by omega) nb
        (by unfold localRemainingFour; omega)
    · -- F = t: G must satisfy h = (t-2)-G ∈ {1, 2, 4} (h=3 blocked by diagonal c≠h!)
      have gRange : G = (t:ℤ)-3 ∨ G = (t:ℤ)-4 ∨ G = (t:ℤ)-6 := by
        simp [swBox, KAdj, abs_le] at nb close band; omega
      rcases gRange with rfl | rfl | rfl
      · exact new_h1_orig T
      · exact new_h2_orig T
      · exact new_h4_orig T
  · -- Standard pressFile move: K -> (pressFile i x, t-1)
    let j : ℤ := pressFile i x
    have step : |i - j| ≤ 1 ∧ min i x ≤ j ∧ j ≤ max i x := by
      simp [j, pressFile, min_def, max_def]
      repeat split
      all_goals (simp [abs_le]; omega)
    have jw : OnBoard (2*t-1) (j, (t:ℤ)-1) := by
      simp [OnBoard, swBox, min_def, max_def] at wo band step ⊢; omega
    have wm : WMove (2*t-1) (i, (t:ℤ)) ((t:ℤ)+3, (t:ℤ)-2) (x, y) (j, (t:ℤ)-1) ((t:ℤ)+3, (t:ℤ)-2) := by
      left
      simp [OnBoard, KAdj, abs_le, Prod.ext_iff, swBox] at wo band step jw ⊢; omega
    refine ⟨(j, (t:ℤ)-1), ((t:ℤ)+3, (t:ℤ)-2), wm,
      Or.inr ⟨(f0, g0), (swReplies (by omega) band).2 ⟨adj0, ok0⟩⟩, ?_⟩
    rintro ⟨F, G⟩ m
    obtain ⟨close, nb⟩ := (swReplies (by omega) band).1 m
    refine ⟨by intro e; simp [Prod.ext_iff] at e; simp [swBox] at nb; omega, ?_⟩
    have xStep : |x - F| ≤ 1 := by simp [KAdj, abs_le] at close ⊢; omega
    have track := pressCatch (c:=(t:ℤ)-2) (f:=F) xStep lo hi
    have rule : (t:ℤ)-2 + 1 = (t:ℤ)-1 := by omega
    rw [rule] at track
    have jCap : j ≤ (t:ℤ)-1 := by
      have sides := abs_le.mp step.1
      omega
    by_cases loc : localRemainingFour ((t:ℤ)-2 - G) ((t:ℤ)+3 - F) (j - F)
    · unfold localRemainingFour at loc
      rcases loc with ⟨h1, c5, jm1⟩ | ⟨h1, c5, jp1⟩ | ⟨h2, c5, jm1⟩ | ⟨h2, c5, jp1⟩
      · -- Seam1!
        convert seam1_orig T using 1 <;> (try simp [Prod.ext_iff]) <;> omega
      · -- Seam3: IMPOSSIBLE by ¬trig!
        exfalso
        have jEq : pressFile i x = (t:ℤ)-1 := by dsimp [j] at jp1; omega
        have xGe : (t:ℤ)-1 ≤ x := pressGeOfEq jEq (by omega)
        simp [KAdj, abs_le] at close
        exact trig ⟨by omega, by omega⟩
      · -- Seam2!
        convert seam2_orig T using 1 <;> (try simp [Prod.ext_iff]) <;> omega
      · -- Seam4: IMPOSSIBLE by ¬trig!
        exfalso
        have jEq : pressFile i x = (t:ℤ)-1 := by dsimp [j] at jp1; omega
        have xGe : (t:ℤ)-1 ≤ x := pressGeOfEq jEq (by omega)
        simp [KAdj, abs_le] at close
        exact trig ⟨by omega, by omega⟩
    · exact nonLocal j F G jw track.1 track.2 jCap nb loc

/-- Full surgical march induction for `L + 1` steps down to `y_W = t-1` (`m = 0`),
at exact original clock `2*t - 4 + L`, with ZERO `localRemainingFour` obligations! -/
theorem surgicalFollowExactWide {t : ℕ} (T : 38 ≤ t) (nonLocal : wideFiveNonLocal75 t)
    (L : ℕ) :
    ∀ {i x y : ℤ}, OnBoard (2*t-1) (i, (t:ℤ)+(L:ℤ)) →
      min ((t:ℤ)-2-(L:ℤ)) (x-1) ≤ i → i ≤ x + 1 →
      i + (L:ℤ) + 1 ≤ (t:ℤ)-1 →
      swBox (2*t-1) ((t:ℤ)+3) ((t:ℤ)-2) x y →
      Win (2*t-1) (2*t - 4 + L) (i, (t:ℤ)+(L:ℤ)) ((t:ℤ)+3, (t:ℤ)-2) (x, y) := by
  induction L with
  | zero =>
    intro i x y wo lo hi cap band
    simp only [Nat.cast_zero, add_zero, sub_zero] at wo lo cap ⊢
    exact surgicalStepAtOne T nonLocal wo lo hi cap band
  | succ k ih =>
    intro i x y wo lo hi cap band
    let j : ℤ := pressFile i x
    have step : |i - j| ≤ 1 ∧ min i x ≤ j ∧ j ≤ max i x := by
      simp [j, pressFile, min_def, max_def]
      repeat split
      all_goals (simp [abs_le]; omega)
    have jw : OnBoard (2*t-1) (j, (t:ℤ)+(k:ℤ)) := by
      simp [OnBoard, swBox, min_def, max_def] at wo band step ⊢; omega
    have wm : WMove (2*t-1) (i, (t:ℤ)+((k+1:ℕ):ℤ)) ((t:ℤ)+3, (t:ℤ)-2) (x, y)
        (j, (t:ℤ)+(k:ℤ)) ((t:ℤ)+3, (t:ℤ)-2) := by
      left
      simp [OnBoard, KAdj, abs_le, Prod.ext_iff, swBox] at wo band step jw ⊢; omega
    have wall : 3 ≤ (t:ℤ)+3 ∧ 3 ≤ (t:ℤ)-2 ∧ (t:ℤ)+3 < ((2*t-1:ℕ):ℤ) ∧ (t:ℤ)-2 < ((2*t-1:ℕ):ℤ) := by omega
    obtain ⟨f0, g0, adj0, ok0⟩ := swLive wall band
    rw [show 2*t - 4 + (k + 1) = (2*t - 4 + k) + 1 by omega]
    refine ⟨(j, (t:ℤ)+(k:ℤ)), ((t:ℤ)+3, (t:ℤ)-2), wm,
      Or.inr ⟨(f0, g0), (swReplies (by omega) band).2 ⟨adj0, ok0⟩⟩, ?_⟩
    rintro ⟨F, G⟩ m
    obtain ⟨close, nb⟩ := (swReplies (by omega) band).1 m
    have xStep : |x - F| ≤ 1 := by simp [KAdj, abs_le] at close ⊢; omega
    have track := pressCatch (c:=(t:ℤ)-2-((k+1:ℕ):ℤ)) (f:=F) xStep lo hi
    have rule : (t:ℤ)-2 - ((k+1:ℕ):ℤ) + 1 = (t:ℤ)-2 - (k:ℤ) := by omega
    rw [rule] at track
    have capNext : j + (k:ℤ) + 1 ≤ (t:ℤ)-1 := by
      have sides := abs_le.mp step.1
      omega
    exact ⟨by intro e; simp [Prod.ext_iff] at e; simp [swBox] at nb; omega, ih jw track.1 track.2 capNext nb⟩

/-- **MASTER THEOREM 1 (SIXTH BRANCH INCOMING SEAT AT EXACT ORIGINAL CLOCK `3*t - 7`)**:
For every odd board `n = 2*t - 1 ≥ 75` (`38 ≤ t`), starting from `W=(1,1), Q=(t+3, t)`
and ANY of the 4 legal `seat` replies `b ∈ {(t+1,t+1), (t-1,t+1), (t,t+2), (t-1,t+2)}`,
White wins in **EXACT ORIGINAL CLOCK `3*t - 7`** assuming ONLY `wideFiveNonLocal75 t`. -/
theorem sixthSeatReply_orig {t : ℕ} (T : 38 ≤ t) (nonLocal : wideFiveNonLocal75 t)
    {bx by_ : ℤ} (hB : (bx, by_) = (1, 1) ∨ (bx, by_) = (-1, 1) ∨ (bx, by_) = (0, 2) ∨ (bx, by_) = (-1, 2)) :
    Win (2*t-1) (3*t-7) (1, 1) ((t:ℤ)+3, (t:ℤ)) ((t:ℤ)+bx, (t:ℤ)+by_) := by
  have h0 := surgicalFollowExactWide T nonLocal (t - 3) (i := 1) (x := (t:ℤ)+bx) (y := (t:ℤ)-2-by_)
    (by simp [OnBoard]; omega)
    (by rcases hB with h|h|h|h <;> simp [Prod.ext_iff] at h <;> simp [min_def] <;> omega)
    (by rcases hB with h|h|h|h <;> simp [Prod.ext_iff] at h <;> omega)
    (by omega)
    (by rcases hB with h|h|h|h <;> simp [Prod.ext_iff] at h <;> simp [swBox, OnBoard] <;> omega)
  have h1 := flipYWin h0
  convert h1 using 1 <;> (try simp [Prod.ext_iff]) <;> omega

/-- **MASTER THEOREM 2 (SIXTH BRANCH SEAT `W=(1,1), Q=(t+3, t+2), B=(t, t+1)` AT `3*t - 6`)**:
Plays `Q(t+3, t)` and closes all 4 legal Black replies via `sixthSeatReply_orig`. -/
theorem sixthSeat_orig {t : ℕ} (T : 38 ≤ t) (nonLocal : wideFiveNonLocal75 t) :
    Win (2*t-1) (3*t-6) (1, 1) ((t:ℤ)+3, (t:ℤ)+2) ((t:ℤ), (t:ℤ)+1) := by
  rw [show 3*t-6 = (3*t-7)+1 by omega]
  have wm : WMove (2*t-1) (1, 1) ((t:ℤ)+3, (t:ℤ)+2) ((t:ℤ), (t:ℤ)+1) (1, 1) ((t:ℤ)+3, (t:ℤ)) := by
    right
    refine ⟨rfl, by simp [OnBoard] <;> omega, by simp [Prod.ext_iff] <;> omega, by simp [Prod.ext_iff] <;> omega,
      (0, -1), by decide, 2, by omega, by simp [Prod.ext_iff] <;> omega, ?_⟩
    intro j jlo jhi blk; simp [Prod.ext_iff] at blk; omega
  have alive : BMove (2*t-1) (1, 1) ((t:ℤ)+3, (t:ℤ)) ((t:ℤ), (t:ℤ)+1) ((t:ℤ)+1, (t:ℤ)+1) := by
    refine ⟨by simp [OnBoard] <;> omega, by simp [KAdj, abs_le] <;> omega, by simp [Prod.ext_iff] <;> omega,
      by simp [KAdj, abs_le] <;> omega, Or.inr ?_⟩
    intro att; have rl := reachLine att; simp at rl <;> omega
  refine ⟨(1, 1), ((t:ℤ)+3, (t:ℤ)), wm, Or.inr ⟨_, alive⟩, ?_⟩
  rintro ⟨fx, fy⟩ bm
  rcases bm with ⟨on, adj, neq, _, safe⟩
  have hfx : fx = (t:ℤ)-1 ∨ fx = (t:ℤ) ∨ fx = (t:ℤ)+1 := by simp [KAdj, abs_le] at adj; omega
  have hfy : fy = (t:ℤ) ∨ fy = (t:ℤ)+1 ∨ fy = (t:ℤ)+2 := by simp [KAdj, abs_le] at adj; omega
  have notQ : (fx, fy) ≠ ((t:ℤ)+3, (t:ℤ)) := by simp [Prod.ext_iff]; omega
  have noAtt := safe.resolve_left notQ
  have notY0 : fy ≠ (t:ℤ) := by
    intro hy
    apply noAtt
    refine ⟨(-1, 0), by decide, ((t:ℤ)+3 - fx).toNat, by omega, by simp [Prod.ext_iff] <;> omega, ?_⟩
    intro j jlo jhi blk; simp [Prod.ext_iff] at blk; omega
  have notDiag : fx + fy ≠ 2*(t:ℤ) + 3 := by
    intro hd
    apply noAtt
    refine ⟨(-1, 1), by decide, ((t:ℤ)+3 - fx).toNat, by omega, by simp [Prod.ext_iff] <;> omega, ?_⟩
    intro j jlo jhi blk; simp [Prod.ext_iff] at blk; omega
  have four : (fx - (t:ℤ), fy - (t:ℤ)) = (1, 1) ∨ (fx - (t:ℤ), fy - (t:ℤ)) = (-1, 1) ∨
      (fx - (t:ℤ), fy - (t:ℤ)) = (0, 2) ∨ (fx - (t:ℤ), fy - (t:ℤ)) = (-1, 2) := by
    rcases hfx with rfl | rfl | rfl <;> rcases hfy with rfl | rfl | rfl <;>
      simp [KAdj, Prod.ext_iff] at adj ⊢ <;> omega
  refine ⟨notQ, ?_⟩
  have w := sixthSeatReply_orig T nonLocal four
  convert w using 1 <;> (try simp [Prod.ext_iff]) <;> omega

/-- **MASTER THEOREM 3 (FULL SIXTH REPLY `B=(t+1, t+1)` AT EXACT ORIGINAL CLOCK `3*t - 5`)**:
Plays `mount` `Q(t+3, t+2)` and closes ALL 3 legal Black replies (`(t,t+1)` via `sixthSeat_orig`,
and `(t,t)`, `(t+2,t)` via the already-proved `lastGoodCentre75` & `lastGoodRight75`!). -/
theorem sixthBranch_orig_clock {t : ℕ} (T : 38 ≤ t)
    (nonLocal : wideFiveNonLocal75 t)
    (goodCentre : Win (2*t-1) (3*t-6) (1, 1) ((t:ℤ)+3, (t:ℤ)+2) ((t:ℤ), (t:ℤ)))
    (goodRight  : Win (2*t-1) (3*t-6) (1, 1) ((t:ℤ)+3, (t:ℤ)+2) ((t:ℤ)+2, (t:ℤ))) :
    Win (rootBoard t) (3*t-5) (1, 1) (1, 0) (rootBlack t (1, 1)) := by
  simp only [rootBoard, rootBlack]
  rw [show 3*t-5 = (3*t-6)+1 by omega]
  have wm : WMove (2*t-1) (1, 1) (1, 0) ((t:ℤ)+1, (t:ℤ)+1) (1, 1) ((t:ℤ)+3, (t:ℤ)+2) := by
    right
    refine ⟨rfl, by simp [OnBoard] <;> omega, by simp [Prod.ext_iff] <;> omega, by simp [Prod.ext_iff] <;> omega,
      (1, 1), by decide, t + 2, by omega, by simp [Prod.ext_iff] <;> omega, ?_⟩
    intro j jlo jhi blk; simp [Prod.ext_iff] at blk; omega
  have alive : BMove (2*t-1) (1, 1) ((t:ℤ)+3, (t:ℤ)+2) ((t:ℤ)+1, (t:ℤ)+1) ((t:ℤ), (t:ℤ)+1) := by
    refine ⟨by simp [OnBoard] <;> omega, by simp [KAdj, abs_le] <;> omega, by simp [Prod.ext_iff] <;> omega,
      by simp [KAdj, abs_le] <;> omega, Or.inr ?_⟩
    intro att; have rl := reachLine att; simp at rl <;> omega
  refine ⟨(1, 1), ((t:ℤ)+3, (t:ℤ)+2), wm, Or.inr ⟨_, alive⟩, ?_⟩
  rintro ⟨fx, fy⟩ bm
  rcases bm with ⟨on, adj, neq, _, safe⟩
  have hfx : fx = (t:ℤ) ∨ fx = (t:ℤ)+1 ∨ fx = (t:ℤ)+2 := by simp [KAdj, abs_le] at adj; omega
  have hfy : fy = (t:ℤ) ∨ fy = (t:ℤ)+1 ∨ fy = (t:ℤ)+2 := by simp [KAdj, abs_le] at adj; omega
  have notQ : (fx, fy) ≠ ((t:ℤ)+3, (t:ℤ)+2) := by simp [Prod.ext_iff]; omega
  have noAtt := safe.resolve_left notQ
  have notY2 : fy ≠ (t:ℤ)+2 := by
    intro hy
    apply noAtt
    refine ⟨(-1, 0), by decide, ((t:ℤ)+3 - fx).toNat, by omega, by simp [Prod.ext_iff] <;> omega, ?_⟩
    intro j jlo jhi blk; simp [Prod.ext_iff] at blk; omega
  have notDiag : fx - fy ≠ 1 := by
    intro hd
    apply noAtt
    refine ⟨(-1, -1), by decide, ((t:ℤ)+3 - fx).toNat, by omega, by simp [Prod.ext_iff] <;> omega, ?_⟩
    intro j jlo jhi blk; simp [Prod.ext_iff] at blk; omega
  have three : (fx, fy) = ((t:ℤ), (t:ℤ)+1) ∨ (fx, fy) = ((t:ℤ), (t:ℤ)) ∨ (fx, fy) = ((t:ℤ)+2, (t:ℤ)) := by
    rcases hfx with rfl | rfl | rfl <;> rcases hfy with rfl | rfl | rfl <;>
      simp [KAdj, Prod.ext_iff] at adj ⊢ <;> omega
  refine ⟨notQ, ?_⟩
  rcases three with h | h | h <;> simp [Prod.ext_iff] at h <;> rcases h with ⟨rfl, rfl⟩
  · exact sixthSeat_orig T nonLocal
  · exact goodCentre
  · exact goodRight

/-- **MASTER THEOREM 4 (ALL SIX REPLIES OF `Kb2` AT EXACT ORIGINAL CLOCK `3*t - 4`)**:
Connects `sixthBranch_orig_clock` directly into `SixReplyOriginal.namedOriginalIfLast`! -/
theorem kb2_all_six_orig_clock {t : ℕ} (T : 38 ≤ t)
    (five : RepliesPaid t originalFive)
    (nonLocal : wideFiveNonLocal75 t)
    (goodCentre : Win (2*t-1) (3*t-6) (1, 1) ((t:ℤ)+3, (t:ℤ)+2) ((t:ℤ), (t:ℤ)))
    (goodRight  : Win (2*t-1) (3*t-6) (1, 1) ((t:ℤ)+3, (t:ℤ)+2) ((t:ℤ)+2, (t:ℤ))) :
    Win (rootBoard t) (3*t-4) (0, 0) (1, 0) ((t:ℤ), (t:ℤ)) :=
  namedOriginalIfLast T five (sixthBranch_orig_clock T nonLocal goodCentre goodRight)

#print axioms seam1_orig
#print axioms seam2_orig
#print axioms new_h1_orig
#print axioms new_h2_orig
#print axioms new_h4_orig
#print axioms surgicalStepAtOne
#print axioms surgicalFollowExactWide
#print axioms sixthSeatReply_orig
#print axioms sixthSeat_orig
#print axioms sixthBranch_orig_clock
#print axioms kb2_all_six_orig_clock
end OMA.S_oeis_a225551.Round10SurgicalMarch
