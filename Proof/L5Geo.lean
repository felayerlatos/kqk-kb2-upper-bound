module
public import L5Witness
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower5
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
local macro "geo" : tactic =>
  `(tactic| (simp [tr,OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine,Edge,Apart] <;> omega))

/-- Actual loss on the north coordinate, not the Chebyshev path debt.
    It cannot be recovered by future king moves. -/
def MissNorth (s : ℤ) (j : ℕ) (w : P4) : Prop := w.2<s+4+(j:ℤ)

/-- The only extra rank seat is used after the west coordinate has
    become the sole geodesic face, at radius at least three. -/
def WestLatch (s : ℤ) (j : ℕ) (w : P4) : Prop :=
  w.1=s+4-(j:ℤ) ∧ |w.2-(s+4)|<(j:ℤ) ∧ 3≤j

theorem missPersists {s : ℤ} {j : ℕ} {w W : P4} (hn : MissNorth s j w) (k : KAdj w W) :
    MissNorth s (j+1) W := by
  simp [MissNorth,KAdj,abs_le] at hn k ⊢
  omega

theorem latchPersists {s : ℤ} {j : ℕ} {w W : P4} (p : WestLatch s j w)
    (k : KAdj w W) (rad : spread (center s) W=(j:ℤ)+1) :
    WestLatch s (j+1) W := by
  unfold WestLatch at p ⊢
  have h := abs_lt.mp p.2.1
  simp [KAdj,abs_le] at k
  have y : |W.2-(s+4)|<(j:ℤ)+1 := by rw [abs_lt]; omega
  have sx : W.1-(s+4)≤0 := by omega
  simp only [spread,tr,Prod.fst,Prod.snd] at rad
  rw [abs_of_nonpos sx] at rad
  omega

private theorem meridian {s : ℤ} {W : P4} (wx : W.1=s+4) (y : s+4≤W.2) :
    spread (center s) W=W.2-(s+4) := by
  simp only [spread,tr,Prod.fst,Prod.snd,wx,sub_self,abs_zero]
  rw [abs_of_nonneg (by omega : 0≤W.2-(s+4))]
  omega

theorem westLatchAtSeat {s : ℤ} {j : ℕ} {W : P4} (wx : W.1=s+1) (lo : s+5≤W.2)
    (hi : W.2≤s+7) (hn : MissNorth s j W) (rad : spread (center s) W=(j:ℤ)) :
    WestLatch s j W := by
  have x : |W.1-(s+4)|=3 := by rw [wx,show s+1-(s+4)=(-3:ℤ) by omega] <;> decide
  have y : |W.2-(s+4)|=W.2-(s+4) := abs_of_nonneg (by omega)
  simp only [spread,tr,Prod.fst,Prod.snd,x,y] at rad
  unfold MissNorth at hn
  unfold WestLatch
  omega

/-- New online defence, not an assertion that the old rank choice
    could safely be replayed. Fixed queen throughout. -/
inductive FreeGuard (s : ℤ) : ℕ → P4 → P4 → Prop
  | root {i : ℤ} : 2≤i → i≤4 → FreeGuard s 0 (center s) (tr s i 6)
  | rank {j w b} : RowSix s b → MissNorth s j w →
      (b.1=s+4 → WestLatch s j w) → FreeGuard s j w b
  | mask {i x : ℤ} : 2≤i → i≤3 → i+2≤x → x≤5 → FreeGuard s 1 (tr s x 5) (tr s i 5)
  | box {j w b} : Refuge s b → FreeGuard s j w b

theorem freeGuardDepth {n j : ℕ} {s : ℤ} {w b : P4}
    (sn : (n:ℤ)=2*s+9) (g : FreeGuard s j w b) : Edge n (s+2) b ∧ b.1≤s+4 := by
  cases g with
  | root a c => geo
  | rank a _ _ => exact outsideGuardDepth sn (Or.inl a)
  | mask a c _ _ => geo
  | box p => exact outsideGuardDepth sn (Or.inr p)

private theorem rankNotQueen {s : ℤ} {f : P4} (h : RowSix s f) : f≠checkQ s := by
  intro e
  rw [e] at h
  simp [RowSix,tr] at h

private theorem toPairState {s : ℤ} {j : ℕ} {W f : P4} (hn : MissNorth s j W)
    (p : Pair6 s f) : FreeGuard s j W f := by
  apply FreeGuard.rank (pairFromRow p) hn
  unfold Pair6 at p
  omega

/-- If the first step is north, use the masked route also at the old
    high [5,5] exit. Otherwise join the missed-north rank invariant. -/
private theorem freeRoot {n : ℕ} {s i : ℤ} {W : P4} (sn : (n:ℤ)=2*s+9) (s0 : 0≤s)
    (lo : 2≤i) (hi : i≤4) (m : WMove n (center s) (checkQ s) (tr s i 6) W (checkQ s)) :
    ∃ f, BMove n W (checkQ s) (tr s i 6) f ∧ f≠checkQ s ∧ FreeGuard s 1 W f := by
  have go := (sameQueenKing m).1
  have far := kingApart m
  have lim := go
  simp [KAdj,abs_le,tr] at lim
  by_cases north : W.2=s+5
  · let x : ℤ := W.1-s
    have eq : W=tr s x 5 := by simp [tr,Prod.ext_iff,x]; omega
    have room := far
    simp [Apart,tr] at room
    have a : i+2≤x := by unfold x; omega
    have b : x≤5 := by unfold x; omega
    have c : i≤3 := by omega
    rw [eq]
    refine ⟨tr s i 5,⟨by geo,by geo,by geo,by geo,Or.inr (maskRay (by omega) (by omega))⟩,
      by geo,.mask lo c a b⟩
  · let f := tr s (seatX i) 6
    have p : Pair6 s f := seatInPair s i
    have step : KAdj (tr s i 6) f := by unfold f seatX;split <;> geo
    have sep : Apart W f := by unfold f;geo
    have bound : 2≤seatX i ∧ seatX i≤3 := by unfold seatX; split <;> omega
    exact ⟨f,replyRank sn s0 bound.1 (by omega) step sep,rankNotQueen (pairFromRow p),
      toPairState (by unfold MissNorth;omega) p⟩

/-- The masked rank bridge now makes the next reply a refuge entry for
    every legal king turn with queen fixed, on either side of the band. -/
theorem maskBridge {n : ℕ} {s i x : ℤ} {W : P4} (sn : (n:ℤ)=2*s+9) (s0 : 0≤s)
    (lo : 2≤i) (hi : i≤3) (sep : i+2≤x)
    (m : WMove n (tr s x 5) (checkQ s) (tr s i 5) W (checkQ s)) :
    BMove n W (checkQ s) (tr s i 5) (tr s 2 4) ∧ Refuge s (tr s 2 4) := by
  have adj := (sameQueenKing m).1
  have far := kingApart m
  simp [KAdj,abs_le,Apart,tr] at adj far
  have away : Apart W (tr s 2 4) := by geo
  exact ⟨replyOffRay (by geo) (by geo) away (by geo),by unfold Refuge;geo⟩

private theorem freeRank {n j : ℕ} {s : ℤ} {w W b : P4} (sn : (n:ℤ)=2*s+9) (s0 : 0≤s)
    (rank : RowSix s b) (hn : MissNorth s j w) (lock : b.1=s+4 → WestLatch s j w)
    (m : WMove n w (checkQ s) b W (checkQ s)) (rad : spread (center s) W=(j:ℤ)+1) :
    ∃ f, BMove n W (checkQ s) b f ∧ f≠checkQ s ∧ FreeGuard s (j+1) W f := by
  have adj := (sameQueenKing m).1
  have miss := missPersists hn adj
  have far := kingApart m
  by_cases small : Pair6 s b
  · rcases rowPairChoice sn s0 small far with ⟨f,r,p⟩|pit
    · cases p with
      | pair p =>
        exact ⟨f,r,rankNotQueen (pairFromRow p),toPairState miss p⟩
      | west wx lo hi e4 =>
        subst f
        have e : RowSix s (tr s 4 6) := by unfold RowSix;geo
        exact ⟨_,r,rankNotQueen e,.rank e miss (fun _ => westLatchAtSeat wx lo hi miss (by simpa using rad))⟩
      | mask wEq _ =>
        have span := meridian (W:=W) (s:=s) (by rw [wEq]) (by rw [wEq] <;> geo)
        unfold MissNorth at miss
        omega
    · have wx : W.1=s+4 := by rcases pit.2 with rfl|rfl <;> rfl
      have wy : s+4≤W.2 := by rcases pit.2 with rfl|rfl <;> geo
      have span := meridian wx wy
      unfold MissNorth at miss
      omega
  · have e : b=tr s 4 6 := by
      unfold RowSix at rank
      unfold Pair6 at small
      simp [tr,Prod.ext_iff]
      omega
    subst b
    have west : WestLatch s (j+1) W := latchPersists (lock rfl) adj rad
    have wx : W.1=s+4-((j:ℤ)+1) := by simpa using west.1
    have j3 := west.2.2
    have p : Pair6 s (tr s 3 6) := by unfold Pair6;geo
    have sep : Apart W (tr s 3 6) := by geo
    have r := replyRank sn s0 (i:=4) (j:=3) (by omega) (by omega) (by geo) sep
    exact ⟨_,r,rankNotQueen (pairFromRow p),toPairState miss p⟩

/-- On one corrected defence, every fixed-queen step with zero actual
    Chebyshev debt keeps the full floor. No assumption on the gap
    before the reply, number of excursions, or boundary side. -/
theorem freeGuardStep {n j : ℕ} {s : ℤ} {w W b : P4} (sn : (n:ℤ)=2*s+9) (s0 : 0≤s)
    (g : FreeGuard s j w b) (m : WMove n w (checkQ s) b W (checkQ s))
    (rad : spread (center s) W=(j:ℤ)+1) :
    ∃ f, BMove n W (checkQ s) b f ∧ f≠checkQ s ∧ FreeGuard s (j+1) W f := by
  cases g with
  | root a c => exact freeRoot sn s0 a c m
  | rank a h ck => exact freeRank sn s0 a h ck m rad
  | mask lo hi sep _ =>
    obtain ⟨m,box⟩ := maskBridge sn s0 lo hi sep m
    exact ⟨_,m,by geo,.box box⟩
  | box p =>
    obtain ⟨f,r,cap,box⟩ := boxReply sn s0 p (kingApart m)
    exact ⟨f,r,cap,.box box⟩

#print axioms missPersists
#print axioms latchPersists
#print axioms maskBridge
#print axioms freeGuardDepth
#print axioms freeGuardStep
end OMA.S_oeis_a225551.SolLower5
