import SeamResult

namespace OMA.S_oeis_a225551.CenterEntry
open KnightRun Upstream Delayed
open private restore swapWhite from RunLib
open private sealEdge from Skew
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1800000

/-- Board margins needed by the earlier contact certificates, in either orientation. -/
def Room (n c r : ℕ) : Prop :=
  2*max c r+5 ≤ n ∧ 2*min c r+7 ≤ n ∧ (16 < n ∨ min c r ≤ 4)

private theorem contact {n c r : ℕ} (space : Room n c r) (walls : 3 ≤ c ∧ 3 ≤ r) :
    let a:=min c r+1
    Win n (a+c+r) (pair a a) (pair c r) (turnB c r) := by
  dsimp only
  unfold Room at space
  by_cases thin : min c r ≤ 10
  · exact @paid_turn n (min c r+1) c r 0 (by omega) (by omega) (by omega)
  by_cases little : max c r ≤ 17
  · exact @SquareCrossing.smallBand c r (by omega) (by omega) n (by unfold SquareCrossing.minimumBoard;omega)
  by_cases eq : c=r
  · subst r
    have h := SquareCrossing.square (s:=c) (n:=n) (by omega) (by omega)
    convert h using 1 <;> simp <;> omega
  by_cases one : c+1=r ∨ r+1=c
  · exact KeeperDescent.adjacent_keeper (by omega) one rfl (by omega)
  by_cases two : c+2=r ∨ r+2=c
  · exact SquareCrossing.gapTwo (by omega) two (by omega)
  by_cases three : c+3=r ∨ r+3=c
  · exact SkewPursuit.gapThree (by omega) three (by omega)
  exact @Seam.allSkews n c r 0 (by omega) (by omega) (by omega) (by omega)

/-- Before the selected first move: a king in a rectangle, independent wall
lengths, and arbitrary earlier white pieces. No historical reachability hypothesis. -/
theorem rectangular {n : ℕ} (k i j c r : ℕ) (w q : Sq)
    (room : Room n c r) (bounds : 3 ≤ min i j ∧ max i j < n ∧ min c r < min i j)
    (walls : 1 ≤ c ∧ 3 ≤ r) (clock : 1+max i j+c+r ≤ k)
    (first : WMove n w q (bk c r) (pair i j) (pair c r)) :
    Win n k w q (bk c r) := by
  induction k generalizing i j c r w q with
  | zero => omega
  | succ k ih =>
    have space:=room
    unfold Room at space
    have rear0 : rear (pair i j) c r := by unfold rear pair;dsimp;omega
    have spec := fun f g => @replies n (pair i j) c r f g rear0
    have live := (spec ((c:ℤ)-1) ((r:ℤ)-3)).2 ⟨by simp [OnBoard];omega,Or.inr ⟨Or.inl rfl,rfl⟩⟩
    refine ⟨_,_,first,Or.inr ⟨_,live⟩,?_⟩
    rintro ⟨f,g⟩ bm
    obtain ⟨on,opt⟩ := (spec f g).1 bm
    refine ⟨by simp [pair,Prod.ext_iff];omega,?_⟩
    rcases opt with ⟨rfl,rfl⟩|⟨side,rfl⟩
    · have c2 : 2 ≤ c := by simp [OnBoard] at on;omega
      by_cases edge : c=2
      · subst c
        have H := sealEdge (n:=n) (i:=j) (j:=i) (u:=r) (h:=2) (b:=(r:ℤ)-1)
          (by omega) (by omega) (Or.inl rfl) (by omega) (by omega) (by omega)
        exact liftBudget (swapWin H) (by unfold Skew.sealCost;split <;> omega)
      by_cases stop : max i j=min c r+1
      · have ei : i=min c r+1 := by omega
        have ej : j=min c r+1 := by omega
        rw [ei,ej]
        exact liftBudget (contact room (by omega)) (by omega)
      let a := max i j-1
      let I := min i a
      let J := min j a
      have geom : max I J+1=max i j ∧ 3 ≤ min I J ∧ min c r < min I J := by
        dsimp [I,J,a];omega
      have adj : KAdj (pair i j) (pair I J) := by
        simp [KAdj,pair,I,J,a,abs_le,Prod.ext_iff];omega
      have leg := @switch_step n (pair i j) (pair I J) c r (by simp [OnBoard,pair];omega)
        adj (by unfold rear pair;dsimp;omega)
      have rot : WMove n (pair j i) (pair r c) (bk r c) (pair J I) (pair r c) := swapWhite leg
      exact swapWin (ih J I r c _ _ (by unfold Room;omega) (by omega) (by omega) (by omega) rot)
    · by_cases edge : r=3
      · subst r
        have H := sealEdge (n:=n) (i:=i) (j:=j) (u:=c) (h:=3) (b:=f)
          (by omega) (by omega) (Or.inr rfl) (by omega) (by omega) (by simp [OnBoard] at on;omega)
        exact liftBudget H (by unfold Skew.sealCost;split <;> omega)
      let C := (f+1).toNat
      let R := r-1
      have cf : (C:ℤ)=f+1 := by dsimp [C];simp [OnBoard] at on;omega
      have rr : (R:ℤ)=(r:ℤ)-1 := by dsimp [R];omega
      have fnonneg : 0 ≤ f := by simp [OnBoard] at on;omega
      have newc : C=c ∨ C+1=c := by omega
      have mv := restore (n:=n) rear0 (by simp [OnBoard];omega : OnBoard n (f+1,(r:ℤ)-1)) side
      have leg : WMove n (pair i j) (pair c r) (bk C R) (pair i j) (pair C R) := by
        convert mv using 1 <;> (try simp [bk,pair,Prod.ext_iff]) <;> omega
      have H := ih i j C R _ _ (by unfold Room;omega) (by omega) (by omega) (by omega) leg
      convert H using 1 <;> (try simp [bk,Prod.ext_iff]) <;> omega

#print axioms rectangular
end OMA.S_oeis_a225551.CenterEntry