module
public import L3Mate
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower4
open KnightRun Shared SolLower1 SolLower2 SolLower3
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
local macro "geo" : tactic =>
  `(tactic| (simp [tr,OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine,Edge,Apart] <;> omega))

private theorem adjSymm {a b : SolLower3.Pos} (h : KAdj a b) : KAdj b a := by
  simp [KAdj,abs_le,Prod.ext_iff] at h ⊢
  omega

theorem gapAfterLow {n : ℕ} {W Q b f : SolLower3.Pos} (low : NoHigh W b)
    (r : BMove n W Q b f) : spread W f≤3 := by
  have d := spreadStep (A:=W) r.2.1
  unfold NoHigh at low
  omega

theorem centerGap {s i : ℤ} (lo : 2≤i) (hi : i≤4) :
    spread (center s) (tr s i 6)=2 := by
  unfold spread
  dsimp [tr]
  rw [abs_of_nonpos (by omega : s+i-(s+4)≤0),abs_of_nonneg (by omega : 0≤s+6-(s+4))]
  omega

theorem lowPrefixGap {s j z : ℕ} {B0 w q b : SolLower3.Pos} (ini : NoHigh (center s) B0)
    (p : LowPrefix s B0 j z w q b) : spread w b≤3 := by
  cases p with
  | nil => have g := ini; unfold NoHigh at g; omega
  | step _ _ lo r _ => exact gapAfterLow lo r

/-- A first escape is classified before Black replies. A queen turn
    can only use the three-square gap already left by the last reply. -/
theorem exitCounters {n s j z : ℕ} {w q b W Q : SolLower3.Pos}
    (pre : spread w b≤3) (m : WMove n w q b W Q) (out : ¬NoHigh W b) :
    (Q=q ∧ W≠w ∧ jStep j w W=j+1 ∧ zStep z w W=z ∧
      0≤pathDebt (center s) W (jStep j w W)-pathDebt (center s) w j ∧
      pathDebt (center s) W (jStep j w W)-pathDebt (center s) w j≤2 ∧
      (pathDebt (center s) W (jStep j w W)=pathDebt (center s) w j ↔
        spread (center s) W=spread (center s) w+1)) ∨
    (W=w ∧ Q≠q ∧ jStep j w W=j ∧ zStep z w W=z+1 ∧ spread w b=3 ∧
      pathDebt (center s) W (jStep j w W)=pathDebt (center s) w j) := by
  have orig := m
  rcases m with ⟨eq,_,adj,_⟩|⟨eq,_⟩
  · have ne := Ne.symm adj.1
    have go := spreadStep (A:=center s) adj
    have ret := spreadStep (A:=center s) (adjSymm adj)
    left
    refine ⟨eq,ne,by simp [jStep,ne],by simp [zStep,ne],?_,?_,?_⟩ <;>
      simp only [pathDebt,jStep,ne,if_false] <;> omega
  · subst W
    have neq : Q≠q := by
      rintro rfl
      exact (sameQueenKing orig).1.1 rfl
    unfold NoHigh at out
    exact Or.inr ⟨rfl,neq,by simp [jStep],by simp [zStep],by omega,by simp [jStep]⟩

def DirectExit (s i : ℤ) (W : SolLower3.Pos) : Prop :=
  W=tr s 3 3 ∨ W=tr s 4 3 ∨ W=tr s 5 3 ∨
    (i=2 ∧ (W=tr s 5 4 ∨ W=tr s 5 5))

theorem directExit {n : ℕ} {s i : ℤ} {W Q : SolLower3.Pos} (sn : (n:ℤ)=2*s+9) (s0 : 0≤s)
    (lo : 2≤i) (hi : i≤4) :
    (WMove n (center s) (checkQ s) (tr s i 6) W Q ∧ ¬NoHigh W (tr s i 6)) ↔
      (Q=checkQ s ∧ DirectExit s i W) := by
  constructor
  · rintro ⟨m,out⟩
    rcases m with ⟨eq,_,adj,_⟩|⟨eq,_⟩
    · refine ⟨eq,?_⟩
      rcases W with ⟨x,y⟩
      simp [NoHigh,spread,max_le_iff,abs_le,tr] at out
      simp [KAdj,abs_le,Prod.ext_iff,tr] at adj
      simp [DirectExit,tr,Prod.ext_iff]
      omega
    · rw [eq] at out
      exact (out (le_of_eq (centerGap lo hi))).elim
  · rintro ⟨rfl,out⟩
    rcases out with rfl|rfl|rfl|⟨rfl,rfl|rfl⟩ <;>
      exact ⟨Or.inl ⟨rfl,by geo,by geo,by geo,by geo,by geo⟩,
        by simp [NoHigh,spread,max_le_iff,abs_le,tr]⟩

def RowSix (s : ℤ) (b : SolLower3.Pos) : Prop :=
  s+2≤b.1 ∧ b.1≤s+4 ∧ b.2=s+6

def OutsideGuard (s : ℤ) (b : SolLower3.Pos) : Prop := RowSix s b ∨ Refuge s b

theorem outsideGuardDepth {n : ℕ} {s : ℤ} {b : SolLower3.Pos}
    (sn : (n:ℤ)=2*s+9) (g : OutsideGuard s b) : Edge n (s+2) b ∧ b.1≤s+4 := by
  rcases g with h|h
  · unfold RowSix at h
    unfold Edge
    omega
  · unfold Refuge at h
    unfold Edge
    omega

private theorem farReply {n : ℕ} {W q b f : SolLower3.Pos}
    (hi : ¬NoHigh W b) (on : OnBoard n f) (adj : KAdj b f)
    (off : ¬DefenseLine q f) : BMove n W q b f := by
  have h := spreadStep (A:=W) (adjSymm adj)
  have gap : 2≤spread W f := by
    unfold NoHigh at hi
    omega
  refine ⟨on,adj,?_,?_,Or.inr (centre_not_attacked off)⟩
  · rintro rfl
    simp [spread] at gap
  · rintro ⟨_,x,y⟩
    have cap : spread W f≤1 := max_le x y
    omega

theorem farApart {W b : SolLower3.Pos} (hi : ¬NoHigh W b) : Apart W b := by
  simp [NoHigh,spread,max_le_iff,abs_le,Apart] at hi ⊢
  omega

def seatX (i : ℤ) : ℤ := if i=3 then 2 else 3

theorem rowSixNext {n : ℕ} {s : ℤ} {W b : SolLower3.Pos}
    (sn : (n:ℤ)=2*s+9) (s0 : 0≤s) (row : RowSix s b) (out : ¬NoHigh W b) :
    BMove n W (checkQ s) b (tr s (seatX (b.1-s)) 6) ∧
      RowSix s (tr s (seatX (b.1-s)) 6) := by
  rcases b with ⟨x,y⟩
  simp [RowSix] at row
  obtain ⟨lo,hi,rfl⟩ := row
  have f : 2≤seatX (x-s) ∧ seatX (x-s)≤3 := by unfold seatX; split <;> omega
  refine ⟨farReply out (by geo) ?_ (by geo),?_⟩
  · unfold seatX
    split <;> geo
  · unfold RowSix
    geo

/-- Every fixed-queen outside step, independently of its axis, can stay
    at the full depth in the rank-six pair or the old refuge. -/
theorem outsideGuardStep {n : ℕ} {s : ℤ} {W b : SolLower3.Pos} (sn : (n:ℤ)=2*s+9)
    (s0 : 0≤s) (g : OutsideGuard s b) (out : ¬NoHigh W b) :
    ∃ f, BMove n W (checkQ s) b f ∧ f≠checkQ s ∧ OutsideGuard s f := by
  rcases g with row|box
  · obtain ⟨bm,h⟩ := rowSixNext sn s0 row out
    exact ⟨_,bm,by geo,Or.inl h⟩
  · obtain ⟨f,bm,nh,box⟩ := boxReply sn s0 box (farApart out)
    exact ⟨f,bm,nh,Or.inr box⟩

private theorem maskedToRank {n : ℕ} {s : ℤ} {W : SolLower3.Pos} (sn : (n:ℤ)=2*s+9)
    (s0 : 0≤s) (i : ℤ) (lo : 2≤i) (hi : i≤3) (out : ¬NoHigh W (tr s i 5)) :
    ∃ f, BMove n W (checkQ s) (tr s i 5) f ∧ f≠checkQ s ∧ OutsideGuard s f := by
  refine ⟨tr s 2 6,farReply out (by geo) (by geo) (by geo),by geo,Or.inl ?_⟩
  unfold RowSix
  geo

/-- Same chosen quiet prefix, new response only at the actual outside
    move. This also works when the exit king step adds positive debt. -/
theorem quietExit {n j : ℕ} {s : ℤ} {w W b : SolLower3.Pos} (sn : (n:ℤ)=2*s+9)
    (s0 : 0≤s) (p : Quiet s j w b) (out : ¬NoHigh W b) :
    ∃ f, BMove n W (checkQ s) b f ∧ f≠checkQ s ∧ OutsideGuard s f := by
  cases p with
  | start a c => exact outsideGuardStep sn s0 (Or.inl (by unfold RowSix; geo)) out
  | westOne a c => exact outsideGuardStep sn s0 (Or.inl (by unfold RowSix; geo)) out
  | westTwo a c => exact outsideGuardStep sn s0 (Or.inl (by unfold RowSix; geo)) out
  | westEnd a c _ _ => exact outsideGuardStep sn s0 (Or.inl (by unfold RowSix; geo)) out
  | eastEnd a c => exact outsideGuardStep sn s0 (Or.inl (by unfold RowSix; geo)) out
  | northFour => exact maskedToRank sn s0 2 (by decide) (by decide) out
  | northFive => exact maskedToRank sn s0 3 (by decide) (by decide) out
  | box a => exact outsideGuardStep sn s0 (Or.inr a) out


/-- At a truly low pre-move node, any exit must cross one of the four
    exposed faces on a king turn. More than one face may be crossed. -/
theorem exitFace {n : ℕ} {w q b W Q : SolLower3.Pos}
    (before : NoHigh w b) (m : WMove n w q b W Q) :
    ¬NoHigh W b ↔
      (w.1=b.1+2 ∧ W.1=w.1+1) ∨ (w.1+2=b.1 ∧ W.1+1=w.1) ∨
      (w.2=b.2+2 ∧ W.2=w.2+1) ∨ (w.2+2=b.2 ∧ W.2+1=w.2) := by
  rcases m with ⟨_,_,adj,_⟩|⟨eq,_⟩
  · simp [NoHigh,spread,max_le_iff,abs_le,KAdj] at before adj ⊢
    omega
  · subst W
    simp [NoHigh,spread,max_le_iff,abs_le] at before ⊢
    omega

#print axioms exitFace
#print axioms lowPrefixGap
#print axioms exitCounters
#print axioms directExit
#print axioms quietExit
#print axioms outsideGuardStep
end OMA.S_oeis_a225551.SolLower4
