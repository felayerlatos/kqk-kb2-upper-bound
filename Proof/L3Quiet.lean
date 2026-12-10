module
public import L2Avoid
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower3
open KnightRun Shared SolLower1 SolLower2
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
local macro "geo" : tactic =>
  `(tactic| (simp [tr,OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine,Edge,Apart] <;> omega))

abbrev Pos := SolLower1.Sq

def Refuge (s : ℤ) (b : Pos) : Prop :=
  s+2≤b.1 ∧ b.1≤s+3 ∧ s+3≤b.2 ∧ b.2≤s+4

/-- One online strategy while the white king still has zero path debt.
    The north approach lets Black cross the queen's masked rank. -/
inductive Quiet (s : ℤ) : ℕ → Pos → Pos → Prop
  | start {i : ℤ} : 2≤i → i≤4 → Quiet s 0 (center s) (tr s i 6)
  | westOne {i : ℤ} : 2≤i → i≤3 → Quiet s 1 (tr s 3 4) (tr s i 6)
  | westTwo {i : ℤ} : 2≤i → i≤3 → Quiet s 2 (tr s 2 4) (tr s i 6)
  | westEnd {i y : ℤ} : 3≤i → i≤4 → 4≤y → y≤5 → Quiet s 3 (tr s 1 y) (tr s i 6)
  | eastEnd {i : ℤ} : 2≤i → i≤3 → Quiet s 1 (tr s 5 4) (tr s i 6)
  | northFour : Quiet s 1 (tr s 4 5) (tr s 2 5)
  | northFive : Quiet s 1 (tr s 5 5) (tr s 3 5)
  | box {j : ℕ} {w b : Pos} : Refuge s b → Quiet s j w b

theorem quietDepth {n j : ℕ} {s : ℤ} {w b : Pos}
    (size : (n:ℤ)=2*s+9) (p : Quiet s j w b) :
    Edge n (s+2) b ∧ b.1≤s+4 := by
  cases p <;> (try unfold Refuge at *) <;> (simp only [Edge,tr,Prod.fst,Prod.snd] <;> omega)

private theorem noNull {blk : Pos → Prop} {q : Pos} : ¬Reach blk q q := by
  rintro ⟨d,dd,k,kp,eq,_⟩
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at dd
  rcases dd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Prod.ext_iff] at eq <;> omega

theorem sameQueenKing {n : ℕ} {w q b W : Pos} (m : WMove n w q b W q) :
    KAdj w W ∧ W≠b ∧ ¬KAdj W b := by
  rcases m with ⟨_,_,a,_,ne,k⟩|⟨_,_,_,_,h⟩
  · exact ⟨a,ne,k⟩
  · exact (noNull h).elim

private theorem lowStepFacts {w b W : Pos} (move : KAdj w W)
    (away : ¬KAdj W b) (ne : W≠b) (low : NoHigh W b) :
    w.1-1≤W.1 ∧ W.1≤w.1+1 ∧ w.2-1≤W.2 ∧ W.2≤w.2+1 ∧
    (W.1=b.1-2 ∨ W.1=b.1+2 ∨ W.2=b.2-2 ∨ W.2=b.2+2) ∧
    b.1-2≤W.1 ∧ W.1≤b.1+2 ∧ b.2-2≤W.2 ∧ W.2≤b.2+2 := by
  have ⟨dx,dy⟩ := max_le_iff.mp low
  simp [KAdj,abs_le,Prod.ext_iff] at move away ne dx dy
  omega

private theorem clockFaces {s k : ℤ} {W : Pos}
    (z : spread (center s) W=k) :
    W.1=s+4-k ∨ W.1=s+4+k ∨ W.2=s+4-k ∨ W.2=s+4+k := by
  obtain ⟨x,y⟩ := W
  dsimp [spread,tr] at z ⊢
  by_cases xhi : s+4≤x
  · rw [abs_of_nonneg (by omega : 0≤x-(s+4))] at z
    by_cases yhi : s+4≤y
    · rw [abs_of_nonneg (by omega : 0≤y-(s+4))] at z
      omega
    · rw [abs_of_nonpos (by omega : y-(s+4)≤0)] at z
      omega
  · rw [abs_of_nonpos (by omega : x-(s+4)≤0)] at z
    by_cases yhi : s+4≤y
    · rw [abs_of_nonneg (by omega : 0≤y-(s+4))] at z
      omega
    · rw [abs_of_nonpos (by omega : y-(s+4)≤0)] at z
      omega

private theorem rowSix {n : ℕ} {s i f : ℤ} {w : Pos}
    (size : (n:ℤ)=2*s+9) (lo : 0≤s) (xr : 2≤f ∧ f≤4)
    (adj : KAdj (tr s i 6) (tr s f 6)) (far : Apart w (tr s f 6)) :
    BMove n w (checkQ s) (tr s i 6) (tr s f 6) := by
  unfold Apart at far
  dsimp [tr] at far
  exact ⟨by geo,adj,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩

private theorem westMask {s x u : ℤ} (between : x<u ∧ u<6) :
    ¬Attacked (tr s u 5) (checkQ s) (tr s x 5) := by
  rintro ⟨d,dd,k,kp,eq,clear⟩
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at dd
  rcases dd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [tr,Prod.ext_iff] at eq <;> (try omega)
  exact clear (6-u).toNat (by omega) (by omega) (by geo)

private theorem dip {n : ℕ} {s x : ℤ} (size : (n:ℤ)=2*s+9) (lo : 0≤s) (fit : 2≤x ∧ x≤3) :
    BMove n (tr s (x+2) 5) (checkQ s) (tr s x 6) (tr s x 5) := by
  exact ⟨by geo,by geo,by geo,by geo,Or.inr (westMask (by omega))⟩

/-- Once in the little southwest refuge the current queen cannot
    disturb it, no matter which king direction White chooses. -/
theorem boxReply {n : ℕ} {s : ℤ} {b w : Pos}
    (size : (n:ℤ)=2*s+9) (lo : 0≤s) (p : Refuge s b) (apart : Apart w b) :
    ∃ f, BMove n w (checkQ s) b f ∧ f≠checkQ s ∧ Refuge s f := by
  have put (f : Pos) (m : Refuge s f) (adj : KAdj b f) (far : Apart w f) :
      ∃ F, BMove n w (checkQ s) b F ∧ F≠checkQ s ∧ Refuge s F := by
    have r := m
    unfold Refuge at r
    exact ⟨f,⟨by geo,adj,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩,by geo,m⟩
  unfold Refuge at p
  by_cases outer : w.1<s+2 ∨ s+3<w.1
  · let f : Pos := (if w.1<s+2 then s+3 else s+2,2*s+7-b.2)
    apply put f <;> unfold f <;> split <;> simp [Refuge,KAdj,Apart,Prod.ext_iff,abs_le] <;> omega
  · let f : Pos := (2*s+5-b.1,if w.2<s+3 then s+4 else s+3)
    apply put f <;> unfold f <;> split <;> simp [Refuge,KAdj,Apart,Prod.ext_iff,abs_le] <;> omega

/-- A single response maintains the FULL post-return depth whenever both
    the queen remains fixed and the new king turn preserves zero debt.
    No eventual edge or even eventual geodesic direction is fixed. -/
theorem quietNext {n j : ℕ} {s : ℤ} {w b W : Pos}
    (size : (n:ℤ)=2*s+9) (lo : 0≤s) (p : Quiet s j w b)
    (m : WMove n w (checkQ s) b W (checkQ s))
    (low : NoHigh W b) (zero : spread (center s) W=(j:ℤ)+1) :
    ∃ f, BMove n W (checkQ s) b f ∧ f≠checkQ s ∧ Quiet s (j+1) W f := by
  obtain ⟨king,ne,apart⟩ := sameQueenKing m
  have lim := lowStepFacts king apart ne low
  have faces := clockFaces zero
  cases p with
  | @start i a bnd =>
    have choices : W=tr s 3 4 ∨ (W=tr s 5 4 ∧ 3≤i) ∨
        (W=tr s 4 5 ∧ i=2) ∨ (W=tr s 5 5 ∧ i=3) := by
      obtain ⟨x,y⟩ := W
      simp [tr,Prod.ext_iff,le_abs,abs_le] at lim ⊢
      omega
    rcases choices with rfl|⟨rfl,g⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · let f : ℤ := if i=3 then 2 else 3
      have h : 2≤f ∧ f≤3 := by unfold f; split <;> omega
      refine ⟨tr s f 6,rowSix size lo (by omega) ?_ (by geo),by geo,.westOne h.1 h.2⟩
      unfold f
      split <;> geo
    · let f : ℤ := i-1
      have h : 2≤f ∧ f≤3 := by unfold f;omega
      exact ⟨tr s f 6,rowSix size lo (by omega) (by unfold f;geo) (by geo),
        by geo,.eastEnd h.1 h.2⟩
    · exact ⟨tr s 2 5,dip size lo (x:=2) (by decide),by geo,.northFour⟩
    · exact ⟨tr s 3 5,dip size lo (x:=3) (by decide),by geo,.northFive⟩
  | @westOne i a bnd =>
    have eq : W=tr s 2 4 := by
      obtain ⟨x,y⟩ := W
      simp [tr,Prod.ext_iff,le_abs,abs_le] at lim ⊢
      dsimp at faces
      omega
    subst W
    let f : ℤ := 5-i
    have h : 2≤f ∧ f≤3 := by unfold f;omega
    exact ⟨tr s f 6,rowSix size lo (by omega) (by unfold f;geo) (by geo),
      by geo,.westTwo h.1 h.2⟩
  | @westTwo i a bnd =>
    obtain ⟨x,y⟩ := W
    have eq : x=s+1 ∧ 4≤y-s ∧ y-s≤5 := by
      simp [tr,Prod.ext_iff,le_abs,abs_le] at lim
      dsimp at faces
      omega
    let f : ℤ := i+1
    have h : 3≤f ∧ f≤4 := by unfold f;omega
    refine ⟨tr s f 6,rowSix size lo (by omega) (by unfold f;geo) (by geo),by geo,?_⟩
    rw [show (x,y)=tr s 1 (y-s) by geo]
    exact .westEnd h.1 h.2 eq.2.1 eq.2.2
  | @westEnd i y a bnd yl yu =>
    obtain ⟨x,v⟩ := W
    exfalso
    simp [tr,Prod.ext_iff,le_abs,abs_le] at lim
    dsimp at faces
    omega
  | @eastEnd i a bnd =>
    obtain ⟨x,y⟩ := W
    exfalso
    simp [tr,Prod.ext_iff,le_abs,abs_le] at lim
    dsimp at faces
    omega
  | northFour =>
    have eq : W=tr s 4 6 := by
      obtain ⟨x,y⟩ := W
      simp [tr,Prod.ext_iff,le_abs,abs_le] at lim ⊢
      dsimp at faces
      omega
    subst W
    exact ⟨tr s 2 4,⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩,
      by geo,.box (by unfold Refuge;geo)⟩
  | northFive =>
    have eq : W=tr s 5 6 := by
      obtain ⟨x,y⟩ := W
      simp [tr,Prod.ext_iff,le_abs,abs_le] at lim ⊢
      dsimp at faces
      omega
    subst W
    exact ⟨tr s 2 4,⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩,
      by geo,.box (by unfold Refuge;geo)⟩
  | box p =>
    have ok : Apart W b := by
      simp [Apart,KAdj,abs_le,Prod.ext_iff] at apart ne ⊢
      omega
    obtain ⟨f,r,ne,v⟩ := boxReply size lo p ok
    exact ⟨f,r,ne,.box v⟩

#print axioms quietDepth
#print axioms quietNext
end OMA.S_oeis_a225551.SolLower3
