module
public import L4Ray
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower5
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
local macro "geo" : tactic =>
  `(tactic| (simp [tr,OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine,Edge,Apart] <;> omega))

def Pair6 (s : ℤ) (b : P4) : Prop :=
  s+2≤b.1 ∧ b.1≤s+3 ∧ b.2=s+6

def Pit (s : ℤ) (W b : P4) : Prop :=
  b=tr s 2 6 ∧ (W=tr s 4 6 ∨ W=tr s 4 7)

def PitsAnswer (s : ℤ) (f : P4) : Prop :=
  f=tr s 1 6 ∨ f=tr s 1 7 ∨ f=tr s 2 7

theorem seatInPair (s i : ℤ) : Pair6 s (tr s (seatX i) 6) := by
  unfold Pair6 seatX
  split <;> geo

theorem pairFromRow {s : ℤ} {b : P4} (p : Pair6 s b) : RowSix s b := by
  unfold Pair6 at p
  unfold RowSix
  omega

theorem kingApart {n : ℕ} {w q b W : P4} (m : WMove n w q b W q) : Apart W b := by
  obtain ⟨_,ne,far⟩ := sameQueenKing m
  simp [KAdj,abs_le,Prod.ext_iff,Apart] at ne far ⊢
  omega

theorem replyOffRay {n : ℕ} {W Q b f : P4} (on : OnBoard n f) (adj : KAdj b f)
    (sep : Apart W f) (off : ¬DefenseLine Q f) : BMove n W Q b f := by
  refine ⟨on,adj,?_,?_,Or.inr (centre_not_attacked off)⟩
  · rintro rfl
    unfold Apart at sep
    omega
  · intro a
    simp [Apart,KAdj,abs_le] at sep a
    omega

theorem replyRank {n : ℕ} {s i j : ℤ} {W : P4} (sn : (n:ℤ)=2*s+9) (s0 : 0≤s)
    (lo : 2≤j) (hi : j≤4) (a : KAdj (tr s i 6) (tr s j 6))
    (sep : Apart W (tr s j 6)) : BMove n W (checkQ s) (tr s i 6) (tr s j 6) :=
  replyOffRay (by geo) a sep (by geo)

/-- In the masked move [x,5], the attacking ray meets the white king
    strictly before reaching x. -/
theorem maskRay {s x u : ℤ} (left : x<u) (right : u<6) :
    ¬Attacked (tr s u 5) (checkQ s) (tr s x 5) := by
  rintro ⟨d,dd,k,kp,eq,clear⟩
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at dd
  rcases dd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [tr,Prod.ext_iff] at eq <;> (try omega)
  exact clear (6-u).toNat (by omega) (by omega) (by geo)

private theorem unmaskedRay {s x : ℤ} {W : P4} (left : x<s+6) (rank : W.2≠s+5) :
    Attacked W (checkQ s) (x,s+5) := by
  refine ⟨(-1,0),by decide,(s+6-x).toNat,by omega,?_,?_⟩
  · geo
  · intro j _ _ eq
    have e := congrArg Prod.snd eq
    simp [tr] at e
    omega

/-- These are all true-board replies, not a virtual board mask. At either
    fatal contact the full-depth sixth row pair has no surviving move. -/
theorem pitAllReplies {n : ℕ} {s : ℤ} {W b f : P4} (sn : (n:ℤ)=2*s+9) (s0 : 0≤s)
    (pit : Pit s W b) : BMove n W (checkQ s) b f ↔ PitsAnswer s f := by
  obtain ⟨rfl,hw⟩ := pit
  constructor
  · rintro ⟨_,adj,_,away,safe⟩
    obtain ⟨x,y⟩ := f
    have bounds := adj
    simp [KAdj,abs_le,tr,Prod.ext_iff] at bounds
    have ny : y≠s+5 := by
      intro eq
      subst y
      have ray : Attacked W (checkQ s) (x,s+5) :=
        unmaskedRay (by omega) (by rcases hw with rfl|rfl <;> geo)
      exact (safe.resolve_left (by geo)) ray
    rcases hw with rfl|rfl <;> simp [KAdj,abs_le,Prod.ext_iff,tr] at away <;>
      simp [PitsAnswer,tr,Prod.ext_iff] <;> omega
  · rintro (rfl|rfl|rfl)
    all_goals rcases hw with rfl|rfl
    all_goals exact ⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩

theorem pitDepth {n : ℕ} {s : ℤ} {W b f : P4} (sn : (n:ℤ)=2*s+9) (s0 : 0≤s)
    (pit : Pit s W b) (r : BMove n W (checkQ s) b f) :
    Edge n (s+1) f ∧ ¬Edge n (s+2) f := by
  have a := (pitAllReplies sn s0 pit).mp r
  rcases a with rfl|rfl|rfl <;> geo

inductive RowChoice (s : ℤ) (W f : P4) : Prop
  | pair : Pair6 s f → RowChoice s W f
  | west : W.1=s+1 → s+5≤W.2 → W.2≤s+7 → f=tr s 4 6 → RowChoice s W f
  | mask : W=tr s 4 5 → f=tr s 2 5 → RowChoice s W f

/-- For any white king two squares away or further, the pair either
    still toggles, hands off to the extra west seat or masked rank, or
    meets exactly the two fatal contacts. No path assumption is used. -/
theorem rowPairChoice {n : ℕ} {s : ℤ} {W b : P4} (sn : (n:ℤ)=2*s+9) (s0 : 0≤s)
    (row : Pair6 s b) (apart : Apart W b) :
    (∃ f, BMove n W (checkQ s) b f ∧ RowChoice s W f) ∨ Pit s W b := by
  have two : b=tr s 2 6 ∨ b=tr s 3 6 := by
    unfold Pair6 at row
    simp [tr,Prod.ext_iff]
    omega
  rcases two with rfl|rfl
  · by_cases ok : Apart W (tr s 3 6)
    · exact Or.inl ⟨_,replyRank sn s0 (by omega) (by omega) (by geo) ok,
        .pair (by unfold Pair6; geo)⟩
    · have shape : W=tr s 4 5 ∨ W=tr s 4 6 ∨ W=tr s 4 7 := by
        simp [Apart,tr] at ok apart
        simp [tr,Prod.ext_iff]
        omega
      rcases shape with rfl|rfl|rfl
      · exact Or.inl ⟨tr s 2 5,⟨by geo,by geo,by geo,by geo,Or.inr (maskRay (by omega) (by omega))⟩,
          .mask rfl rfl⟩
      · exact Or.inr ⟨rfl,Or.inl rfl⟩
      · exact Or.inr ⟨rfl,Or.inr rfl⟩
  · by_cases ok : Apart W (tr s 2 6)
    · exact Or.inl ⟨_,replyRank sn s0 (by omega) (by omega) (by geo) ok,
        .pair (by unfold Pair6; geo)⟩
    · have shape : W.1=s+1 ∧ s+5≤W.2 ∧ W.2≤s+7 := by
        simp [Apart,tr] at ok apart
        omega
      exact Or.inl ⟨tr s 4 6,replyRank sn s0 (by omega) (by omega) (by geo) (by geo),
        .west shape.1 shape.2.1 shape.2.2 rfl⟩

theorem returnAlternatives {n : ℕ} {s : ℤ} {w W b : P4}
    (sn : (n:ℤ)=2*s+9) (s0 : 0≤s) (h : Pair6 s b ∨ Refuge s b)
    (m : WMove n w (checkQ s) b W (checkQ s)) :
    (∃ f, BMove n W (checkQ s) b f ∧ Edge n (s+2) f ∧
      (RowChoice s W f ∨ Refuge s f)) ∨ Pit s W b := by
  rcases h with row|box
  · rcases rowPairChoice sn s0 row (kingApart m) with ⟨f,r,c⟩|pit
    · have ed : Edge n (s+2) f := by
        cases c with
        | pair p => exact (outsideGuardDepth sn (Or.inl (pairFromRow p))).1
        | west _ _ _ eq => rw [eq]; geo
        | mask _ eq => rw [eq]; geo
      exact Or.inl ⟨f,r,ed,Or.inl c⟩
    · exact Or.inr pit
  · obtain ⟨f,r,_,v⟩ := boxReply sn s0 box (kingApart m)
    exact Or.inl ⟨f,r,(outsideGuardDepth sn (Or.inr v)).1,Or.inr v⟩

#print axioms pitAllReplies
#print axioms pitDepth
#print axioms rowPairChoice
#print axioms returnAlternatives
end OMA.S_oeis_a225551.SolLower5
