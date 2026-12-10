import L44Switch

namespace OMA.S_oeis_a225551.SolLower44
open KnightRun Shared SolLower1 SolLower10 SolLower14 SolLower15 SolLower41 SolLower42 SolLower43
open private pos41 from L41Rebate
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

private abbrev plus44 (p d : P41) : P41 := (p.1+d.1,p.2+d.2)
private abbrev off44 (p : P41) : Prop :=
  p.1≠2 ∧ p.2≠2 ∧ p.1-p.2≠0 ∧ p.1+p.2≠4
private abbrev ready44 (p : P41) : Prop :=
  -5≤p.1 ∧ p.1≤5 ∧ -5≤p.2 ∧ p.2≤5 ∧ off44 p

private def span44 (c : ℕ) : List ℤ :=
  List.map (fun i : ℕ => Int.ofNat i-(c:ℤ)) (List.range (2*c+1))
private def grid44 (c : ℕ) : List P41 :=
  (span44 c).flatMap fun x => (span44 c).map fun y => (x,y)

private theorem spanMem44 {c : ℕ} {x : ℤ} (a : -(c:ℤ)≤x) (b : x≤(c:ℤ)) :
    x∈span44 c := by
  change x∈List.map (fun i : ℕ => (i:ℤ)-(c:ℤ)) (List.range (2*c+1))
  have rng : (x+(c:ℤ)).toNat<2*c+1 := by omega
  have val : ((x+(c:ℤ)).toNat:ℤ)-(c:ℤ)=x := by omega
  exact (List.mem_map (f:=fun i : ℕ => (i:ℤ)-(c:ℤ))).mpr
    ⟨(x+(c:ℤ)).toNat,List.mem_range.mpr rng,val⟩

private theorem gridMem44 {c : ℕ} {b : P41} (x : -(c:ℤ)≤b.1) (X : b.1≤(c:ℤ))
    (y : -(c:ℤ)≤b.2) (Y : b.2≤(c:ℤ)) : b∈grid44 c := by
  apply List.mem_flatMap.mpr
  exact ⟨b.1,spanMem44 x X,List.mem_map.mpr ⟨b.2,spanMem44 y Y,rfl⟩⟩

/-- One direction witnessing separation is enough. The tested
condition is exact: offset (±2,0) or (0,±2) requires the opposite
half of the neighbor square, and that choice covers all farther
White squares on the same side. -/
private def sides44 : List Side42 := [.east,.west,.north,.south]
private def against44 (s : Side42) (d : P41) : Prop :=
  match s with
  | .east => d.1≤0
  | .west => 0≤d.1
  | .north => d.2≤0
  | .south => 0≤d.2

private instance (s : Side42) (d : P41) : Decidable (against44 s d) := by
  cases s <;> unfold against44 <;> infer_instance

private def oneReply44 (b : P41) (s : Side42) : Bool :=
  dirs.any (fun d => decide (ready44 (plus44 b d) ∧ against44 s d))

private def goodSeat44 (b : P41) : Bool :=
  !(decide (ready44 b)) || sides44.all (oneReply44 b)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedFive44 : (grid44 5).all goodSeat44=true := by decide +kernel

private theorem chooseFive44 {b : P41} (good : ready44 b) (S : Side42) :
    ∃ d∈dirs, ready44 (plus44 b d) ∧ against44 S d := by
  have bm : b∈grid44 5 := gridMem44 good.1 good.2.1 good.2.2.1 good.2.2.2.1
  have h : goodSeat44 b=true := List.all_eq_true.mp checkedFive44 b bm
  have allS : sides44.all (oneReply44 b)=true := by
    rw [goodSeat44,decide_eq_true good] at h
    exact h
  have member : S∈sides44 := by cases S <;> simp [sides44]
  have part : oneReply44 b S=true := List.all_eq_true.mp allS S member
  have yes : dirs.any (fun d => decide (ready44 (plus44 b d) ∧ against44 S d))=true := part
  obtain ⟨d,dd,ok⟩ := List.any_eq_true.mp yes
  exact ⟨d,dd,of_decide_eq_true ok⟩

private theorem rawDirs44 {d : P41} (h : d∈dirs) :
    -1≤d.1 ∧ d.1≤1 ∧ -1≤d.2 ∧ d.2≤1 ∧ d≠(0,0) := by
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def Five44 (L : ℤ) (b : P41) : Prop := ready44 (b.1-L,b.2-L)

local macro "geoFive44" : tactic =>
  `(tactic| (simp [Five44,Edge,OnBoard,KAdj,Apart,Free,DefenseLine,Prod.ext_iff,
      diag,turn43,abs_le] at * <;> omega))

theorem fiveDepth44 {n : ℕ} {L : ℤ} {b : P41}
    (board : (n:ℤ)=2*L+1) (p : Five44 L b) : Edge n (L-5) b := by geoFive44

theorem fiveFree44 {L : ℤ} {b : P41} (p : Five44 L b) : Free (checkQ43 L) b := by geoFive44

/-- The direction witness selected by the actual current White
King gives one legal Black reply in the finite central window. -/
theorem fiveReply44 {n : ℕ} {L : ℤ} {w b : P41}
    (board : (n:ℤ)=2*L+1) (big : 6≤L) (state : Five44 L b) (sep : Apart w b) :
    ∃ B, BMove n w (checkQ43 L) b B ∧ B≠checkQ43 L ∧ Five44 L B := by
  let p : P41 := (b.1-L,b.2-L)
  have good : ready44 p := state
  have seek (s : Side42) (works : ∀ d, against44 s d → Apart w (plus44 b d)) :
      ∃ B, BMove n w (checkQ43 L) b B ∧ B≠checkQ43 L ∧ Five44 L B := by
    obtain ⟨d,dd,h,e⟩ := chooseFive44 good s
    have dirs' := rawDirs44 dd
    let B := plus44 b d
    have pB : Five44 L B := by
      change ready44 (B.1-L,B.2-L)
      have eq : (B.1-L,B.2-L)=plus44 p d := by simp [B,p,Prod.ext_iff] <;> omega
      rw [eq]
      exact h
    have far := works d e
    have ob : OnBoard n B := by
      have ed := fiveDepth44 board pB
      simp [Edge,OnBoard] at ed ⊢
      omega
    have adj : KAdj b B := by simp [B,plus44,KAdj,abs_le,Prod.ext_iff] at dirs' ⊢; omega
    have far' : Apart B w := by
      dsimp [B] at far ⊢
      simp [Apart] at far ⊢
      omega
    refine ⟨B,⟨ob,adj,(pos41 far').1,(pos41 far').2,
      Or.inr (centre_not_attacked (fiveFree44 pB))⟩,?_ ,pB⟩
    intro eq
    exact fiveFree44 pB (by rw [eq]; exact Or.inl rfl)
  unfold Apart at sep
  rcases sep with left|right|down|up
  · exact seek .west (fun d h => by unfold against44 at h; geoFive44)
  · exact seek .east (fun d h => by unfold against44 at h; geoFive44)
  · exact seek .south (fun d h => by unfold against44 at h; geoFive44)
  · exact seek .north (fun d h => by unfold against44 at h; geoFive44)

private theorem fiveTurnSeat44 {n : ℕ} {L : ℤ} {b : P41}
    (board : (n:ℤ)=2*L+1) (x y : Bool) (h : Five44 L b) :
    Edge n (L-5) (turn43 n x y b) ∧
    Free (turn43 n x y (checkQ43 L)) (turn43 n x y b) ∧
    diag (turn43 n x y b)≤2*L+10 := by
  cases x <;> cases y <;> geoFive44

private theorem turnAdjFive44 {n : ℕ} {a b : P41} (x y : Bool) (adj : KAdj a b) :
    KAdj (turn43 n x y a) (turn43 n x y b) := by
  cases x <;> cases y <;> geoFive44

theorem fiveMount44 {n : ℕ} {L : ℤ} {b : P41}
    (board : (n:ℤ)=2*L+1) (big : 6≤L) (x y : Bool) (p : Five44 L b) :
    DiagPair n (L-5) (2*L+10) (turn43 n x y (checkQ43 L)) (turn43 n x y b) := by
  have sep : Apart (b.1+3,b.2) b := by geoFive44
  obtain ⟨a,r,_,q⟩ := fiveReply44 (w:=(b.1+3,b.2)) board big p sep
  obtain ⟨eb,fb,cb⟩ := fiveTurnSeat44 board x y p
  obtain ⟨ea,fa,ca⟩ := fiveTurnSeat44 board x y q
  exact ⟨turn43 n x y a,⟨eb,ea,turnAdjFive44 x y r.2.1,fb,fa⟩,cb,ca⟩

theorem namedFive44 {L : ℤ} : Five44 L (westSeat43 L) ∧ Five44 L (lip43 L) := by
  constructor <;> geoFive44

#print axioms fiveDepth44
#print axioms fiveReply44
#print axioms fiveMount44
end OMA.S_oeis_a225551.SolLower44
