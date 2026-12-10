module
public import L8Ledger
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower8
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

abbrev place (s : ℤ) (p : P4) : P4 := tr s p.1 p.2

@[simp] theorem placeEq {s : ℤ} {a b : P4} : place s a=place s b ↔ a=b := by
  simp [tr,Prod.ext_iff]

private theorem unPlace (s : ℤ) (p : P4) : ∃ u, p=place s u :=
  ⟨(p.1-s,p.2-s),by simp [tr,Prod.ext_iff]⟩

private theorem placeAlong (s : ℤ) (q d : P4) (k : ℕ) :
    place s (EdgeBridge.along q d k)=EdgeBridge.along (place s q) d k := by
  simp [tr,EdgeBridge.along,add_assoc]

private theorem translatedSlide {s : ℤ} {blocked : P4 → Prop} {q b : P4} :
    Slide (fun p => blocked (place s p)) q b ↔ Slide blocked (place s q) (place s b) := by
  constructor
  · rintro ⟨d,hd,k,hk,e,h⟩
    refine ⟨d,hd,k,hk,?_,?_⟩
    · change place s b=EdgeBridge.along (place s q) d k
      rw [←placeAlong]
      exact congrArg (place s) e
    · intro j lo hi
      change ¬blocked (EdgeBridge.along (place s q) d j)
      rw [←placeAlong]
      exact h j lo hi
  · rintro ⟨d,hd,k,hk,e,h⟩
    refine ⟨d,hd,k,hk,?_,?_⟩
    · change place s b=EdgeBridge.along (place s q) d k at e
      rw [←placeAlong] at e
      exact placeEq.mp e
    · intro j lo hi
      change ¬blocked (place s (EdgeBridge.along q d j))
      rw [placeAlong]
      exact h j lo hi

private theorem atkRel {s : ℤ} {w q b : P4} :
    EdgeBridge.atk w q b=true ↔ Attacked (place s w) (place s q) (place s b) := by
  have raw : EdgeBridge.atk w q b=true ↔ Attacked w q b := by
    simpa [EdgeBridge.tr] using (EdgeBridge.atk_ok (a:=0) (w:=w) (q:=q) (s:=b))
  unfold Attacked Reach at raw ⊢
  exact raw.trans (by simpa only [placeEq] using
    (translatedSlide (s:=s) (blocked:=fun u => u=place s w) (q:=q) (b:=b)))

private theorem travelRel {s : ℤ} {w b q Q : P4} :
    EdgeBridge.travel w b q Q=true ↔
      Reach (fun u => u=place s w ∨ u=place s b) (place s q) (place s Q) := by
  have raw : EdgeBridge.travel w b q Q=true ↔ Reach (fun p => p=w ∨ p=b) q Q := by
    simpa [EdgeBridge.tr] using (EdgeBridge.travel_ok (a:=0) (w:=w) (b:=b) (q:=q) (s:=Q))
  unfold Reach at raw ⊢
  exact raw.trans (by simpa only [placeEq] using
    (translatedSlide (s:=s) (blocked:=fun u => u=place s w ∨ u=place s b) (q:=q) (b:=Q)))

private theorem nearRel {s : ℤ} {a b : P4} :
    EdgeBridge.near a b=true ↔ KAdj (place s a) (place s b) := by
  simp [EdgeBridge.near,KAdj,tr,Prod.ext_iff,abs_le] <;> omega

def winBox : StraightTurn.Window := ⟨0,8,8,false⟩

def localReplies (w q b : P4) : List P4 :=
  (EdgeBridge.neighbors b).filter (fun f => decide (f≠w) &&
    !EdgeBridge.near f w && (decide (f=q) || !EdgeBridge.atk w q f))

def intSeat (b : P4) : Bool :=
  decide (1≤b.1 ∧ b.1≤7 ∧ 1≤b.2 ∧ b.2≤7)

private theorem placeOn {s : ℕ} {p : P4} (h : StraightTurn.inside winBox p=true) :
    OnBoard (2*s+9) (place s p) := by
  change decide (0≤p.1 ∧ p.1≤8 ∧ 0≤p.2 ∧ p.2≤8)=true at h
  have box := of_decide_eq_true h
  simp only [OnBoard,tr,Prod.fst,Prod.snd,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega

theorem whiteRel {s : ℕ} {w q b W Q : P4}
    (ok : StraightTurn.whiteOK winBox w q b W Q=true) :
    WMove (2*s+9) (place s w) (place s q) (place s b) (place s W) (place s Q) := by
  simp only [StraightTurn.whiteOK,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true'] at ok
  simp only [WMove,placeEq,ne_eq,←nearRel,←travelRel]
  rcases ok with ⟨⟨⟨⟨e,on⟩,adj⟩,ne⟩,away⟩|⟨⟨⟨e,on⟩,ne⟩,ray⟩
  · exact Or.inl ⟨e,placeOn on,adj,ne.1,ne.2,by simpa using away⟩
  · exact Or.inr ⟨e,placeOn on,ne.1,ne.2,ray⟩

def RealReplies (s : ℕ) (w q b : P4) (f : P4) : Prop :=
  BMove (2*s+9) (place s w) (place s q) (place s b) f

theorem sameReplies {s : ℕ} {w q b f : P4} (interior : intSeat b=true) :
    RealReplies s w q b f ↔ ∃ u, u ∈ localReplies w q b ∧ f=place s u := by
  obtain ⟨u,rfl⟩ := unPlace (s:ℤ) f
  have inBoard (adj : KAdj (place s b) (place s u)) : OnBoard (2*s+9) (place s u) := by
    simp [intSeat] at interior
    simp [OnBoard,KAdj,abs_le,tr] at adj ⊢
    omega
  have localFit : RealReplies s w q b (place s u) ↔ u∈localReplies w q b := by
      unfold RealReplies
      simp only [BMove,localReplies,List.mem_filter,EdgeBridge.neighbor_ok,Bool.and_eq_true,
        decide_eq_true_eq,Bool.not_eq_true',Bool.or_eq_true,ne_eq,placeEq,←nearRel,←atkRel]
      constructor
      · rintro ⟨_,adj,ne,ka,safe⟩
        exact ⟨adj,⟨⟨ne,by simpa using ka⟩,safe.imp id (fun h => by simpa using h)⟩⟩
      · rintro ⟨adj,⟨⟨ne,ka⟩,safe⟩⟩
        exact ⟨inBoard (nearRel.mp adj),adj,ne,by simpa using ka,
          safe.imp id (fun h => by simpa using h)⟩
  constructor
  · intro h
    exact ⟨u,localFit.mp h,rfl⟩
  · rintro ⟨v,mem,eq⟩
    have e := placeEq.mp eq
    subst v
    exact localFit.mpr mem

theorem translatedDepth (s : ℕ) (p : P4) :
    trueDepth (2*s+9) (place s p)=(s:ℤ)+trueDepth 9 p := by
  simp only [trueDepth,tr,Prod.fst,Prod.snd,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [show 2*(s:ℤ)+9-1-((s:ℤ)+p.1)=(s:ℤ)+(8-p.1) by omega,
      show 2*(s:ℤ)+9-1-((s:ℤ)+p.2)=(s:ℤ)+(8-p.2) by omega]
  simp only [min_add_add_left,show (9:ℤ)-1=8 by decide]

theorem shiftedDebt (s j : ℕ) (p : P4) :
    pathDebt (center s) (place s p) j = pathDebt (4,4) p j := by
  unfold pathDebt
  rw [translatedSpread]
  simp only [spread]

#print axioms whiteRel
#print axioms sameReplies
#print axioms translatedDepth
#print axioms shiftedDebt
end OMA.S_oeis_a225551.SolLower8
