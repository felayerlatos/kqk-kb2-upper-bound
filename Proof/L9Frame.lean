module
public import L8Break
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower9
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower7 SolLower8
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def tile (o p : P4) : P4 := (o.1+p.1,o.2+p.2)

@[simp] theorem tileEq {o a b : P4} : tile o a=tile o b ↔ a=b := by
  simp [tile,Prod.ext_iff]

theorem unTile (o p : P4) : ∃ u, p=tile o u :=
  ⟨(p.1-o.1,p.2-o.2),by simp [tile,Prod.ext_iff]⟩

private theorem tileAlong (o q d : P4) (k : ℕ) :
    tile o (EdgeBridge.along q d k)=EdgeBridge.along (tile o q) d k := by
  simp [tile,EdgeBridge.along,add_assoc]

private theorem tileSlide {o : P4} {blocked : P4 → Prop} {q b : P4} :
    Slide (fun p => blocked (tile o p)) q b ↔ Slide blocked (tile o q) (tile o b) := by
  constructor
  · rintro ⟨d,hd,k,hk,e,h⟩
    refine ⟨d,hd,k,hk,?_,?_⟩
    · change tile o b=EdgeBridge.along (tile o q) d k
      rw [←tileAlong]
      exact congrArg (tile o) e
    · intro j lo hi
      change ¬blocked (EdgeBridge.along (tile o q) d j)
      rw [←tileAlong]
      exact h j lo hi
  · rintro ⟨d,hd,k,hk,e,h⟩
    refine ⟨d,hd,k,hk,?_,?_⟩
    · change tile o b=EdgeBridge.along (tile o q) d k at e
      rw [←tileAlong] at e
      exact tileEq.mp e
    · intro j lo hi
      change ¬blocked (tile o (EdgeBridge.along q d j))
      rw [tileAlong]
      exact h j lo hi

theorem tileAtk {o w q b : P4} :
    EdgeBridge.atk w q b=true ↔ Attacked (tile o w) (tile o q) (tile o b) := by
  have raw : EdgeBridge.atk w q b=true ↔ Attacked w q b := by
    simpa [EdgeBridge.tr] using (EdgeBridge.atk_ok (a:=0) (w:=w) (q:=q) (s:=b))
  unfold Attacked Reach at raw ⊢
  exact raw.trans (by simpa only [tileEq] using
    (tileSlide (o:=o) (blocked:=fun u => u=tile o w) (q:=q) (b:=b)))

private theorem tileTravel {o w b q Q : P4} :
    EdgeBridge.travel w b q Q=true ↔
      Reach (fun u => u=tile o w ∨ u=tile o b) (tile o q) (tile o Q) := by
  have raw : EdgeBridge.travel w b q Q=true ↔ Reach (fun p => p=w ∨ p=b) q Q := by
    simpa [EdgeBridge.tr] using (EdgeBridge.travel_ok (a:=0) (w:=w) (b:=b) (q:=q) (s:=Q))
  unfold Reach at raw ⊢
  exact raw.trans (by simpa only [tileEq] using
    (tileSlide (o:=o) (blocked:=fun u => u=tile o w ∨ u=tile o b) (q:=q) (b:=Q)))

private theorem tileNear {o a b : P4} :
    EdgeBridge.near a b=true ↔ KAdj (tile o a) (tile o b) := by
  simp [EdgeBridge.near,KAdj,tile,Prod.ext_iff,abs_le] <;> omega

def motifBox : StraightTurn.Window := ⟨-3,3,5,false⟩

theorem tileWhite {n : ℕ} {o w q b W Q : P4}
    (king : OnBoard n (tile o W)) (queen : OnBoard n (tile o Q))
    (ok : StraightTurn.whiteOK motifBox w q b W Q=true) :
    WMove n (tile o w) (tile o q) (tile o b) (tile o W) (tile o Q) := by
  simp only [StraightTurn.whiteOK,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true'] at ok
  simp only [WMove,tileEq,ne_eq,←tileNear,←tileTravel]
  rcases ok with ⟨⟨⟨⟨e,_⟩,adj⟩,ne⟩,away⟩|⟨⟨⟨e,_⟩,ne⟩,ray⟩
  · exact Or.inl ⟨e,king,adj,ne.1,ne.2,by simpa using away⟩
  · exact Or.inr ⟨e,queen,ne.1,ne.2,ray⟩

theorem tileBlack {n : ℕ} {o w q b f : P4} :
    BMove n (tile o w) (tile o q) (tile o b) (tile o f) ↔
      OnBoard n (tile o f) ∧ f∈localReplies w q b := by
  simp only [BMove,localReplies,List.mem_filter,EdgeBridge.neighbor_ok,Bool.and_eq_true,
    decide_eq_true_eq,Bool.not_eq_true',Bool.or_eq_true,ne_eq,tileEq,←tileNear,←tileAtk]
  constructor
  · rintro ⟨on,adj,ne,ka,safe⟩
    exact ⟨on,adj,⟨⟨ne,by simpa using ka⟩,safe.imp id (fun h => by simpa using h)⟩⟩
  · rintro ⟨on,adj,⟨⟨ne,ka⟩,safe⟩⟩
    exact ⟨on,adj,ne,by simpa using ka,safe.imp id (fun h => by simpa using h)⟩

theorem realTileReplies {n : ℕ} {o w q b F : P4} :
    BMove n (tile o w) (tile o q) (tile o b) F ↔
      ∃ f, f∈localReplies w q b ∧ F=tile o f ∧ OnBoard n F := by
  obtain ⟨u,rfl⟩ := unTile o F
  constructor
  · intro r
    obtain ⟨on,mem⟩ := tileBlack.mp r
    exact ⟨u,mem,rfl,on⟩
  · rintro ⟨f,mem,eq,on⟩
    have e := tileEq.mp eq
    subst f
    exact tileBlack.mpr ⟨on,mem⟩

#print axioms tileWhite
#print axioms tileBlack
#print axioms realTileReplies
end OMA.S_oeis_a225551.SolLower9
