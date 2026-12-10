import U99Held

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun Shared SolLower45 SolUpper98 SolUpper99
open EdgeBridge (After)
set_option maxHeartbeats 7500000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def sw100 (n : ℕ) (u v x y : ℤ) : Prop :=
  OnBoard n (x,y) ∧ x<u ∧ y<v ∧ x-y≠u-v

def se100 (n : ℕ) (u v x y : ℤ) : Prop :=
  OnBoard n (x,y) ∧ u<x ∧ y<v ∧ x+y≠u+v

local macro "boxGeo100" : tactic =>
  `(tactic| (simp [sw100,se100,OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine] at * <;> omega))

/-- With the supporting king above the queen's roof neither wall nor
the interior diagonal has a hole. The actual board supplies the floor. -/
theorem swReplies100 {n : ℕ} {i h u v x y f g : ℤ} (above : v<h)
    (band : sw100 n u v x y) :
    BMove n (i,h) (u,v) (x,y) (f,g) ↔ KAdj (x,y) (f,g) ∧ sw100 n u v f g := by
  constructor
  · rintro ⟨on,adj,_,_,safe⟩
    have off : (f,g)≠((u,v):P45) := by boxGeo100
    have nr : ¬DefenseLine (u,v) (f,g) := fun ray =>
      (safe.resolve_left off) (defense_attack_box ray off (Or.inr (by boxGeo100)))
    exact ⟨adj,by boxGeo100⟩
  · rintro ⟨adj,c⟩
    exact ⟨c.1,adj,by boxGeo100,by boxGeo100,Or.inr (centre_not_attacked (by boxGeo100))⟩

theorem seReplies100 {n : ℕ} {i h u v x y f g : ℤ} (above : v<h)
    (band : se100 n u v x y) :
    BMove n (i,h) (u,v) (x,y) (f,g) ↔ KAdj (x,y) (f,g) ∧ se100 n u v f g := by
  constructor
  · rintro ⟨on,adj,_,_,safe⟩
    have off : (f,g)≠((u,v):P45) := by boxGeo100
    have nr : ¬DefenseLine (u,v) (f,g) := fun ray =>
      (safe.resolve_left off) (defense_attack_box ray off (Or.inr (by boxGeo100)))
    exact ⟨adj,by boxGeo100⟩
  · rintro ⟨adj,c⟩
    exact ⟨c.1,adj,by boxGeo100,by boxGeo100,Or.inr (centre_not_attacked (by boxGeo100))⟩

theorem swLive100 {n : ℕ} {u v x y : ℤ}
    (sz : 3≤u ∧ 3≤v ∧ u<n ∧ v<n) (band : sw100 n u v x y) :
    ∃ f g, KAdj (x,y) (f,g) ∧ sw100 n u v f g := by
  by_cases nw : x+1<u ∧ y+1<v
  · exact ⟨x+1,y+1,by boxGeo100⟩
  by_cases se : 0<x ∧ 0<y
  · exact ⟨x-1,y-1,by boxGeo100⟩
  by_cases col : x=0
  · exact ⟨x+1,y,by boxGeo100⟩
  · exact ⟨x-1,y,by boxGeo100⟩

theorem seLive100 {n : ℕ} {u v x y : ℤ}
    (sz : 0≤u ∧ u+3<n ∧ 3≤v ∧ v<n) (band : se100 n u v x y) :
    ∃ f g, KAdj (x,y) (f,g) ∧ se100 n u v f g := by
  by_cases nw : u+1<x ∧ y+1<v
  · exact ⟨x-1,y+1,by boxGeo100⟩
  by_cases se : x+1<n ∧ 0<y
  · exact ⟨x+1,y-1,by boxGeo100⟩
  by_cases col : x=u+1
  · exact ⟨x+1,y,by boxGeo100⟩
  · exact ⟨x-1,y,by boxGeo100⟩

theorem swAfter100 {n k : ℕ} {i h u v x y : ℤ} (above : v<h)
    (sz : 3≤u ∧ 3≤v ∧ u<n ∧ v<n) (band : sw100 n u v x y)
    (rest : ∀ f g, sw100 n u v f g → Win n k (i,h) (u,v) (f,g)) :
    After n k (i,h) (u,v) (x,y) := by
  obtain ⟨f,g,c⟩ := swLive100 sz band
  refine ⟨Or.inr ⟨(f,g),(swReplies100 above band).2 c⟩,?_⟩
  rintro ⟨F,G⟩ move
  have nb := ((swReplies100 above band).1 move).2
  exact ⟨by boxGeo100,rest F G nb⟩

/-- One Queen move shrinks both coordinates and one King move catches
up in both coordinates. The inward pair uses two moves exactly. -/
theorem diagonalShrink100 {n k : ℕ} {s x y : ℤ}
    (size : 4≤s ∧ 2*s+3≤n)
    (inside : sw100 n (s+3) (s-1) x y)
    (tail : ∀ f g, sw100 n (s+3) (s-1) f g →
       Win n k (s-1,s) (s+3,s-1) (f,g)) :
    Win n (k+1+1) (s,s+1) (s+4,s) (x,y) := by
  have queen : WMove n (s,s+1) (s+4,s) (x,y) (s,s+1) (s+3,s-1) := by
    right
    exact ⟨rfl,by boxGeo100,by boxGeo100,by boxGeo100,
      (-1,-1),by decide,1,by decide,by boxGeo100,by intro j lo hi;omega⟩
  refine ⟨_,_,queen,swAfter100 (by omega) (by omega) inside ?_⟩
  intro f g band
  have king : WMove n (s,s+1) (s+3,s-1) (f,g) (s-1,s) (s+3,s-1) := by
    left
    boxGeo100
  exact ⟨_,_,king,swAfter100 (by omega) (by omega) band tail⟩

/-- Once the first rim and a small base have proofs, no interior
height-by-height proofs are needed. The actual board never shrinks. -/
theorem shrinkToRim100 {n base height : ℕ}
    (lower : 3≤base) (upper : base≤height) (size : 2*height+3≤n)
    (baseCase : ∀ x y, sw100 n ((base:ℤ)+4) base x y →
      Win n (2*base-1) ((base:ℤ),(base:ℤ)+1) ((base:ℤ)+4,base) (x,y))
    (edgeCase : ∀ j : ℕ, base<j → j≤height → ∀ x y, sw100 n ((j:ℤ)+4) j x y →
      (x=(j:ℤ)+3 ∨ y=(j:ℤ)-1) →
      Win n (2*j-1) ((j:ℤ),(j:ℤ)+1) ((j:ℤ)+4,j) (x,y)) :
    ∀ x y, sw100 n ((height:ℤ)+4) height x y →
      Win n (2*height-1) ((height:ℤ),(height:ℤ)+1) ((height:ℤ)+4,height) (x,y) := by
  induction height with
  | zero => omega
  | succ j ih =>
    intro x y band
    by_cases same : j+1=base
    · simpa only [same] using baseCase x y (by simpa only [same] using band)
    by_cases edge : x=((j+1:ℕ):ℤ)+3 ∨ y=((j+1:ℕ):ℤ)-1
    · exact edgeCase (j+1) (by omega) (by omega) x y band edge
    · have ins : sw100 n (((j+1:ℕ):ℤ)+3) (((j+1:ℕ):ℤ)-1) x y := by
        boxGeo100
      have out := diagonalShrink100 (s:=((j+1:ℕ):ℤ)) (k:=2*j-1)
        (by omega) ins (by
          intro f g inner
          have old := ih (by omega) (by omega)
            (fun z hb hj => edgeCase z hb (by omega)) f g (by boxGeo100)
          convert old using 1 <;> simp [Prod.ext_iff] <;> omega)
      convert out using 1 <;> simp [Prod.ext_iff] <;> omega

#print axioms swReplies100
#print axioms seReplies100
#print axioms diagonalShrink100
#print axioms shrinkToRim100
end OMA.S_oeis_a225551.SolUpper100
