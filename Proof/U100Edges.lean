import U100Box

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun
open EdgeBridge (After)
set_option maxHeartbeats 7500000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

local macro "railGeo100" : tactic =>
  `(tactic| (simp [sw100,se100,OnBoard,KAdj,abs_le,Prod.ext_iff] at * <;> omega))

/-- In either orientation of the same contracted box, one diagonal
queen move hands true rank zero to the existing simultaneous rail chase. -/
theorem swingContact100 {n : ℕ} {s i h u v b : ℤ}
    (size : 4≤s ∧ 2*s+4≤n)
    (king : (i=s ∧ h=s+1) ∨ (i=s+1 ∧ h=s))
    (queen : u+v=2*s+4 ∧ 2≤v)
    (edge : 0≤b ∧ b≤s+3) :
    Win n (2*s-1).toNat (i,h) (u,v) (b,0) := by
  have wm : WMove n (i,h) (u,v) (b,0) (i,h) (2*s+3,1) := by
    right
    refine ⟨rfl,by railGeo100,by railGeo100,by railGeo100,
      (1,-1),by decide,(v-1).toNat,by omega,?_,?_⟩
    · railGeo100
    · intro j lo hi
      railGeo100
  have p := EdgeDeadline.landOnRail (k:=(2*s-2).toNat) wm (by omega) (by omega)
    (by intro f _;constructor <;> intro _ <;> omega)
  convert p using 1 <;> omega

theorem boxEdge100 {n : ℕ} {s x y : ℤ}
    (size : 4≤s ∧ 2*s+4≤n) (band : sw100 n (s+4) s x y) (edge : x=0 ∨ y=0) :
    Win n (2*s-1).toNat (s,s+1) (s+4,s) (x,y) := by
  rcases edge with rfl|rfl
  · have p := swingContact100 (i:=s+1) (h:=s) (u:=s) (v:=s+4) (b:=y)
      size (Or.inr ⟨rfl,rfl⟩) (by omega) (by railGeo100)
    simpa [Prod.swap] using swapWin p
  · exact swingContact100 size (Or.inl ⟨rfl,rfl⟩) (by omega) (by railGeo100)

/-- A genuine edge reached once the box has contracted is no longer a
rim obligation. Only positive-coordinate rim points and the given base
remain. The extra file for the rail is present after the first contraction. -/
theorem shrinkUntilEdgeOrRim100 {n base height : ℕ}
    (lower : 4≤base) (upper : base≤height) (size : 2*height+3≤n)
    (baseCase : ∀ x y, sw100 n ((base:ℤ)+4) base x y → 0<x → 0<y →
      Win n (2*base-1) ((base:ℤ),(base:ℤ)+1) ((base:ℤ)+4,base) (x,y))
    (edgeCase : ∀ j : ℕ, base<j → j≤height → ∀ x y, sw100 n ((j:ℤ)+4) j x y →
      0<x → 0<y → (x=(j:ℤ)+3 ∨ y=(j:ℤ)-1) →
      Win n (2*j-1) ((j:ℤ),(j:ℤ)+1) ((j:ℤ)+4,j) (x,y)) :
    ∀ x y, sw100 n ((height:ℤ)+4) height x y → (0<x ∧ 0<y ∨ 2*height+4≤n) →
      Win n (2*height-1) ((height:ℤ),(height:ℤ)+1) ((height:ℤ)+4,height) (x,y) := by
  induction height with
  | zero => omega
  | succ j ih =>
    intro x y band ready
    by_cases int : 0<x ∧ 0<y
    · by_cases same : j+1=base
      · simpa only [same] using baseCase x y (by simpa only [same] using band) int.1 int.2
      · by_cases edge : x=((j+1:ℕ):ℤ)+3 ∨ y=((j+1:ℕ):ℤ)-1
        · exact edgeCase (j+1) (by omega) (by omega) x y band int.1 int.2 edge
        · have ins : sw100 n (((j+1:ℕ):ℤ)+3) (((j+1:ℕ):ℤ)-1) x y := by railGeo100
          have out := diagonalShrink100 (s:=((j+1:ℕ):ℤ)) (k:=2*j-1) (by omega) ins (by
            intro f g inner
            have old := ih (by omega) (by omega) (fun z hb hj => edgeCase z hb (by omega))
              f g (by railGeo100) (Or.inr (by omega))
            convert old using 1 <;> simp [Prod.ext_iff] <;> omega)
          convert out using 1 <;> simp [Prod.ext_iff] <;> omega
    · have out := boxEdge100 (s:=((j+1:ℕ):ℤ))
        (by obtain h|h:=ready;exact (int h).elim;omega) band (by railGeo100)
      convert out using 1 <;> omega

/-- No uniform extension of the same queen launch over the top rim:
the two named central files allow a literal queen capture. -/
theorem westLaunchCapture100 {n : ℕ} {s d : ℤ}
    (size : 14≤s ∧ 2*s+3≤n) (tip : d=s+1 ∨ d=s+2) :
    WMove n (s+1,s) (s,s+4) (s-1,d) (s+1,s) (d-3,d+1) ∧
    BMove n (s+1,s) (d-3,d+1) (s-1,d) (d-3,d+1) ∧
    ∀ k, ¬ After n k (s+1,s) (d-3,d+1) (s-1,d) := by
  have q : WMove n (s+1,s) (s,s+4) (s-1,d) (s+1,s) (d-3,d+1) := by
    right
    refine ⟨rfl,by railGeo100,by railGeo100,by railGeo100,
      (-1,-1),by decide,(s-d+3).toNat,by omega,by railGeo100,?_⟩
    intro j lo hi
    railGeo100
  have m : BMove n (s+1,s) (d-3,d+1) (s-1,d) (d-3,d+1) :=
    ⟨by railGeo100,by railGeo100,by railGeo100,by railGeo100,Or.inl rfl⟩
  exact ⟨q,m,fun k h=>(h.2 _ m).1 rfl⟩

#print axioms swingContact100
#print axioms boxEdge100
#print axioms shrinkUntilEdgeOrRim100
#print axioms westLaunchCapture100
end OMA.S_oeis_a225551.SolUpper100

