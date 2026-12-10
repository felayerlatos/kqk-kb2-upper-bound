import U101Front

namespace OMA.S_oeis_a225551.SolUpper102
open KnightRun Shared SolLower45 SolUpper91 SolUpper98 SolUpper99 SolUpper100
open EdgeBridge (After tr)
set_option maxHeartbeats 9000000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

local macro "roofGeo102" : tactic =>
  `(tactic| (simp [se100,OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine] at * <;> omega))

/-- The shared true-edge receiver before the queen reset. Coordinates
are absolute on the real board, including the lateral cutoff. -/
def roofReceiver102 (n k : ℕ) (d u hi a : ℤ) : Prop :=
  ∀ i x y, x≤hi → x-1≤i → a+3≤i → i≤max (x+3) (a+3) →
    se100 n u (d+1) x y →
    Win n k (i,d+2) (u,d+1) (x,y)

/-- The same roof permits a checking entry or a quiet entry. With the
black file two clear of the queen, neither lets it capture the queen. -/
theorem startRoof102 {n k : ℕ} {d u i h x y : ℤ}
    (wall : 0≤u ∧ u+3<n ∧ 3≤d+1 ∧ d+1<n)
    (high : d+1<h) (room : u+2≤x ∧ y≤d) (on : OnBoard n (x,y))
    (tail : ∀ f g, KAdj (x,y) (f,g) → se100 n u (d+1) f g →
      Win n k (i,h) (u,d+1) (f,g)) :
    After n k (i,h) (u,d+1) (x,y) := by
  refine ⟨?_,?_⟩
  · by_cases check : x+y=u+d+1
    · exact Or.inl (defense_attack_box (by roofGeo102) (by roofGeo102) (Or.inr (by roofGeo102)))
    · have start : se100 n u (d+1) x y := by roofGeo102
      obtain ⟨f,g,alive⟩ := seLive100 wall start
      exact Or.inr ⟨(f,g),(seReplies100 high start).2 alive⟩
  · rintro ⟨f,g⟩ ⟨on',adj,_,_,ray⟩
    have neq : (f,g)≠((u,d+1):ℤ×ℤ) := by roofGeo102
    have cut : ¬DefenseLine (u,d+1) (f,g) := fun a =>
      (ray.resolve_left neq) (defense_attack_box a neq (Or.inr (by roofGeo102)))
    exact ⟨neq,tail f g adj (by roofGeo102)⟩

/-- Only one tempo per level of king approach. The queen file is not
required to be the actual side wall in either application. -/
theorem trackRoof102 {n k : ℕ} {d u hi a : ℤ}
    (wall : 0≤u ∧ u+3<n ∧ 3≤d+1 ∧ d+1<n)
    (rest : roofReceiver102 n k d u hi a)
    (moves : ℕ) {i x y : ℤ}
    (on : OnBoard n (i,d+2+(moves:ℤ)))
    (wide : x≤hi-(moves:ℤ))
    (lo : x-1≤i) (trail : a+3+(moves:ℤ)≤i) (cap : i≤max (x+3) (a+3+(moves:ℤ)))
    (band : se100 n u (d+1) x y) :
    Win n (k+moves) (i,d+2+(moves:ℤ)) (u,d+1) (x,y) := by
  induction moves generalizing i x y with
  | zero =>
    simp only [Nat.cast_zero,add_zero,sub_zero] at wide trail cap ⊢
    exact rest i x y wide lo trail cap band
  | succ L ih =>
    let j : ℤ := pressFile100 i x
    have next (F : ℤ) (e : x-1≤F ∧ F≤x+1) :
        i-1≤j ∧ j≤i+1 ∧ min i x≤j ∧ j≤max i x ∧
        F-1≤j ∧ j≤max (F+3) (a+3+(L:ℤ)) :=
      pressOrCorner100 (l:=L) (d:=a) lo (by omega) e
    have ax := next x (by omega)
    have files : 0≤j ∧ j<n := by
      simp [OnBoard,se100] at on band
      have low : 0≤min i x := le_min on.1 band.1.1
      have high : max i x<n := max_lt on.2.1 band.1.2.1
      omega
    have nj : OnBoard n (j,d+2+(L:ℤ)) := by roofGeo102
    have wm : WMove n (i,d+2+((L+1:ℕ):ℤ)) (u,d+1) (x,y)
        (j,d+2+(L:ℤ)) (u,d+1) := by
      left
      roofGeo102
    have high : d+1<d+2+(L:ℤ) := by omega
    obtain ⟨f,g,alive⟩ := seLive100 wall band
    refine ⟨_,_,wm,Or.inr ⟨(f,g),(seReplies100 high band).2 alive⟩,?_⟩
    rintro ⟨F,G⟩ m
    obtain ⟨adj,nb⟩ := (seReplies100 high band).1 m
    have v := next F (by roofGeo102)
    exact ⟨by roofGeo102,ih nj (by roofGeo102) v.2.2.2.2.1 (by omega) v.2.2.2.2.2 nb⟩

/-- One paid reset into the old receiver, even if the queen is already
on that square (then a king step descends no further). -/
theorem resetRoof102 {n k : ℕ} {d u i x y : ℤ}
    (rank : d+2<n) (fit : Room91 n x ⟨-4,8,14⟩)
    (dx : -1≤i-x ∧ i-x≤3) (band : se100 n u (d+1) x y)
    (pay : (13+d).toNat≤k) (book : westDockSpec100 n d) :
    Win n (k+1) (i,d+2) (u,d+1) (x,y) := by
  have ready {j : ℤ} (off : -1≤j-x ∧ j-x≤3) :
      After n k (j,d+2) (x-2,d+1) (x,y) := by
    have p := book x (j-x) y fit off (by roofGeo102)
    simpa [tr,sub_eq_add_neg] using moreAfter91 p pay
  by_cases done : x-2=u
  · let j : ℤ := if i=x+3 then i-1 else i+1
    have offset : -1≤j-x ∧ j-x≤3 := by dsimp [j];split <;> omega
    have m : WMove n (i,d+2) (u,d+1) (x,y) (j,d+2) (u,d+1) := by
      have q := fit
      simp [Room91] at q
      left
      dsimp [j]
      split <;> roofGeo102
    have proof : After n k (j,d+2) (u,d+1) (x,y) := by
      simpa only [done] using ready offset
    exact ⟨_,_,m,proof⟩
  · have m : WMove n (i,d+2) (u,d+1) (x,y) (i,d+2) (x-2,d+1) := by
      have q := fit
      simp [Room91] at q
      right
      refine ⟨rfl,by roofGeo102,by roofGeo102,by roofGeo102,?_⟩
      by_cases left : x-2<u
      · refine ⟨(-1,0),by decide,(u-(x-2)).toNat,by omega,by roofGeo102,?_⟩
        intro j lo hi
        roofGeo102
      · refine ⟨(1,0),by decide,(x-2-u).toNat,by omega,by roofGeo102,?_⟩
        intro j lo hi
        roofGeo102
    exact ⟨_,_,m,ready dx⟩

#print axioms startRoof102
#print axioms trackRoof102
#print axioms resetRoof102
end OMA.S_oeis_a225551.SolUpper102

