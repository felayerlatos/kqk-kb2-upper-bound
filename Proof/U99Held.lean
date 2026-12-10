import U99Earlier

namespace OMA.S_oeis_a225551.SolUpper99
open KnightRun Shared SolLower45 SolUpper91 SolUpper98
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

local macro "held99" : tactic =>
  `(tactic| (simp [northReach99,northBand99,northQ99,board98,OnBoard,KAdj,abs_le,
    Prod.ext_iff,DefenseLine] at * <;> omega))

/-- In the still-separated North quadrant, the reply menu depends on
the white king's rank bound and not on its file. -/
theorem northFileMenu99 {t : ℕ} {i h x y f g : ℤ}
    (alt : h≤(t:ℤ)-1) (band : northBand99 t x y) :
    BMove (board98 t) (i,h) (northQ99 t) (x,y) (f,g) ↔
      KAdj (x,y) (f,g) ∧ northBand99 t f g := by
  constructor
  · rintro ⟨on,adj,_,_,safe⟩
    have off : (f,g)≠northQ99 t := by held99
    have nr : ¬DefenseLine (northQ99 t) (f,g) :=
      fun ray => (safe.resolve_left off)
        (centre_attack_leftBelow ray off (Or.inr (by held99)))
    exact ⟨adj,by held99⟩
  · rintro ⟨adj,p⟩
    exact ⟨p.1,adj,by held99,by held99,Or.inr (centre_not_attacked (by held99))⟩

/-- A second possible joint North interface. Its route parks one file
further west than the failed diagonal policy, at the same time. -/
def northHeldPort99 (t : ℕ) (bank : ℤ) : Prop :=
  ∀ x y : ℤ, bank+1≤x → x≤(t:ℤ)+1 → 2≤y → y≤(t:ℤ)-3 → x-y≠4 →
    Win (board98 t) (2*t-5) (((t-2:ℕ):ℤ),((t-1:ℕ):ℤ)) ((t:ℤ)+2,(t:ℤ)-2) (x,y)

theorem northHeldStep99 {t : ℕ} {bank x y : ℤ}
    (big : 16≤t) (curr : northReach99 t (t-2) bank x y) (tail : northHeldPort99 t bank) :
    Win (board98 t) (2*t-4) (((t-2:ℕ):ℤ),((t-2:ℕ):ℤ)) (northQ99 t) (x,y) := by
  have height : ((t-1:ℕ):ℤ)≤(t:ℤ)-1 := by omega
  have wm : WMove (board98 t) (((t-2:ℕ):ℤ),((t-2:ℕ):ℤ)) (northQ99 t) (x,y)
      (((t-2:ℕ):ℤ),((t-1:ℕ):ℤ)) (northQ99 t) := by
    left
    held99
  rw [show 2*t-4=(2*t-5)+1 by omega]
  refine ⟨_,_,wm,?_,?_⟩
  · obtain ⟨⟨f,g⟩,m⟩ := northLive99 big height curr.1
    have nb := (northKeep99 big height curr.1 m).1
    exact Or.inr ⟨(f,g),(northFileMenu99 height curr.1).2 ⟨m.2.1,nb⟩⟩
  · rintro ⟨f,g⟩ m
    obtain ⟨adj,band⟩ := (northFileMenu99 height curr.1).1 m
    let d : ℤ := 2*(t:ℤ)-2-g
    have win := tail f d (by held99) (by held99)
      (by dsimp [d];held99) (by dsimp [d];held99) (by dsimp [d];held99)
    have rotated := viewWin91 .north win
    refine ⟨by held99,?_⟩
    convert rotated using 1 <;> simp [view91,DeepArrival.FileMirror.rot,Prod.swap,board98,northQ99,d] <;> omega

theorem northHeldPaysEarlier99 {t : ℕ} {bank : ℤ}
    (big : 16≤t) (floor : 0≤bank) (tail : northHeldPort99 t bank) : northEarlyPort99 t bank := by
  intro x y a b c d e
  let h : ℤ := 2*(t:ℤ)-2-y
  have reach : northReach99 t (t-2) bank x h := by dsimp [h]; held99
  have p := viewWin91 .north (northHeldStep99 big reach tail)
  convert p using 1 <;> simp [view91,DeepArrival.FileMirror.rot,Prod.swap,board98,northQ99,h] <;> omega

theorem commonSeatWinHeldIf99 {t : ℕ} (big : 16≤t) (tail : northHeldPort99 t 3) :
    Win (board98 t) (3*t-9) (4,4) (at98 t (2,1)) (at98 t (0,0)) :=
  commonSeatWinIf99 big (northHeldPaysEarlier99 big (by decide) tail)

#print axioms northFileMenu99
#print axioms northHeldStep99
#print axioms commonSeatWinHeldIf99
end OMA.S_oeis_a225551.SolUpper99
