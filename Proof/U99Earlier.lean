import U99Low

namespace OMA.S_oeis_a225551.SolUpper99
open Shared SolLower45 SolUpper91 SolUpper94 SolUpper98
open EdgeBridge (After)
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

local macro "earlier99" : tactic =>
  `(tactic| (simp [northReach99,northBand99,northQ99,board98,OnBoard,KAdj,abs_le,
    Prod.ext_iff,DefenseLine] at * <;> omega))

/-- Stop one tempo before the disqualified automatic last King move.
Here the two North replies reach a single type of landing and hand
over the actual clock 2t−4 to a new strategy. -/
def northEarlyPort99 (t : ℕ) (bank : ℤ) : Prop :=
  ∀ x y : ℤ, bank+2≤x → x≤(t:ℤ)+1 → 3≤y → y≤(t:ℤ)-3 → x-y≠4 →
    Win (board98 t) (2*t-4) (((t-2:ℕ):ℤ),(t:ℤ)) ((t:ℤ)+2,(t:ℤ)-2) (x,y)

theorem northToEarlier99 {t : ℕ} {i : ℤ} (big : 16≤t)
    (near : i=-1 ∨ i=0) (tail : northEarlyPort99 t (i+4)) :
    Win (board98 t) (3*t-10) (4,4) (at98 t (2,0)) (at98 t (i,1)) := by
  have start : northReach99 t 4 (i+4) ((t:ℤ)+i) ((t:ℤ)+1) := by earlier99
  have all : ∀ x y, northReach99 t (t-2) (i+4) x y →
      Win (board98 t) (2*t-4) (((t-2:ℕ):ℤ),((t-2:ℕ):ℤ)) (northQ99 t) (x,y) := by
    intro x y h
    let d : ℤ := (2*(t:ℤ))-2-y
    have won := viewWin91 .north (tail x d
      (by earlier99) (by earlier99)
      (by dsimp [d];earlier99) (by dsimp [d];earlier99)
      (by dsimp [d];earlier99))
    convert won using 1 <;> simp [view91,DeepArrival.FileMirror.rot,Prod.swap,board98,northQ99,d] <;> omega
  have res := northEscortTo99 (s:=4) (d:=t-6) (stop:=t-2) (clock:=2*t-4) big
    (by decide) (by omega) (by omega) start all
  have time : 2*t-4+(t-6)=3*t-10 := by omega
  simpa [time,at98,add45,northQ99] using res

/-- All four check replies reduce to the one remaining earlier North
interface. The two South replies are already unconditional. -/
theorem commonSeatWinIf99 {t : ℕ} (big : 16≤t) (tail : northEarlyPort99 t 3) :
    Win (board98 t) (3*t-9) (4,4) (at98 t (2,1)) (at98 t (0,0)) := by
  have h := centerCheckLow98 big
  have east : northEarlyPort99 t 4 := by
    intro x y hx hi yl yr nd
    exact tail x y (by omega) hi yl yr nd
  rw [show 3*t-9=(3*t-10)+1 by omega]
  refine ⟨_,_,h.1,Or.inr ⟨at98 t (0,1),(h.2.1 _).2 (by decide)⟩,?_⟩
  intro z rep
  let f : P45 := (z.1-(t:ℤ),z.2-(t:ℤ))
  have eq : at98 t f=z := by simp [at98,add45,f,Prod.ext_iff]
  rw [←eq] at rep ⊢
  have ha := (h.2.1 f).1 rep
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with e|e|e|e <;> rw [e]
  · exact ⟨fun e => (by decide : ((0,1):P45)≠(2,0)) (shiftEq94.mp e),
      northToEarlier99 (i:=0) big (Or.inr rfl) east⟩
  · exact ⟨fun e => (by decide : ((0,-1):P45)≠(2,0)) (shiftEq94.mp e),centerDown99 big⟩
  · exact ⟨fun e => (by decide : ((-1,1):P45)≠(2,0)) (shiftEq94.mp e),
      northToEarlier99 (i:=-1) big (Or.inl rfl) tail⟩
  · exact ⟨fun e => (by decide : ((-1,-1):P45)≠(2,0)) (shiftEq94.mp e),h.2.2⟩

#print axioms northToEarlier99
#print axioms commonSeatWinIf99
end OMA.S_oeis_a225551.SolUpper99
