module
public import L10Hold
public import L10Queen
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower10
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

local macro "geoa" : tactic =>
  `(tactic| (simp [west,Frame4.transpose,tr,N,Free,Edge,OnBoard,DefenseLine,Apart,KAdj,abs_le,Prod.ext_iff] <;> omega))

private theorem shortAfterHold {s t : ℕ} {w b p : Pt}
    (h : Hold s t w b) (short : ShortWest p) :
    ∃ f, BMove (N s) w (place s p) b f ∧
      Fence s (west s) (s:ℤ) 0 (s:ℤ) (t+2) 2 w (place s p) f := by
  obtain ⟨near,_,seats,credit⟩ := h
  obtain ⟨y,name,lo,hi⟩ := short
  rcases seats with rfl|rfl
  · refine ⟨place s (0,y),replyOffRay (by geoa) (by geoa) (by geoa) (liftOff lo),
      ⟨by omega,by omega,⟨(west s).toFun (place s (0,y+1)),?_,?_,westOff lo,?_,?_,?_,westOff hi⟩,by geoa,by omega⟩⟩
    all_goals geoa
  · refine ⟨place s (0,y+1),replyOffRay (by geoa) (by geoa) (by geoa) (liftOff hi),
      ⟨by omega,by omega,⟨(west s).toFun (place s (0,y)),?_,?_,westOff hi,?_,?_,?_,westOff lo⟩,by geoa,by omega⟩⟩
    all_goals geoa

private theorem deepAfterHold {s t : ℕ} {w b p : Pt}
    (h : Hold s t w b) (shape : p=(0,1) ∨ p=(-2,5) ∨ p=(0,9)) :
    ∃ f, BMove (N s) w (place s p) b f ∧
      Fence s (west s) ((s:ℤ)+1) (-1) ((s:ℤ)+1) (t+2) 2 w (place s p) f := by
  obtain ⟨near,_,seats,credit⟩ := h
  rcases seats with rfl|rfl
  · rcases shape with rfl|rfl|rfl <;> exact
      ⟨place s (1,7),replyOffRay (by geoa) (by geoa) (by geoa) (by geoa),
        ⟨by omega,by omega,⟨(west s).toFun (place s (1,6)),by geoa⟩,by geoa,by omega⟩⟩
  · rcases shape with rfl|rfl|rfl <;> exact
      ⟨place s (1,6),replyOffRay (by geoa) (by geoa) (by geoa) (by geoa),
        ⟨by omega,by omega,⟨(west s).toFun (place s (1,7)),by geoa⟩,by geoa,by omega⟩⟩

private theorem rowFiveAfterHold {s t : ℕ} {w b p : Pt}
    (h : Hold s t w b) (shape : p=(2,5) ∨ p=(0,5)) :
    ∃ f, BMove (N s) w (place s p) b f ∧
      Fence s (west s) ((s:ℤ)+1) 0 (s:ℤ) (t+2) 2 w (place s p) f := by
  obtain ⟨near,_,seats,credit⟩ := h
  rcases seats with rfl|rfl
  · rcases shape with rfl|rfl <;> exact
      ⟨place s (1,7),replyOffRay (by geoa) (by geoa) (by geoa) (by geoa),
        ⟨by omega,by omega,⟨(west s).toFun (place s (1,8)),by geoa⟩,by geoa,by omega⟩⟩
  · rcases shape with rfl|rfl <;> exact
      ⟨place s (1,8),replyOffRay (by geoa) (by geoa) (by geoa) (by geoa),
        ⟨by omega,by omega,⟨(west s).toFun (place s (1,7)),by geoa⟩,by geoa,by omega⟩⟩

private theorem rowSevenAfterHold {s t : ℕ} {w b : Pt} (h : Hold s t w b) :
    BMove (N s) w (place s (2,7)) b (place s (0,6)) ∧
      Fence s (west s) ((s:ℤ)+1) 0 (s:ℤ) (t+2) 2 w (place s (2,7)) (place s (0,6)) := by
  obtain ⟨near,_,seats,credit⟩ := h
  rcases seats with rfl|rfl <;> exact
    ⟨replyOffRay (by geoa) (by geoa) (by geoa) (by geoa),
      ⟨by omega,by omega,⟨(west s).toFun (place s (1,5)),by geoa⟩,by geoa,by omega⟩⟩

/-- After arbitrary king-only delay in the bank, the first queen move
    may uncover the northwest ray. Both newly possible obstructions
    have actual west replies, at unchanged net-deficit bound. -/
theorem holdQueenExit {s t : ℕ} {w b Q : Pt}
    (h : Hold s t w b) (move : WMove (N s) w (Q0 s) b w Q) :
    ∃ f, BMove (N s) w Q b f ∧
      (Fence s (west s) (s:ℤ) 0 (s:ℤ) (t+2) 2 w Q f ∨
       Fence s (west s) ((s:ℤ)+1) 0 (s:ℤ) (t+2) 2 w Q f ∨
       Fence s (west s) ((s:ℤ)+1) (-1) ((s:ℤ)+1) (t+2) 2 w Q f) := by
  obtain ⟨p,eq⟩ := unTile (s,s) Q
  change Q=place s p at eq
  subst Q
  rcases queenRaySix move with ordinary|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨f,r,g⟩:=shortAfterHold h ordinary
    exact ⟨f,r,Or.inl g⟩
  · obtain ⟨f,r,g⟩:=deepAfterHold h (Or.inl rfl)
    exact ⟨f,r,Or.inr (Or.inr g)⟩
  · obtain ⟨f,r,g⟩:=rowFiveAfterHold h (Or.inl rfl)
    exact ⟨f,r,Or.inr (Or.inl g)⟩
  · obtain ⟨f,r,g⟩:=rowFiveAfterHold h (Or.inr rfl)
    exact ⟨f,r,Or.inr (Or.inl g)⟩
  · obtain ⟨f,r,g⟩:=deepAfterHold h (Or.inr (Or.inl rfl))
    exact ⟨f,r,Or.inr (Or.inr g)⟩
  · obtain ⟨r,g⟩:=rowSevenAfterHold h
    exact ⟨_,r,Or.inr (Or.inl g)⟩
  · obtain ⟨f,r,g⟩:=deepAfterHold h (Or.inr (Or.inr rfl))
    exact ⟨f,r,Or.inr (Or.inr g)⟩

#print axioms holdQueenExit
end OMA.S_oeis_a225551.SolLower10
