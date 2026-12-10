import U94Finish

namespace OMA.S_oeis_a225551.SolUpper94
open KnightRun StraightTurn SolLower45 SolUpper91 SolUpper92 SolUpper93
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false


/-- The White King is two ranks north; this fixed local formation
escorts from any height to the real South edge. No far edge is borrowed. -/
theorem highGuide94 {n y k : ℕ} {x : ℤ} (high : 5≤y) (budget : 3*y+1≤k)
    (room : wide94 n (3*y+1) (margin94+1) (x,(y:ℤ))) :
    After n k (x,(y:ℤ)+2) (x+2,(y:ℤ)+1) (x,(y:ℤ)) := by
  let s : P45 := (x,(y:ℤ))
  have sw : (x,(y:ℤ)+2)=add45 s (0,2) := by simp [s,add45]
  have sq : (x+2,(y:ℤ)+1)=add45 s (2,1) := by rfl
  rw [sw,sq]
  change After n k (add45 s (0,2)) (add45 s (2,1)) s
  have order : 4≤margin94 := by decide
  have listed : replies94 (0,2) (2,1) = [(-1,0),(1,-1),(-1,-1)] := by decide
  refine ⟨?_,?_⟩
  · have mem : (-1,0)∈replies94 (0,2) (2,1) := by rw [listed]; simp
    exact Or.inr ⟨add45 s (-1,0),replyShift94.mpr
      ⟨roomBoard94 room (by omega : (1:ℤ)≤(margin94+1:ℕ)) (by dsimp [s]; omega) (by decide),mem⟩⟩
  · intro raw move
    let f := (raw.1-s.1,raw.2-s.2)
    have eq : add45 s f=raw := by simp [f,add45,Prod.ext_iff]
    rw [←eq] at move ⊢
    have mem := (replyShift94.mp move).2
    have bbox := replyBox94 mem
    have safe : wide94 n (3*y+1) margin94 (add45 s f) := by
      simp [s,wide94,box94,add45] at room bbox ⊢
      omega
    have y4 : 4≤(add45 s f).2 := by simp [s,add45,box94] at bbox ⊢;omega
    rw [listed] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with ff|ff|ff
    · have agreeW : add45 (-1,0) row94_51m.w=(0,2) := by decide
      have agreeQ : add45 (-1,0) row94_51m.q=(2,1) := by decide
      have aMem : row94_51m∈book94 := by decide
      rw [ff] at safe y4 ⊢
      have cPay : 3*(add45 s (-1,0)).2+row94_51m.p≤((3*y+1:ℕ):ℤ) := by simp [row94_51m,s,add45] <;> omega
      refine ⟨fun e=> (by decide : (-1,0) ≠ ((2,1):P45)) (shiftEq94.mp e),?_⟩
      have win := guideWin94 checkBook94 order guideFinish94 aMem y4 safe cPay
      exact liftBudget (by simpa only [←shiftAssoc94,agreeW,agreeQ] using win) budget
    · have agreeW : add45 (1,-1) row94_52.w=(0,2) := by decide
      have agreeQ : add45 (1,-1) row94_52.q=(2,1) := by decide
      have aMem : row94_52∈book94 := by decide
      rw [ff] at safe y4 ⊢
      have cPay : 3*(add45 s (1,-1)).2+row94_52.p≤((3*y+1:ℕ):ℤ) := by simp [row94_52,s,add45] <;> omega
      refine ⟨fun e=> (by decide : (1,-1) ≠ ((2,1):P45)) (shiftEq94.mp e),?_⟩
      have win := guideWin94 checkBook94 order guideFinish94 aMem y4 safe cPay
      exact liftBudget (by simpa only [←shiftAssoc94,agreeW,agreeQ] using win) budget
    · have agreeW : add45 (-1,-1) row94_0m.w=(0,2) := by decide
      have agreeQ : add45 (-1,-1) row94_0m.q=(2,1) := by decide
      have aMem : row94_0m∈book94 := by decide
      rw [ff] at safe y4 ⊢
      have cPay : 3*(add45 s (-1,-1)).2+row94_0m.p≤((3*y+1:ℕ):ℤ) := by simp [row94_0m,s,add45] <;> omega
      refine ⟨fun e=> (by decide : (-1,-1) ≠ ((2,1):P45)) (shiftEq94.mp e),?_⟩
      have win := guideWin94 checkBook94 order guideFinish94 aMem y4 safe cPay
      exact liftBudget (by simpa only [←shiftAssoc94,agreeW,agreeQ] using win) budget

#print axioms highGuide94

end OMA.S_oeis_a225551.SolUpper94
