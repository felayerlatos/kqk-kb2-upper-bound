import U94Gate

namespace OMA.S_oeis_a225551.SolUpper94
open KnightRun SolLower45
open EdgeBridge (After)

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

def entersBook94 (w q : P45) : Bool :=
  !(replies94 w q).isEmpty &&
    (replies94 w q).all (fun f => decide (f≠q) &&
      book94.any (fun c => decide (add45 f c.w=w ∧ add45 f c.q=q ∧ 3*f.2+c.p≤1)))

theorem checkedIngress94 {n k : ℕ} {z w q : P45}
    (high : 5≤z.2) (budget : 3*z.2+1≤(k:ℤ))
    (room : wide94 n (3*z.2+1).toNat (margin94+1) z)
    (cert : entersBook94 w q=true) :
    After n k (add45 z w) (add45 z q) z := by
  let J := (3*z.2+1).toNat
  have coe : (J:ℤ)=3*z.2+1 := by dsimp [J];omega
  have clock : J≤k := by omega
  have order : 4≤margin94 := by decide
  simp only [entersBook94,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,List.any_eq_true,
    decide_eq_true_eq] at cert
  refine ⟨?_,?_⟩
  · obtain ⟨f,h⟩ := List.exists_mem_of_ne_nil _ (by simpa using cert.1 : replies94 w q≠[])
    exact Or.inr ⟨add45 z f,replyShift94.mpr
      ⟨roomBoard94 room (by omega : (1:ℤ)≤(margin94+1:ℕ)) (by omega) (replyBox94 h),h⟩⟩
  · intro raw bm
    let f := (raw.1-z.1,raw.2-z.2)
    have eq : add45 z f=raw := by simp [f,add45,Prod.ext_iff]
    rw [←eq] at bm ⊢
    have mem := (replyShift94.mp bm).2
    have bbox := replyBox94 mem
    obtain ⟨nc,a,aMem,hW,hQ,pay⟩ := cert.2 f mem
    have remain : wide94 n J margin94 (add45 z f) := by
      change wide94 n J (margin94+1) z at room
      simp [wide94,box94,add45] at bbox room ⊢
      omega
    have h : 4≤(add45 z f).2 := by simp [add45,box94] at bbox ⊢;omega
    have b : 3*(add45 z f).2+a.p≤(J:ℤ) := by simp [add45];omega
    have tail := guideWin94 checkBook94 order guideFinish94 aMem h remain b
    exact ⟨fun eq=>nc (shiftEq94.mp eq),liftBudget
      (by simpa only [←shiftAssoc94,hW,hQ] using tail) clock⟩

/-- No new terminal table: the flank immediately finds the same
53-shape book when the king is zero, one, or two files to the west. -/
theorem flankGuide94 {n k : ℕ} {x y l : ℤ} (files : -2≤l ∧ l≤0)
    (high : 5≤y) (budget : 3*y+1≤(k:ℤ))
    (room : wide94 n (3*y+1).toNat (margin94+1) (x,y)) :
    After n k (x+l,y+2) (x+2,y+1) (x,y) := by
  have cert : entersBook94 (l,2) (2,1)=true := by
    have options : l= -2 ∨ l= -1 ∨ l=0 := by omega
    rcases options with rfl|rfl|rfl <;> decide
  exact checkedIngress94 high budget room cert

#print axioms checkedIngress94
#print axioms flankGuide94
end OMA.S_oeis_a225551.SolUpper94
