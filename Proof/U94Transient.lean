import U94Root

namespace OMA.S_oeis_a225551.SolUpper94
open KnightRun SolLower45
open EdgeBridge (After)
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-- One acyclic feeder step; children may already belong to the
repeating book. The same branch pays both its step and its altitude. -/
theorem checkedLayer94 {n k : ℕ} {z : P45} {a : Guide94} {kids : List Guide94} {H : ℤ}
    (H4 : 4≤H) (high : H+1≤z.2) (room : wide94 n k margin94 z)
    (pay : 3*z.2+a.p≤(k:ℤ)) (rule : viable94 kids a=true)
    (tail : ∀ {j : ℕ} {s : P45} {c : Guide94}, c∈kids → H≤s.2 →
      wide94 n j margin94 s → 3*s.2+c.p≤(j:ℤ) →
      Win n j (add45 s c.w) (add45 s c.q) s) :
    Win n k (add45 z a.w) (add45 z a.q) z := by
  simp only [viable94,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    List.all_eq_true,List.any_eq_true] at rule
  obtain ⟨⟨⟨nn,bu,bt⟩,move⟩,live,all⟩ := rule
  have order : 4≤margin94 := by decide
  cases k with
  | zero => omega
  | succ k =>
    refine ⟨_,_,moveLegal94 room order (by omega) bu bt move,?_,?_⟩
    · obtain ⟨f,baseMem⟩ := List.exists_mem_of_ne_nil _ (by simpa using live : replies94 a.u a.t≠[])
      exact Or.inr ⟨add45 z f,replyShift94.mpr
        ⟨roomBoard94 room (by omega : (1:ℤ)≤margin94) (by omega) (replyBox94 baseMem),baseMem⟩⟩
    · intro raw bm
      let f := (raw.1-z.1,raw.2-z.2)
      have eq : add45 z f=raw := by simp [f,add45,Prod.ext_iff]
      rw [←eq] at bm ⊢
      have fm := (replyShift94.mp bm).2
      have bounds := replyBox94 fm
      obtain ⟨nc,c,cm,fw,fq,delta⟩ := all f fm
      have h : H≤(add45 z f).2 := by simp [add45,box94] at bounds ⊢; omega
      have left : 3*(add45 z f).2+c.p≤(k:ℤ) := by simp [add45];omega
      have p := tail cm h (keepRoom94 room bounds) left
      exact ⟨fun e=>nc (shiftEq94.mp e),by simpa only [←shiftAssoc94,fw,fq] using p⟩

def transientCheck94 (lead : ℤ) (w q : P45) (kids : List Guide94) : Bool :=
  !(replies94 w q).isEmpty &&
    (replies94 w q).all (fun f => decide (f≠q) &&
      kids.any (fun c => decide (add45 f c.w=w ∧ add45 f c.q=q ∧ 3*f.2+c.p≤lead)))

theorem transientGate94 {n k : ℕ} {z w q : P45} {H lead : ℤ} {kids : List Guide94}
    (four : 4≤H) (high : H+1≤z.2) (credit : 0≤lead)
    (room : wide94 n (3*z.2+lead).toNat (margin94+1) z)
    (pay : 3*z.2+lead≤(k:ℤ)) (rule : transientCheck94 lead w q kids=true)
    (tail : ∀ {j : ℕ} {s : P45} {c : Guide94}, c∈kids → H≤s.2 →
      wide94 n j margin94 s → 3*s.2+c.p≤(j:ℤ) →
      Win n j (add45 s c.w) (add45 s c.q) s) :
    After n k (add45 z w) (add45 z q) z := by
  let J := (3*z.2+lead).toNat
  have coe : (J:ℤ)=3*z.2+lead := by dsimp [J];omega
  have clock : J≤k := by omega
  have order : 4≤margin94 := by decide
  simp only [transientCheck94,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,List.any_eq_true,
    decide_eq_true_eq] at rule
  refine ⟨?_,?_⟩
  · obtain ⟨f,h⟩ := List.exists_mem_of_ne_nil _ (by simpa using rule.1 : replies94 w q≠[])
    exact Or.inr ⟨add45 z f,replyShift94.mpr
      ⟨roomBoard94 room (by omega : (1:ℤ)≤(margin94+1:ℕ)) (by omega) (replyBox94 h),h⟩⟩
  · intro raw bm
    let f := (raw.1-z.1,raw.2-z.2)
    have eq : add45 z f=raw := by simp [f,add45,Prod.ext_iff]
    rw [←eq] at bm ⊢
    have mem := (replyShift94.mp bm).2
    have bbox := replyBox94 mem
    obtain ⟨nc,a,aMem,hW,hQ,allowed⟩ := rule.2 f mem
    have remain : wide94 n J margin94 (add45 z f) := by
      change wide94 n J (margin94+1) z at room
      simp [wide94,box94,add45] at bbox room ⊢
      omega
    have h : H≤(add45 z f).2 := by simp [add45,box94] at bbox ⊢;omega
    have b : 3*(add45 z f).2+a.p≤(J:ℤ) := by simp [add45];omega
    have t := tail aMem h remain b
    exact ⟨fun eq=>nc (shiftEq94.mp eq),liftBudget
      (by simpa only [←shiftAssoc94,hW,hQ] using t) clock⟩

#print axioms checkedLayer94
#print axioms transientGate94
end OMA.S_oeis_a225551.SolUpper94
