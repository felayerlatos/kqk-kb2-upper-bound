import U94Splice

namespace OMA.S_oeis_a225551.SolUpper94
open KnightRun Shared SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92
open EdgeBridge (After near travel)
open private raiseRun94 copyRun94 join94 from U94Root
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 4200000

theorem moveLong94 {n k M : ℕ} {z : P45} {a : Guide94}
    (room : wide94 n k M z) (m : 5≤M) (y : 5≤z.2)
    (bu : box94 5 a.u) (bt : box94 5 a.t) (move : move94 a=true) :
    WMove n (add45 z a.w) (add45 z a.q) z (add45 z a.u) (add45 z a.t) := by
  have U := roomBoard94 room (by exact_mod_cast m) y bu
  have T := roomBoard94 room (by exact_mod_cast m) y bt
  simp only [move94,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    nearShift94 (z:=z),nearFalseShift94 (z:=z),travelShift94 (z:=z),shiftZero94] at move
  rcases move with ⟨⟨⟨eq,adj⟩,neq,no⟩,safe⟩|⟨⟨eq,nt,nb⟩,reach⟩
  · exact Or.inl ⟨by rw [eq], U,adj,fun e=>neq (shiftEq94.mp e),
      fun e=>no (shiftEq94.mp (e.trans (shiftZero94 z).symm)),safe⟩
  · exact Or.inr ⟨by rw [eq],T,fun e=>nt (shiftEq94.mp e),
      fun e=>nb (shiftEq94.mp (e.trans (shiftZero94 z).symm)),reach⟩

def longViable94 (book : List Guide94) (a : Guide94) : Bool :=
  (decide (0≤a.p ∧ box94 5 a.u ∧ box94 5 a.t) && move94 a) &&
  (!(replies94 a.u a.t).isEmpty &&
    (replies94 a.u a.t).all (fun f => decide (f≠a.t) && book.any (fun c => decide (follow94 a f c))))

theorem checkedLong94 {n k : ℕ} {z : P45} {a : Guide94} {kids : List Guide94} {H : ℤ}
    (H4 : 4≤H) (high : H+1≤z.2) (room : wide94 n k margin94 z)
    (pay : 3*z.2+a.p≤(k:ℤ)) (rule : longViable94 kids a=true)
    (tail : ∀ {j : ℕ} {s : P45} {c : Guide94}, c∈kids → H≤s.2 →
      wide94 n j margin94 s → 3*s.2+c.p≤(j:ℤ) →
      Win n j (add45 s c.w) (add45 s c.q) s) :
    Win n k (add45 z a.w) (add45 z a.q) z := by
  simp only [longViable94,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    List.all_eq_true,List.any_eq_true] at rule
  obtain ⟨⟨⟨nn,bu,bt⟩,move⟩,live,all⟩ := rule
  have order : 5≤margin94 := by decide
  cases k with
  | zero => omega
  | succ k =>
    refine ⟨_,_,moveLong94 room order (by omega) bu bt move,?_,?_⟩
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

def beforeCross94 (r V : ℕ) : Arm90 :=
  ⟨2*(r:ℤ)+4,(V:ℤ)+2,2*(r:ℤ)+11,(V:ℤ)+1,false⟩

/-- This is the precise predecessor of the raised line's last cross. -/
theorem beforeTrace94 {r V : ℕ} (high : 9≤V) (band : 3*V+10≤2*r) :
    let n := 4*r+15
    let a := earlyArm90 (2*r+8)
    RootLine38 n (0,0) (1,0) (((2*r+8:ℕ):ℤ),((2*r+8:ℕ):ℤ)) 4 0 a.w (1,0) a.b ∧
    WMove n a.w (1,0) a.b a.w a.q ∧
    WestTrace91 n (4*r+9-V) a (beforeCross94 r V) ∧
    upperT90 n=(4*r+14-V)+(2*r+V+6) := by
  dsimp only
  let n := 4*r+15
  let j := 2*r+9-V
  let b : Arm90 := ⟨2*(r:ℤ)+4,(V:ℤ)+2,2*(r:ℤ)+11,2*(r:ℤ)+10,false⟩
  have bEq : raise94 r V (2*r)=b := by
    simp [raise94,b,min_eq_right (show V-2≤2*r by omega)]
    omega
  have p : WestTrace91 n (2*r) (earlyArm90 (2*r+8)) b := by
    simpa only [bEq] using (raiseRun94 band (j:=2*r) (by omega))
  have after : copies94 j b=beforeCross94 r V := by
    simp [copies94,b,j,beforeCross94,Arm90.copy]
    omega
  have q : WestTrace91 n j b (beforeCross94 r V) := by
    rw [←after]
    apply copyRun94
    · rw [after]
      simp [b,beforeCross94,n]
      omega
    · rw [after]
      simp [b,beforeCross94]
      omega
  have both := join94 p q
  have total : 2*r+j=4*r+9-V := by dsimp [j];omega
  rw [total] at both
  have root := actualArmPrefix90 (n:=n) (t:=2*r+8) (by omega) (by dsimp [n]; omega)
  refine ⟨root.1,root.2,both,?_⟩
  simp [upperT90,n]
  omega

#print axioms checkedLong94
#print axioms beforeTrace94
end OMA.S_oeis_a225551.SolUpper94
