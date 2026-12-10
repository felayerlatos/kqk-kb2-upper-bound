import L81PumpCore

namespace OMA.S_oeis_a225551.SolLower81
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72
open private apart41 changed41 from L41Rebate
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def pay81 (F : R45) : R45 := fun s => F s-2

/-- A White forcing tree against the announced Bank contract.
A King reply must respect F. A Queen node proves every other
affordable price impossible at the actual residual horizon,
then admits every legal response at the new four-face price.
The horizon never restarts and the original M,R never change.
This tree is not a mating strategy. -/
inductive FeeGame81 (n : ℕ) (M R : R45) :
    ℕ → ℕ → ℕ → ℕ → R45 → P45 → P45 → P45 → Prop where
  | stop {k z p F w q b} : 1≤k → Bill68 M F R z p →
      FeeGame81 n M R 0 k z p F w q b
  | king {r k z p F w q b U} :
      WMove n w q b U q →
      (∀ f, BMove n U q b f → f≠q) →
      (∀ f, BMove n U q b f → floors45 n F f → FeeGame81 n M R r k z p F U q f) →
      FeeGame81 n M R r (k+1) z p F w q b
  | paid {r k z p F w q b Q a} :
      Block72 n k z p M F R w q Q b a →
      StockMount68 n k (pay81 F) w Q b →
      (∀ f, BMove n w Q b f → f≠Q) →
      (∀ f, BMove n w Q b f → floors45 n (pay81 F) f →
        FeeGame81 n M R r k (z+1) (p+1) (pay81 F) w Q f) →
      FeeGame81 n M R (r+1) (k+1) z p F w q b

/-- Every King node is nonvacuous on an admitted Keep history.
There is an actual continuation on the same clock with r new
Queen turns and all r charged. The final receipt is physical. -/
theorem FeeGame81.actual {n r k z p : ℕ} {M R F : R45} {w q b : P45}
    (g : FeeGame81 n M R r k z p F w q b)
    (hold : Keep45 n (floors45 n F) q k w b) :
    ∃ j rem w' q' b' H, j+r+rem=k ∧ 1≤rem ∧
      RootLine38 n w q b j r w' q' b' ∧
      Bill68 M H R (z+r) (p+r) ∧ Keep45 n (floors45 n H) q' rem w' b' := by
  induction g with
  | stop tm bill => exact ⟨0,_,_,_,_,_,by simp,tm,.nil,bill,hold⟩
  | @king r k z p F w q b U m nc all ih =>
    have K : KAdj w U ∧ U≠q ∧ Apart U b := by
      rcases m with km|qm
      · exact ⟨km.2.2.1,km.2.2.2.1,apart41 km.2.2.2.2.1 km.2.2.2.2.2⟩
      · exact (changed41 qm.2.2.2.2 rfl).elim
    obtain ⟨f,move,h⟩ := keepKing45 hold K.1 K.2.1 K.2.2
    have nq := nc f move
    have keep := h.resolve_left nq
    obtain ⟨j,T,w',q',b',H,t,rem,play,bill,phys⟩ := ih f move (keepAt45 keep) keep
    have tr := joinTrace70 (RootLine38.nil.king m move nq) play
    exact ⟨1+j,T,w',q',b',H,by omega,rem,by simpa only [Nat.zero_add] using tr,bill,phys⟩
  | @paid r k z p F w q b Q a block mount nc all ih =>
    obtain ⟨f,move,h⟩ := mount
    have nq := nc f move
    have keep := (h.resolve_left nq).1
    obtain ⟨j,T,w',q',b',H,t,rem,play,bill,phys⟩ := ih f move (keepAt45 keep) keep
    have m := block.1
    have different : Q≠q := by
      rcases m with km|qm
      · exact (km.2.2.1.1 rfl).elim
      · exact changed41 qm.2.2.2.2
    have tr := joinTrace70 (RootLine38.nil.queen m different move nq) play
    refine ⟨j,T,w',q',b',H,by omega,rem,?_,?_,phys⟩
    · simpa only [Nat.zero_add,Nat.add_zero,Nat.add_comm] using tr
    · have zz : z+(r+1)=z+1+r := by omega
      have pp : p+(r+1)=p+1+r := by omega
      rw [zz,pp]
      exact bill

theorem throughPush81 {n j Z P r minimal k : ℕ}
    {s : ℤ} {O w b : P45} {M R F : R45}
    (room : Room81 n O) (south : F .south=O.2-2)
    (path : Push81 s j w b) (enough : minimal+j≤k)
    (goal : ∀ i, minimal≤i →
      FeeGame81 n M R r i Z P F (add45 O (2*s,0)) (add45 O shapeQ81) (add45 O (2*s,-2))) :
    FeeGame81 n M R r k Z P F (add45 O w) (add45 O shapeQ81) (add45 O b) := by
  induction path generalizing k with
  | done j => exact goal k (by omega)
  | step on adj diff away menu next ih =>
    cases k with
    | zero => omega
    | succ k =>
      refine .king (enterRoomK81 room on adj diff away) ?_ ?_
      · intro f m h
        have mem := classifyLocal69 menu m
        apply rayMenuKeepsQueen81 menu mem
        rw [h,subAdd61]
      intro f m has
      have mem := classifyLocal69 menu m
      have atSouth := has .south
      have y : -2≤(sub45 O f).2 := by
        simp [sideDist42,sub45] at atSouth ⊢
        omega
      have more := ih (sub45 O f) mem y (k:=k) (by omega)
      simpa only [addSub61] using more

theorem rateAdded81 {z p r : ℕ} :
    4*((p+r:ℕ):ℤ)-3*((z+r:ℕ):ℤ)=(4*(p:ℤ)-3*(z:ℤ))+(r:ℤ) := by omega

#print axioms FeeGame81.actual
#print axioms throughPush81
#print axioms rateAdded81
end OMA.S_oeis_a225551.SolLower81
