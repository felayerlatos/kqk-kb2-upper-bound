import U93Clock
import L88Clock

namespace OMA.S_oeis_a225551.SolUpper94
open KnightRun Shared SolLower1 SolLower42 SolLower45 SolLower88

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 5000000

/-- Five neighbor squares which hold or increase South depth. -/
def upperFan94 (b f : P45) : Prop :=
  f=(b.1-1,b.2) ∨ f=(b.1+1,b.2) ∨ f=(b.1-1,b.2+1) ∨ f=(b.1,b.2+1) ∨ f=(b.1+1,b.2+1)

/-- A Queen alone cannot cover the entire upper fan without being
capturable or occupying the Black King's own square. -/
theorem cannotCoverFan94 {q b : P45} (other : q≠b) :
    ∃ f,upperFan94 b f ∧ (f=q ∨ ¬DefenseLine q f) := by
  classical
  by_contra no
  have all (f) (fan : upperFan94 b f) : f≠q ∧ DefenseLine q f := by
    have lacks : ¬(f=q ∨ ¬DefenseLine q f) := fun h=>no ⟨f,fan,h⟩
    exact ⟨fun e=>lacks (Or.inl e),not_not.mp (fun h=>lacks (Or.inr h))⟩
  rcases b with ⟨x,y⟩
  rcases q with ⟨a,c⟩
  have L := all (x-1,y) (Or.inl rfl)
  have R := all (x+1,y) (Or.inr (Or.inl rfl))
  have NW := all (x-1,y+1) (Or.inr (Or.inr (Or.inl rfl)))
  have N := all (x,y+1) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have NE := all (x+1,y+1) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  simp [DefenseLine,Prod.ext_iff] at L R NW N NE other
  omega

/-- The supporting king has not reached the fan, so it does not
matter which legal re-placement of the Queen White chose. -/
theorem keepHeight94 {n : ℕ} {w q b : P45}
    (room : 1≤b.1 ∧ b.1+1<n ∧ 0≤b.2 ∧ b.2+1<n)
    (low : w.2+2≤b.2) (other : q≠b) :
    ∃ f,BMove n w q b f ∧ b.2≤f.2 := by
  obtain ⟨f,fan,safe⟩ := cannotCoverFan94 other
  refine ⟨f,⟨?_,?_,?_,?_,safe.imp id centre_not_attacked⟩,?_⟩ <;>
    rcases fan with f|f|f|f|f <;> rw [f] <;> simp [OnBoard,KAdj,Prod.ext_iff,abs_le] at * <;> omega

/-- Against any purported winning strategy, Black can hold its
height while the white King is at least two ranks below the fan.
This constructs one common line on the true remaining clock. -/
theorem holdPrefix94 {n k m : ℕ} {w q b : P45}
    (st : Start n w q b) (win : Win n k w q b) (clock : m≤k)
    (low : w.2+(m:ℤ)+2≤b.2)
    (room : (m:ℤ)≤b.1 ∧ b.1+m<n ∧ b.2+m<n) :
    ∃ W Q B, Start n W Q B ∧ Win n (k-m) W Q B ∧
      b.2≤B.2 ∧ b.2+(m:ℤ)≥B.2 ∧ b.1-(m:ℤ)≤B.1 ∧ B.1≤b.1+(m:ℤ) := by
  induction m generalizing k w q b with
  | zero => exact ⟨w,q,b,st,by simpa using win,by simp,by simp,by simp,by simp⟩
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨u,v,mv,_,all⟩ := win
      have wstep := whiteSide42 .north mv
      simp only [sideDist42] at wstep
      have other : v≠b := by
        rcases mv with king|queen
        · rw [king.1]
          exact st.2.2.2.2.1
        · exact queen.2.2.2.1
      have bOn := st.2.2.1
      simp only [OnBoard] at bOn
      obtain ⟨f,bm,height⟩ := keepHeight94 (n:=n) (w:=u) (q:=v) (b:=b)
        (by omega) (by omega) other
      obtain ⟨nc,tail⟩ := all f bm
      have step := bm.2.1
      simp only [KAdj,abs_le] at step
      obtain ⟨W,Q,B,next,remain,lo,hi,left,right⟩ :=
        ih (stepStart st mv bm nc) tail (by omega) (by omega) (by omega)
      exact ⟨W,Q,B,next,by simpa using remain,by omega,by omega,by omega,by omega⟩

/-- If South is the only possible kill edge, an initial low white
King forces a linear waiting cost before any Southward drop is
guaranteed. The other three edges are excluded on the SAME line. -/
theorem shallowKingLower94 {n k : ℕ} {w q b : P45}
    (size : 2≤n) (st : Start n w q b)
    (left : (k:ℤ)≤b.1) (right : b.1+k<(n:ℤ)) (top : b.2+k<(n:ℤ))
    (low : w.2+2≤b.2) (short : (k:ℤ)≤2*b.2-w.2-2) :
    ¬Win n k w q b := by
  intro win
  let M : ℕ := (b.2-w.2-2).toNat
  let m := min k M
  have mm : (M:ℤ)=b.2-w.2-2 := by dsimp [M];omega
  have km : m≤k := min_le_left _ _
  have gm : m≤M := min_le_right _ _
  obtain ⟨W,Q,B,legal,tail,hlo,hup,xlo,xup⟩ := holdPrefix94 st win km (by omega) (by omega)
  have clock : ((k-m:ℕ):ℤ)≤b.2 := by
    have base := st.2.2.1
    simp only [OnBoard] at base
    dsimp [m]
    by_cases lt : k≤M
    · rw [min_eq_left lt]
      omega
    · rw [min_eq_right (by omega : M≤k)]
      omega
  apply noLiveNoWin88 size legal ?_ tail
  intro s live
  cases s <;> simp only [Eligible42,sideDist42] at live <;> omega

/-- In the high row v-1, a clock D+v+10 requires D≥v-h-13
whenever the other three true edges are geometrically excluded. -/
theorem leadNecessary94 {n k : ℕ} {w q b : P45} {v D : ℤ}
    (size : 2≤n) (st : Start n w q b)
    (left : (k:ℤ)≤b.1) (right : b.1+k<(n:ℤ)) (top : b.2+k<(n:ℤ))
    (rank : b.2=v-1) (low : w.2+2≤b.2) (clock : (k:ℤ)=D+v+10)
    (win : Win n k w q b) : v-w.2-13≤D := by
  by_contra! h
  exact shallowKingLower94 size st left right top low (by omega) win

#print axioms cannotCoverFan94
#print axioms keepHeight94
#print axioms holdPrefix94
#print axioms shallowKingLower94
#print axioms leadNecessary94
end OMA.S_oeis_a225551.SolUpper94
