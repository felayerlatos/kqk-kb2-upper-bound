import U107Cycle

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolLower45 SolUpper100
open EdgeBridge (After)
set_option maxHeartbeats 11500000
set_option linter.unnecessarySeqFocus false

local macro "pv107" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,abs_le,Prod.ext_iff,se100] at * <;> omega))

/-- In the left-file box neither king can run below the marked file
during synchronization. This is stronger than an absolute drift bound
and is the useful gain from changing the queen's side before dropping. -/
theorem marchEast107 {n k : ℕ} {c r L low high : ℤ}
    (wall : 0≤c ∧ c+3<n ∧ 3≤r ∧ r<n) (L0 : 2≤L) (fence : low≤c+1)
    (receive : ∀ i x y, OnBoard n (i,r+1) → se100 n c r x y →
      low≤i ∧ low≤x ∧ i≤high ∧ x≤high → |i-x|≤L →
      Win n k (i,r+1) (c,r) (x,y))
    (m : ℕ) {i x y : ℤ} (wo : OnBoard n (i,r+1+(m:ℤ)))
    (inside : low≤i ∧ i≤high-m ∧ x≤high-m)
    (near : |i-x|≤L) (old : se100 n c r x y) :
    Win n (k+m) (i,r+1+(m:ℤ)) (c,r) (x,y) := by
  induction m generalizing i x y with
  | zero =>
    simp only [Nat.cast_zero,add_zero,sub_zero] at wo inside ⊢
    exact receive i x y wo old ⟨inside.1,by have x0:=old.2.1;omega,inside.2.1,inside.2.2⟩ near
  | succ m ih =>
    let j := pressFile100 i x
    have bounds : |j-i|≤1 ∧ min i x≤j ∧ j≤max i x := pressBounds107
    have m0 : 0≤min i x := le_min wo.1 old.1.1
    have m1 : max i x<n := max_lt wo.2.1 old.1.2.1
    have nw : OnBoard n (j,r+1+(m:ℤ)) := by pv107
    have wm : WMove n (i,r+1+((m+1:ℕ):ℤ)) (c,r) (x,y) (j,r+1+(m:ℤ)) (c,r) := by
      left
      pv107
    have above : r<r+1+(m:ℤ) := by omega
    obtain ⟨f,g,found⟩ := seLive100 wall old
    refine ⟨_,_,wm,Or.inr ⟨(f,g),(seReplies100 above old).2 found⟩,?_⟩
    rintro ⟨f,g⟩ bm
    obtain ⟨adj,b⟩ := (seReplies100 above old).1 bm
    have step : |x-f|≤1 := by simp [KAdj,abs_le] at adj ⊢;omega
    exact ⟨by pv107,ih nw (by simp [abs_le] at step;pv107)
      (pressLag107 L0 near step) b⟩

/-- The gateway uses one horizontal transfer to the other side of
the black king, one deep drop, and parallel royal pursuit. The
thresholds express real horizontal room and actual time, not n. -/
def pivotReady107 (n k : ℕ) (r j f g : ℤ) : Prop :=
  31≤n ∧ 3≤r ∧ r+1<n ∧ (k:ℤ)+16≤2*(n:ℤ) ∧ g+3≤r ∧
  3*(g+3)+20≤2*j ∧ 3*(g+3)+20≤2*(f-1) ∧
  g+23≤2*((n:ℤ)-1-max j f-r-2) ∧ r+g+43+lag107 j f≤(k:ℤ)

/-- Releases to the recurrence for *every* Black reply of the
preparatory recut and the long descent. The two opening queen turns
cost two in the same original clock. -/
theorem pivot107 {n k : ℕ} {r j c f g : ℤ}
    (W : OnBoard n (j,r+1)) (old : box107 n c r f g)
    (ready : pivotReady107 n k r j f g)
    (receive : ∀ {k' : ℕ} {a i F G : ℤ}, a≤r → bank107 4 n k' a i F →
      OnBoard n (i,a+1) → se100 n (f-2) a F G →
      Win n k' (i,a+1) (f-2,a) (F,G)) :
    Win n k (j,r+1) (c,r) (f,g) := by
  rcases ready with ⟨N,R,hr,top,deep,j0,f0,side,clock⟩
  have black := (boxInside107 old).1
  have gy := black.2.2.1
  have lg : 2≤lag107 j f := lagNonneg107
  have maxf : f≤max j f := le_max_right ..
  rw [show k=k-1+1 by omega]
  apply setLeft107 (by omega) old
  intro x y dx dy band
  by_cases level : r≤max 3 (y+2)
  · -- The actual reply is exactly two below the unchanged roof.
    -- Do not pay or perform a zero-distance queen move.
    have theta : r=g+3 := by
      simp [abs_le] at dy
      simp [max_def] at level
      split at level <;> omega
    have lx : f-1≤x ∧ x≤f+1 := by simp [abs_le] at dx;omega
    have d : lag107 j x≤lag107 j f+1 := by
      apply max_le (by omega)
      have lo : |j-f|≤lag107 j f := le_max_right ..
      simp [abs_le] at lo ⊢
      omega
    have box : bank107 4 n (k-1) r j x :=
      ⟨N,R,hr,by omega,by omega,by omega,by omega,by omega,by omega⟩
    exact receive (le_refl r) box W band
  let a := max 3 (y+2)
  have smaller : a<r := lt_of_not_ge level
  have roof : 3≤a ∧ a<r ∧ y≤a-2 ∧ a≤g+3 := by
    have yy := band.1.2.2.1
    simp [abs_le] at dy
    dsimp [a]
    simp [max_def]
    split <;> omega
  let m := (r-a).toNat
  have mm : (m:ℤ)=r-a := by dsimp [m];omega
  let pay := k-(m+2)
  have cash : (pay:ℤ)=(k:ℤ)-(r-a+2) := by dsimp [pay];omega
  have bill : k-1=pay+m+1 := by dsimp [pay];omega
  rw [bill]
  let u := f-2
  have qr : 0≤u ∧ u+3<n ∧ 3≤a ∧ a<n := by dsimp [u];omega
  have Q : WMove n (j,r+1) (u,r) (x,y) (j,r+1) (u,a) := by
    right
    refine ⟨rfl,by pv107,by pv107,by pv107,(0,-1),by decide,m,by omega,by pv107,?_⟩
    intro t lo hi e
    pv107
  refine ⟨_,_,Q,startSe107 qr (by omega) ⟨band.1,band.2.1,by omega⟩ (Or.inr (by omega)) ?_⟩
  intro X Y close pocket
  let low := min j (f-1)
  let high := max j f+(r-a+2)
  have low1 : low≤u+1 := by dsimp [low,u];omega
  have low2 : low≤j := by dsimp [low];omega
  have K : |j-X|≤lag107 j f+2 := by
    have b : |j-f|≤lag107 j f := le_max_right ..
    simp [KAdj,abs_le] at close dx b ⊢
    omega
  have file : j≤high-(m:ℤ) ∧ X≤high-(m:ℤ) := by
    have q : j≤max j f := le_max_left ..
    dsimp [high]
    simp [KAdj,abs_le] at close dx
    omega
  have hh : a+1+(m:ℤ)=r+1 := by omega
  have lbank : 3*a+20≤2*low := by dsimp [low];simp [min_def];split <;> omega
  have rbank : 3*a+20≤2*((n:ℤ)-1-high) := by dsimp [high];omega
  have T := marchEast107 (n:=n) (k:=pay) (c:=u) (r:=a) (L:=lag107 j f+2)
    (low:=low) (high:=high) qr (by omega) low1 (fun i F G w b s l => by
      have lg0 : lag107 i F≤lag107 j f+2 := max_le (by omega) l
      obtain ⟨a1,a2,b1,b2⟩ := s
      have B : bank107 4 n pay a i F :=
        ⟨N,roof.1,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
      exact receive (le_of_lt roof.2.1) B w b)
    m (i:=j) (x:=X) (y:=Y) (by rwa [hh]) ⟨low2,file.1,file.2⟩ K pocket
  simpa only [hh] using T

#print axioms marchEast107
#print axioms pivot107
end OMA.S_oeis_a225551.SolUpper107
