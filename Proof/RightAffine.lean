import RecoveryFloorFrame

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun SolUpper110 NearWestTrial
open EdgeBridge (After atk)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 26000000
set_option maxRecDepth 15000

def rightAffineRoom (n : ℕ) (x y : ℤ) (r : Floor) : Prop :=
  75≤n ∧ r.west≤x ∧ x+r.east≤n ∧ r.y≤y ∧ y+r.south≤n

def linkRightAffine (D : ReadFloor) (N : ℕ) (r : Floor) (f : P) : Prop :=
  let i := r.next (slot110 f)
  let a := D i
  f≠r.v ∧ i<N ∧ (a.rank:ℤ)+1+2*f.2≤r.rank ∧ a.y-f.2≤r.y ∧
    a.w=minus110 r.u f ∧ a.q=minus110 r.v f ∧
    a.west-f.1≤r.west ∧ a.east+f.1≤r.east ∧ a.south+f.2≤r.south

instance (D : ReadFloor) (N : ℕ) (r : Floor) (f : P) : Decidable (linkRightAffine D N r f) := by unfold linkRightAffine;infer_instance

def proofRightAffine (D : ReadFloor) (N : ℕ) (r : Floor) : Bool :=
  if r.tag≤1 then
    decide (1≤r.west ∧ 2≤r.east ∧ 1≤r.y ∧ 2≤r.south ∧ fitsFloor r r.u ∧ fitsFloor r r.v) &&
    (if r.tag=1 then decide (r.q.1=10 ∧ r.u=r.w ∧ 2≤r.w.2 ∧ (r.q.2≠0 ∧ r.q.2≠r.w.2) ∧ r.v.2=r.q.2 ∧ r.v.1<10)
      else geomWhite110 r.w r.q zero110 r.u r.v) &&
    (let xs := modMenu r.u r.v
     (atk r.u r.v zero110 || !xs.isEmpty) && xs.all fun f=>decide (linkRightAffine D N r f))
  else
    decide (7≤r.west ∧ 8≤r.east ∧ 7≤r.y ∧ 8≤r.south ∧
      modLeaf (r.rank:ℤ) r.w r.q (decide (r.raw%2=1)) (r.raw/2))

theorem rightFloorAcross {n : ℕ} {x y c p f : ℤ} {w : P}
    (qb : OnBoard n (shift110 x y (f,p))) (wk : 2≤w.2) (below : p≠0 ∧ p≠w.2) (moves : f<c) :
    WMove n (shift110 x y w) (shift110 x y (c,p)) (shift110 x y zero110)
      (shift110 x y w) (shift110 x y (f,p)) := by
  right
  refine ⟨rfl,qb,?_,?_,(-1,0),by decide,(c-f).toNat,by omega,?_,?_⟩
  · intro e
    have t := congrArg Prod.snd (shiftInj110.mp e)
    dsimp at t
    omega
  · intro e
    have t := congrArg Prod.snd (shiftInj110.mp e)
    simp [zero110] at t
    omega
  · simp [shift110,Prod.ext_iff] <;> omega
  · intro j lo hi
    simp [shift110,Prod.ext_iff,zero110]
    omega

theorem rightAffineTransfer (D : ReadFloor) (N : ℕ) (all : ∀ i<N, proofRightAffine D N (D i)=true) :
    ∀ k : ℕ, ∀ {n i : ℕ} {x y z : ℤ}, i<N → 2*y+(D i).rank≤(k:ℤ) → k≤n-3 →
      rightAffineRoom n x y (D i) → 0≤z → ((D i).tag≠1 → z=0) →
      Win n k (shift110 x y (D i).w)
        (shift110 x y ((D i).q.1+z,(D i).q.2)) (shift110 x y zero110) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n i x y z idx rk cap R zz z0
    let r := D i
    change 2*y+(r.rank:ℤ)≤(k:ℤ) at rk
    change (r.tag≠1 → z=0) at z0
    change Win n k (shift110 x y r.w) (shift110 x y (r.q.1+z,r.q.2)) (shift110 x y zero110)
    have pass := all i idx
    change proofRightAffine D N r=true at pass
    change rightAffineRoom n x y r at R
    unfold rightAffineRoom at R
    by_cases step : r.tag≤1
    · simp only [proofRightAffine,if_pos step,Bool.and_eq_true,decide_eq_true_eq] at pass
      obtain ⟨⟨⟨mw,me,mn,ms,uf,vf⟩,mv⟩,extra⟩ := pass
      have board (p : P) (F : fitsFloor r p) : OnBoard n (shift110 x y p) := by
        simp only [fitsFloor] at F
        simp [OnBoard,shift110]
        omega
      have U := board r.u uf
      have V := board r.v vf
      have act : WMove n (shift110 x y r.w) (shift110 x y (r.q.1+z,r.q.2))
          (shift110 x y zero110) (shift110 x y r.u) (shift110 x y r.v) := by
        by_cases far : r.tag=1
        · simp only [if_pos far,decide_eq_true_eq] at mv
          obtain ⟨q1,W,w2,p,v2,f⟩ := mv
          have va : (r.v.1,r.q.2)=r.v := by rw [←v2]
          have h := rightFloorAcross (c:=r.q.1+z) (p:=r.q.2) (f:=r.v.1) (w:=r.w)
            (by rw [va];exact V) w2 p (by omega)
          rw [W]
          simpa only [va] using h
        · simp only [if_neg far] at mv
          simpa only [z0 far,add_zero,Prod.mk.eta] using whiteShift110 U V mv
      let xs := modMenu r.u r.v
      simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at extra
      have m (f : P) := modMenuProof (n:=n) (x:=x) (y:=y) (u:=r.u) (v:=r.v) (z:=f)
        (by omega) (by omega) (by omega)
      cases k with
      | zero => omega
      | succ k =>
        refine ⟨_,_,act,?_,?_⟩
        · rcases extra.1 with hit|live
          · exact Or.inl (attackShift110.mp hit)
          · obtain ⟨f,mem⟩ := List.exists_mem_of_ne_nil _ (by simpa using live)
            exact Or.inr ⟨shift110 x y f,(m f).mp mem⟩
        · intro p bm
          obtain ⟨f,rfl⟩ := unshift110 x y p
          have ok := of_decide_eq_true (List.all_eq_true.mp extra.2 f ((m f).mpr bm))
          let j := r.next (slot110 f)
          change f≠r.v ∧ j<N ∧ ((D j).rank:ℤ)+1+2*f.2≤r.rank ∧ (D j).y-f.2≤r.y ∧
            (D j).w=minus110 r.u f ∧ (D j).q=minus110 r.v f ∧
            (D j).west-f.1≤r.west ∧ (D j).east+f.1≤r.east ∧ (D j).south+f.2≤r.south at ok
          obtain ⟨ne,J,sm,Y,W,Q,L,H,S⟩ := ok
          refine ⟨fun h=>ne (shiftInj110.mp h),?_⟩
          have T : rightAffineRoom n (x+f.1) (y+f.2) (D j) := by unfold rightAffineRoom;omega
          have u := ih k (by omega) (i:=j) (x:=x+f.1) (y:=y+f.2) (z:=0) J (by omega) (by omega)
            T (by omega) (fun _=>rfl)
          simp only [add_zero,Prod.mk.eta] at u
          rw [W,Q,linkShift110,linkShift110] at u
          convert u using 1 <;> simp [shift110,zero110]
    · simp only [proofRightAffine,if_neg step,decide_eq_true_eq] at pass
      have A := modLeafSound (k:=k) (d:=0) (x:=x) (y:=y) (C:=(r.rank:ℤ))
        (by simp only [modRoom];omega) cap (by omega) pass.2.2.2.2
      simpa only [z0 (by omega),add_zero,Prod.mk.eta] using A

#print axioms rightAffineTransfer
end OMA.S_oeis_a225551.NearWestRecovery
