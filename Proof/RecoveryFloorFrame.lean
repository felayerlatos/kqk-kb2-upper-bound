import FastNorthUniversal

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun SolUpper110 NearWestTrial
open EdgeBridge (After atk neighbor_ok near)
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 26000000
set_option maxRecDepth 16000

structure Floor where
  y : ℤ
  tag : ℕ
  rank : ℕ
  west : ℤ
  east : ℤ
  south : ℤ
  w : P
  q : P
  u : P
  v : P
  raw : ℕ
  next : ℕ→ℕ

abbrev ReadFloor := ℕ→Floor

def floorMenu (y : ℤ) (u v : P) : List P := menu110 1 y u v zero110

theorem floorMenuSpec {n : ℕ} {x y : ℤ} {u v f : P}
    (west : 1≤x) (room : x+1<(n:ℤ) ∧ y+1<n) :
    f∈floorMenu y u v ↔ BMove n (shift110 x y u) (shift110 x y v)
      (shift110 x y zero110) (shift110 x y f) := by
  rw [←blackShift110 (by simpa [zero110] using room)]
  constructor <;> intro h
  all_goals
    obtain ⟨m,hh⟩ := List.mem_filter.mp h
    have close := neighbor_ok.mp m
    simp only [near,zero110,decide_eq_true_eq,abs_le,Prod.fst,Prod.snd] at close
    have X : 0≤x+f.1 := by omega
    have X1 : 0≤1+f.1 := by omega
    refine List.mem_filter.mpr ⟨m,?_⟩
    simpa [floors110,X,X1] using hh

def fitsFloor (r : Floor) (p : P) : Prop :=
  -r.west≤p.1 ∧ p.1<r.east ∧ 0≤r.y+p.2 ∧ p.2<r.south

instance (r : Floor) (p : P) : Decidable (fitsFloor r p) := by unfold fitsFloor;infer_instance

def floorRoom (n : ℕ) (x : ℤ) (r : Floor) : Prop :=
  75≤n ∧ r.west≤x ∧ x+r.east≤n ∧ r.y+r.south≤n

def linkFloor (D : ReadFloor) (N : ℕ) (r : Floor) (f : P) : Prop :=
  let i := r.next (slot110 f)
  let a := D i
  f≠r.v ∧ i<N ∧ a.rank<r.rank ∧ a.y=r.y+f.2 ∧
    a.w=minus110 r.u f ∧ a.q=minus110 r.v f ∧
    a.west-f.1≤r.west ∧ a.east+f.1≤r.east ∧ a.south+f.2≤r.south

instance (D : ReadFloor) (N : ℕ) (r : Floor) (f : P) : Decidable (linkFloor D N r f) := by unfold linkFloor;infer_instance

def proofFloor (D : ReadFloor) (N : ℕ) (r : Floor) : Bool :=
  if r.tag≤1 then
    decide (0<r.rank ∧ 1≤r.west ∧ 2≤r.east ∧ 2≤r.south ∧ fitsFloor r r.u ∧ fitsFloor r r.v) &&
    (if r.tag=1 then decide (r.q.1=10 ∧ r.u=r.w ∧ 2≤r.w.2 ∧ r.q.2<0 ∧ r.v.2=r.q.2 ∧ r.v.1<10)
      else geomWhite110 r.w r.q zero110 r.u r.v) &&
    (let xs := floorMenu r.y r.u r.v
     (atk r.u r.v zero110 || !xs.isEmpty) && xs.all fun f=>decide (linkFloor D N r f))
  else
    decide (7≤r.west ∧ 8≤r.east ∧ 7≤r.y ∧ 8≤r.south ∧
      modLeaf ((r.rank:ℤ)-2*r.y) r.w r.q (decide (r.raw%2=1)) (r.raw/2))

theorem floorAcross {n : ℕ} {x y c p f : ℤ} {w : P}
    (qb : OnBoard n (shift110 x y (f,p))) (wk : 2≤w.2) (below : p<0) (moves : f<c) :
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

theorem floorTransfer (D : ReadFloor) (N : ℕ) (all : ∀ i<N, proofFloor D N (D i)=true) :
    ∀ k : ℕ, ∀ {n i : ℕ} {x z : ℤ}, i<N → (D i).rank≤k → k≤n-3 →
      floorRoom n x (D i) → 0≤z → ((D i).tag≠1 → z=0) →
      Win n k (shift110 x (D i).y (D i).w)
        (shift110 x (D i).y ((D i).q.1+z,(D i).q.2)) (shift110 x (D i).y zero110) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n i x z idx rk cap R zz z0
    let r := D i
    change r.rank≤k at rk
    change (r.tag≠1 → z=0) at z0
    change Win n k (shift110 x r.y r.w) (shift110 x r.y (r.q.1+z,r.q.2)) (shift110 x r.y zero110)
    have pass := all i idx
    change proofFloor D N r=true at pass
    change floorRoom n x r at R
    unfold floorRoom at R
    by_cases step : r.tag≤1
    · simp only [proofFloor,if_pos step,Bool.and_eq_true,decide_eq_true_eq] at pass
      obtain ⟨⟨⟨pos,mw,me,ms,uf,vf⟩,mv⟩,extra⟩ := pass
      have board (p : P) (F : fitsFloor r p) : OnBoard n (shift110 x r.y p) := by
        simp only [fitsFloor] at F
        simp [OnBoard,shift110]
        omega
      have U := board r.u uf
      have V := board r.v vf
      have act : WMove n (shift110 x r.y r.w) (shift110 x r.y (r.q.1+z,r.q.2))
          (shift110 x r.y zero110) (shift110 x r.y r.u) (shift110 x r.y r.v) := by
        by_cases far : r.tag=1
        · simp only [if_pos far,decide_eq_true_eq] at mv
          obtain ⟨q1,W,w2,p,v2,f⟩ := mv
          have va : (r.v.1,r.q.2)=r.v := by rw [←v2]
          have h := floorAcross (c:=r.q.1+z) (p:=r.q.2) (f:=r.v.1) (w:=r.w)
            (by rw [va];exact V) w2 p (by omega)
          rw [W]
          simpa only [va] using h
        · simp only [if_neg far] at mv
          simpa only [z0 far,add_zero,Prod.mk.eta] using whiteShift110 U V mv
      let xs := floorMenu r.y r.u r.v
      simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at extra
      have m (f : P) := floorMenuSpec (n:=n) (x:=x) (y:=r.y) (u:=r.u) (v:=r.v) (f:=f)
        (by omega) (by omega)
      cases k with
      | zero => omega
      | succ k =>
        refine ⟨_,_,act,?_,?_⟩
        · rcases extra.1 with hit|live
          · exact Or.inl (attackShift110.mp hit)
          · obtain ⟨f,mem⟩ := List.exists_mem_of_ne_nil _ (by simpa using live)
            exact Or.inr ⟨shift110 x r.y f,(m f).mp mem⟩
        · intro p bm
          obtain ⟨f,rfl⟩ := unshift110 x r.y p
          have ok := of_decide_eq_true (List.all_eq_true.mp extra.2 f ((m f).mpr bm))
          let j := r.next (slot110 f)
          change f≠r.v ∧ j<N ∧ (D j).rank<r.rank ∧ (D j).y=r.y+f.2 ∧
            (D j).w=minus110 r.u f ∧ (D j).q=minus110 r.v f ∧
            (D j).west-f.1≤r.west ∧ (D j).east+f.1≤r.east ∧ (D j).south+f.2≤r.south at ok
          obtain ⟨ne,J,sm,Y,W,Q,L,H,S⟩ := ok
          refine ⟨fun h=>ne (shiftInj110.mp h),?_⟩
          have T : floorRoom n (x+f.1) (D j) := by unfold floorRoom;omega
          have u := ih k (by omega) (i:=j) (x:=x+f.1) (z:=0) J (by omega) (by omega)
            T (by omega) (fun _=>rfl)
          simp only [add_zero,Prod.mk.eta] at u
          rw [Y,W,Q,linkShift110,linkShift110] at u
          convert u using 1 <;> simp [shift110,zero110]
    · simp only [proofFloor,if_neg step,decide_eq_true_eq] at pass
      have A := modLeafSound (k:=k) (d:=0) (x:=x) (y:=r.y) (C:=(r.rank:ℤ)-2*r.y)
        (by simp only [modRoom];omega) cap (by omega) pass.2.2.2.2
      simpa only [z0 (by omega),add_zero,Prod.mk.eta] using A

#print axioms floorTransfer
end OMA.S_oeis_a225551.NearWestRecovery
