import U94Hold

namespace OMA.S_oeis_a225551.SolUpper94
open KnightRun SolLower45
open EdgeBridge (along atk atk_ok travel travel_ok near near_ok neighbors neighbor_ok tr After)

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def zero94 : P45 := (0,0)

@[simp] theorem shiftZero94 (z : P45) : add45 z zero94=z := by
  rcases z with ⟨x,y⟩
  simp [add45,zero94]

@[simp] theorem shiftEq94 {z p u : P45} : add45 z p=add45 z u ↔ p=u := by
  simp [add45,Prod.ext_iff]

@[simp] theorem zeroShift94 (z : P45) : add45 zero94 z=z := by
  rcases z with ⟨x,y⟩
  simp [add45,zero94]

@[simp] theorem shiftNe94 {z p u : P45} : add45 z p≠add45 z u ↔ p≠u :=
  not_congr shiftEq94

theorem shiftAssoc94 (z p u : P45) : add45 z (add45 p u)=add45 (add45 z p) u := by
  simp [add45,add_assoc]

private theorem shiftAlong94 (z p d : P45) (j : ℕ) :
    along (add45 z p) d j=add45 z (along p d j) := by
  simp [along,add45,add_assoc]

private theorem shiftSlide94 {z q b : P45} {f g : P45→Prop}
    (rel : ∀ p, g (add45 z p) ↔ f p) :
    Slide f q b ↔ Slide g (add45 z q) (add45 z b) := by
  constructor
  · rintro ⟨d,dir,k,h,place,clear⟩
    refine ⟨d,dir,k,h,?_,?_⟩
    · change add45 z b = along (add45 z q) d k
      rw [shiftAlong94]
      exact congrArg (add45 z) place
    · intro j hj lo
      change ¬g (along (add45 z q) d j)
      rw [shiftAlong94,rel]
      exact clear j hj lo
  · rintro ⟨d,dir,k,h,place,clear⟩
    refine ⟨d,dir,k,h,?_,?_⟩
    · change add45 z b = along (add45 z q) d k at place
      rwa [shiftAlong94,shiftEq94] at place
    · intro j hj lo
      have step := clear j hj lo
      change ¬g (along (add45 z q) d j) at step
      rwa [shiftAlong94,rel] at step

theorem atkShift94 {z w q b : P45} :
    atk w q b=true ↔ Attacked (add45 z w) (add45 z q) (add45 z b) := by
  have base : atk w q b=true ↔ Attacked w q b := by simpa [tr] using (atk_ok (a:=0) (w:=w) (q:=q) (s:=b))
  rw [base,Attacked,Attacked,Reach,Reach]
  apply shiftSlide94
  intro p
  simp

theorem travelShift94 {z w b q s : P45} :
    travel w b q s=true ↔ Reach (fun p=>p=add45 z w ∨ p=add45 z b) (add45 z q) (add45 z s) := by
  have base : travel w b q s=true ↔ Reach (fun p=>p=w ∨ p=b) q s := by
    simpa [tr] using (travel_ok (a:=0) (w:=w) (q:=q) (b:=b) (s:=s))
  rw [base,Reach,Reach]
  apply shiftSlide94
  intro p
  simp

theorem nearShift94 {z p u : P45} :
    near p u=true ↔ KAdj (add45 z p) (add45 z u) := by
  have dx : (add45 z p).1-(add45 z u).1=p.1-u.1 := by simp [add45]
  have dy : (add45 z p).2-(add45 z u).2=p.2-u.2 := by simp [add45]
  simp only [near,decide_eq_true_eq,KAdj,shiftNe94,dx,dy]

theorem nearFalseShift94 {z p u : P45} :
    near p u=false ↔ ¬ KAdj (add45 z p) (add45 z u) := by
  rw [←nearShift94 (z:=z)]
  cases near p u <;> simp

theorem atkFalseShift94 {z w q f : P45} :
    atk w q f=false ↔ ¬ Attacked (add45 z w) (add45 z q) (add45 z f) := by
  rw [←atkShift94 (z:=z)]
  cases atk w q f <;> simp

def replies94 (w q : P45) : List P45 :=
  (neighbors zero94).filter fun f =>
    (decide (f≠w) && !near f w) && (decide (f=q) || !atk w q f)

theorem replyShift94 {n : ℕ} {z u t f : P45} :
    BMove n (add45 z u) (add45 z t) z (add45 z f) ↔
    OnBoard n (add45 z f) ∧ f∈replies94 u t := by
  simp only [replies94,List.mem_filter,neighbor_ok,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',Bool.or_eq_true,nearShift94 (z:=z),nearFalseShift94 (z:=z),
    atkFalseShift94 (z:=z),shiftZero94]
  simp [BMove,shiftEq94,and_assoc]

def wide94 (n k M : ℕ) (z : P45) : Prop :=
   (k:ℤ)+M≤z.1 ∧ z.1+(k:ℤ)+M<n ∧ z.2+(k:ℤ)+M<n

def box94 (R : ℤ) (p : P45) : Prop := -R≤p.1 ∧ p.1≤R ∧ -R≤p.2 ∧ p.2≤R

instance (R : ℤ) (p : P45) : Decidable (box94 R p) := by
  unfold box94
  infer_instance

theorem roomBoard94 {n k M : ℕ} {z p : P45} {R : ℤ}
    (room : wide94 n k M z) (m : R≤M) (y : R≤z.2) (b : box94 R p) :
    OnBoard n (add45 z p) := by
  simp [OnBoard,add45,wide94,box94] at *
  omega

theorem replyBox94 {u t f : P45} (h : f∈replies94 u t) : box94 1 f := by
  simp only [replies94,List.mem_filter,neighbor_ok] at h
  have hh : KAdj zero94 f := by simpa using (nearShift94 (z:=zero94)).mp h.1
  simp [add45,KAdj,zero94,abs_le,box94] at *
  omega

theorem keepRoom94 {n k M : ℕ} {z f : P45}
    (room : wide94 n (k+1) M z) (b : box94 1 f) :
    wide94 n k M (add45 z f) := by
  simp [wide94,box94,add45] at *
  omega

structure Guide94 where
  w : P45
  q : P45
  p : ℤ
  u : P45
  t : P45
deriving DecidableEq

def move94 (a : Guide94) : Bool :=
  (decide (a.t=a.q) && near a.w a.u && decide (a.u≠a.q ∧ a.u≠zero94) && !near a.u zero94) ||
  (decide (a.u=a.w ∧ a.t≠a.w ∧ a.t≠zero94) && travel a.w zero94 a.q a.t)

theorem moveLegal94 {n k M : ℕ} {z : P45} {a : Guide94}
    (room : wide94 n k M z) (m : 4≤M) (y : 4≤z.2)
    (bu : box94 4 a.u) (bt : box94 4 a.t) (move : move94 a=true) :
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

def follow94 (a : Guide94) (f : P45) (c : Guide94) : Prop :=
    add45 f c.w=a.u ∧ add45 f c.q=a.t ∧ 1+3*f.2+c.p≤a.p

instance (a c : Guide94) (f : P45) : Decidable (follow94 a f c) := by
  unfold follow94
  infer_instance

def viable94 (book : List Guide94) (a : Guide94) : Bool :=
  (decide (0≤a.p ∧ box94 4 a.u ∧ box94 4 a.t) && move94 a) &&
  (!(replies94 a.u a.t).isEmpty &&
    (replies94 a.u a.t).all (fun f => decide (f≠a.t) && book.any (fun c => decide (follow94 a f c))))

/-- The same closed playbook is used at every height above four. Its
weighted potential is a real upper bound, not a planar depth cutoff. -/
theorem guideWin94 {book : List Guide94} {n k M : ℕ} {z : P45} {a : Guide94}
    (verify : book.all (viable94 book)=true) (m : 4≤M)
    (finish : ∀ {j : ℕ} {s : P45} {b : Guide94}, b∈book → s.2=4 →
      wide94 n j M s → 12+b.p≤(j:ℤ) →
      Win n j (add45 s b.w) (add45 s b.q) s)
    (member : a∈book) (y : 4≤z.2) (room : wide94 n k M z)
    (clock : 3*z.2+a.p≤(k:ℤ)) :
    Win n k (add45 z a.w) (add45 z a.q) z := by
  induction k generalizing z a with
  | zero =>
    have rule := List.all_eq_true.mp verify a member
    simp only [viable94,Bool.and_eq_true,decide_eq_true_eq] at rule
    have p := rule.1.1.1
    omega
  | succ k ih =>
    by_cases base : z.2=4
    · exact finish member base room (by omega)
    have rule := List.all_eq_true.mp verify a member
    simp only [viable94,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
      List.all_eq_true,List.any_eq_true] at rule
    obtain ⟨⟨⟨_,bu,bt⟩,move⟩,live,all⟩ := rule
    refine ⟨_,_,moveLegal94 room m y bu bt move,?_,?_⟩
    · obtain ⟨f,baseMem⟩ := List.exists_mem_of_ne_nil _ (by simpa using live : replies94 a.u a.t≠[])
      have b := replyBox94 baseMem
      exact Or.inr ⟨add45 z f,replyShift94.mpr
        ⟨roomBoard94 room (by omega : (1:ℤ)≤M) (by omega) b,baseMem⟩⟩
    · intro raw legal
      let f := (raw.1-z.1,raw.2-z.2)
      have eq : add45 z f=raw := by
        simp [f,add45,Prod.ext_iff]
      rw [←eq] at legal ⊢
      have fm := (replyShift94.mp legal).2
      obtain ⟨nc,c,cm,fw,fq,pay⟩ := all f fm
      have bounds := replyBox94 fm
      refine ⟨fun e=>nc (shiftEq94.mp e),?_⟩
      have down : 4≤(add45 z f).2 := by simp [add45,box94] at *; omega
      have remains : 3*(add45 z f).2+c.p≤(k:ℤ) := by simp [add45] at *; omega
      have win := ih cm down (keepRoom94 room bounds) remains
      simpa only [←shiftAssoc94,fw,fq] using win

#print axioms guideWin94
#print axioms replyShift94
end OMA.S_oeis_a225551.SolUpper94
