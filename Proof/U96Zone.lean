import U95Fast
import U95Chunks

namespace OMA.S_oeis_a225551.SolUpper96
open KnightRun SolLower45 SolUpper91 SolUpper94 SolUpper95
open EdgeBridge (After)

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

structure Landing96 where
  w : P45
  q : P45
  hull : Hull91
  clock : ℕ
deriving DecidableEq

structure Route96 where
  g : Guide94
  west : ℤ
  east : ℤ
  next : List (P45 × ℕ × Option ℕ)
deriving DecidableEq

/-- west,east are reserves beyond the black king's *current* distance
from the south edge. They may shrink after an upward or sideways reply. -/
def room96 (n : ℕ) (z : P45) (a : Route96) : Prop :=
    a.west≤z.1-z.2 ∧ a.east≤(n:ℤ)-1-z.1-z.2

def local96 (bot : ℤ) (a : Route96) (s : P45) : Prop :=
    box94 6 s ∧ -(bot+1)≤s.2 ∧ -(bot+1+a.west)≤s.1 ∧ s.1≤bot+1+a.east

instance (bot : ℤ) (a : Route96) (s : P45) : Decidable (local96 bot a s) := by
  unfold local96
  infer_instance

def bank96 (a b : Route96) (f : P45) : Prop :=
  add45 f b.g.w=a.g.u ∧ add45 f b.g.q=a.g.t ∧
  1+2*f.2+b.g.p≤a.g.p ∧ b.west≤a.west+f.1-f.2 ∧ b.east≤a.east-f.1-f.2

instance (a b : Route96) (f : P45) : Decidable (bank96 a b f) := by
  unfold bank96
  infer_instance

def footBank96 (bot ceiling : ℤ) (a : Route96) (f : P45) (b : Landing96) : Prop :=
  add45 f b.w=a.g.u ∧ add45 f b.q=a.g.t ∧ (b.clock:ℤ)≤2*(bot+1)+a.g.p-1 ∧
  0≤bot+1+a.west+f.1+b.hull.left ∧
  f.1+b.hull.right≤bot+1+a.east ∧ b.hull.top<ceiling

instance (bot ceiling : ℤ) (a : Route96) (f : P45) (b : Landing96) :
    Decidable (footBank96 bot ceiling a f b) := by
  unfold footBank96
  infer_instance

def downCheck96 (bot ceiling : ℤ) (foot : Array Landing96)
    (a : Route96) (f : P45) (k : Option ℕ) : Bool :=
  if f.2 = -1 then
    match k.bind (fun j => foot[j]?) with
    | some b => decide (footBank96 bot ceiling a f b)
    | none => false
  else true

def reply96 (bot ceiling : ℤ) (book : Array Route96) (foot : Array Landing96)
    (a : Route96) (f : P45) : Bool :=
  decide (f≠a.g.t) && a.next.any fun (d,i,k) =>
    decide (d=f) && ((match book[i]? with
    | some b => decide (bank96 a b f)
    | none => false) && downCheck96 bot ceiling foot a f k)

def verifyRow96 (bot ceiling : ℤ) (book : Array Route96) (foot : Array Landing96)
    (a : Route96) : Bool :=
  (decide (0≤a.g.p ∧ 1≤bot+1+a.west ∧ 1≤bot+1+a.east ∧
    local96 bot a a.g.u ∧ local96 bot a a.g.t) && move94 a.g) &&
  (!(replies94 a.g.u a.g.t).isEmpty &&
    (replies94 a.g.u a.g.t).all (reply96 bot ceiling book foot a))

private theorem decoded96 {bot ceiling : ℤ} {book : Array Route96}
    {foot : Array Landing96} {a : Route96} {f : P45}
    (he : reply96 bot ceiling book foot a f=true) :
    f≠a.g.t ∧ (∃ b, b∈book.toList ∧ bank96 a b f) ∧
    (f.2 = -1 → ∃ b, b∈foot.toList ∧ footBank96 bot ceiling a f b) := by
  simp only [reply96,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at he
  obtain ⟨nc,⟨d,i,k⟩,_,same,accepted,down⟩ := he
  refine ⟨nc,?_,?_⟩
  · cases hb : book[i]? with
    | none => simp [hb] at accepted
    | some b => exact ⟨b,List.mem_of_getElem? (by simpa using hb),by simpa [hb] using accepted⟩
  · intro dy
    simp only [downCheck96,if_pos dy] at down
    cases k with
    | none => simp at down
    | some j =>
      simp only [Option.bind_some] at down
      cases hf : foot[j]? with
      | none => simp [hf] at down
      | some c => exact ⟨c,List.mem_of_getElem? (by simpa using hf),by simpa [hf] using down⟩

private theorem on96 {n k : ℕ} {bot : ℤ} {z s : P45} {a : Route96}
    (high : bot+1≤z.2) (physical : room96 n z a)
    (ticks : 2*z.2+a.g.p≤(k:ℤ)) (north : (k:ℤ)+16≤2*(n:ℤ))
    (p : 0≤a.g.p) (box : local96 bot a s) :
    OnBoard n (add45 z s) := by
  simp [room96,local96,box94,OnBoard,add45] at *
  omega

private theorem white96 {n k : ℕ} {bot : ℤ} {z : P45} {a : Route96}
    (high : bot+1≤z.2) (physical : room96 n z a)
    (ticks : 2*z.2+a.g.p≤(k:ℤ)) (north : (k:ℤ)+16≤2*(n:ℤ))
    (p : 0≤a.g.p) (bu : local96 bot a a.g.u) (bt : local96 bot a a.g.t)
    (move : move94 a.g=true) :
    WMove n (add45 z a.g.w) (add45 z a.g.q) z (add45 z a.g.u) (add45 z a.g.t) := by
  have U := on96 high physical ticks north p bu
  have T := on96 high physical ticks north p bt
  simp only [move94,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    nearShift94 (z:=z),nearFalseShift94 (z:=z),travelShift94 (z:=z),shiftZero94] at move
  rcases move with ⟨⟨⟨eq,adj⟩,neq,no⟩,safe⟩|⟨⟨eq,nt,nb⟩,reach⟩
  · exact Or.inl ⟨by rw [eq],U,adj,fun e=>neq (shiftEq94.mp e),
      fun e=>no (shiftEq94.mp (e.trans (shiftZero94 z).symm)),safe⟩
  · exact Or.inr ⟨by rw [eq],T,fun e=>nt (shiftEq94.mp e),
      fun e=>nb (shiftEq94.mp (e.trans (shiftZero94 z).symm)),reach⟩

/-- A vertical strategy with *separate* side reserves and a separately
verified true-South landing. A top-bound proof can lose a reserve
temporarily instead of charging a time-sized lateral box. -/
theorem winRoute96 {n k : ℕ} {bot ceiling : ℤ} {book : Array Route96}
    {foot : Array Landing96} {a : Route96} {z : P45}
    (bot4 : 4≤bot) (nceiling : ceiling≤(n:ℤ))
    (verify : book.toList.all (verifyRow96 bot ceiling book foot)=true)
    (land : ∀ {x : ℤ} {b : Landing96}, b∈foot.toList →
      Room91 n x b.hull →
      Win n b.clock (add45 (x,bot) b.w) (add45 (x,bot) b.q) (x,bot))
    (ha : a∈book.toList) (high : bot<z.2) (room : room96 n z a)
    (clock : 2*z.2+a.g.p≤(k:ℤ)) (north : (k:ℤ)+16≤2*(n:ℤ)) :
    Win n k (add45 z a.g.w) (add45 z a.g.q) z := by
  induction k generalizing a z with
  | zero =>
    have cert := List.all_eq_true.mp verify a ha
    simp only [verifyRow96,Bool.and_eq_true,decide_eq_true_eq] at cert
    have pp := cert.1.1.1
    omega
  | succ k ih =>
    have cert := List.all_eq_true.mp verify a ha
    simp only [verifyRow96,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
      List.all_eq_true] at cert
    obtain ⟨⟨⟨gp,aw,ae,bu,bt⟩,wm⟩,live,all⟩ := cert
    refine ⟨_,_,white96 (bot:=bot) (by omega) room clock north gp bu bt wm,?_,?_⟩
    · obtain ⟨f,fm⟩ := List.exists_mem_of_ne_nil _
        (by simpa using live : replies94 a.g.u a.g.t≠[])
      have on : OnBoard n (add45 z f) := by
        have b := replyBox94 fm
        exact on96 (bot:=bot) (by omega) room clock north gp (by simp [local96,box94] at *;omega)
      exact Or.inr ⟨add45 z f,replyShift94.mpr ⟨on,fm⟩⟩
    · intro raw rep
      let f := (raw.1-z.1,raw.2-z.2)
      have eq : add45 z f=raw := by simp [f,add45,Prod.ext_iff]
      rw [←eq] at rep ⊢
      have fm := (replyShift94.mp rep).2
      obtain ⟨nc,inner,landing⟩ := decoded96 (all f fm)
      refine ⟨fun e=>nc (shiftEq94.mp e),?_⟩
      have step := replyBox94 fm
      simp only [box94] at step
      by_cases cut : (add45 z f).2=bot
      · have dy : f.2 = -1 := by simp [add45] at cut;omega
        obtain ⟨b,hb,gw,gq,bt,bl,br,nt⟩ := landing dy
        have rr : Room91 n (add45 z f).1 b.hull := by
          simp [Room91,room96,add45] at room ⊢
          simp [add45] at cut
          omega
        have place : ((add45 z f).1,bot)=add45 z f := by simp [Prod.ext_iff,cut]
        have after := land hb rr
        rw [place] at after
        have success := liftBudget after (l:=k) (by simp [add45] at cut;omega)
        simpa only [←shiftAssoc94,gw,gq] using success
      · obtain ⟨b,hb,gw,gq,bt,bl,br⟩ := inner
        have room1 : room96 n (add45 z f) b := by simp [room96,add45] at *;omega
        have clock1 : 2*(add45 z f).2+b.g.p≤(k:ℤ) := by simp [add45];omega
        have high1 : bot<(add45 z f).2 := by simp [add45] at *;omega
        have after := ih hb high1 room1 clock1 (by omega)
        simpa only [←shiftAssoc94,gw,gq] using after

#print axioms winRoute96
end OMA.S_oeis_a225551.SolUpper96
