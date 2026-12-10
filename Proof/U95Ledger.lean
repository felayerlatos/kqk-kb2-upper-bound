import U94Before

namespace OMA.S_oeis_a225551.SolUpper95
open KnightRun SolLower45 SolUpper94
open EdgeBridge (After near travel)

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-- An entry is a relative move, a clock credit, three excursion credits
and the least altitude at which this preparation entry is needed. -/
structure Route95 where
  g : Guide94
  west : ℤ
  east : ℤ
  north : ℤ
  floor : ℤ
  next : List (P45 × ℕ)
deriving DecidableEq

def room95 (n : ℕ) (z : P45) (a : Route95) : Prop :=
  a.floor≤z.2 ∧ 13+(z.2-4)+a.west≤z.1 ∧
  z.1+13+(z.2-4)+a.east<n ∧ z.2+13+a.north<n

def moveBox95 (a : Route95) (u : P45) : Prop :=
    box94 6 u ∧ -(max 5 a.floor)≤u.2

instance (a : Route95) (u : P45) : Decidable (moveBox95 a u) := by
  unfold moveBox95
  infer_instance

def bank95 (bot turns rate : ℤ) (a : Route95) (f : P45) (b : Route95) : Prop :=
  add45 f b.g.w=a.g.u ∧ add45 f b.g.q=a.g.t ∧
  turns+rate*f.2+b.g.p≤a.g.p ∧
  -f.1+f.2+b.west≤a.west ∧ f.1+f.2+b.east≤a.east ∧
  f.2+b.north≤a.north ∧ b.floor≤max (bot+1) a.floor+f.2

instance (bot turns rate : ℤ) (a b : Route95) (f : P45) : Decidable (bank95 bot turns rate a f b) := by
  unfold bank95
  infer_instance

def replyBank95 (bot turns rate : ℤ) (book : Array Route95) (a : Route95) (f : P45) : Bool :=
  decide (f≠a.g.t) && a.next.any fun (d,i) =>
    decide (d=f) && (match book[i]? with
      | some b => decide (bank95 bot turns rate a f b)
      | none => false)

def checkRoute95 (bot turns rate : ℤ) (book : Array Route95) (a : Route95) : Bool :=
  (decide (0≤a.g.p ∧ 0≤a.west ∧ 0≤a.east ∧ 0≤a.north ∧
    bot≤a.floor ∧ moveBox95 a a.g.u ∧ moveBox95 a a.g.t) && move94 a.g) &&
  (!(replies94 a.g.u a.g.t).isEmpty &&
    (replies94 a.g.u a.g.t).all (replyBank95 bot turns rate book a))

theorem routeReply95 {bot turns rate : ℤ} {book : Array Route95} {a : Route95} {f : P45}
    (c : replyBank95 bot turns rate book a f=true) :
    f≠a.g.t ∧ ∃ b, b∈book.toList ∧ bank95 bot turns rate a f b := by
  simp only [replyBank95,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at c
  obtain ⟨nc,⟨d,i⟩,_,same,accepted⟩ := c
  refine ⟨nc,?_⟩
  cases hb : book[i]? with
  | none => simp [hb] at accepted
  | some b =>
    refine ⟨b,?_ , by simpa [hb] using accepted⟩
    exact List.mem_of_getElem? (by simpa using hb)

theorem boardRoute95 {n : ℕ} {z : P45} {a : Route95} {u : P45}
    (room : room95 n z a) (z5 : 5≤z.2)
    (nonneg : 0≤a.west ∧ 0≤a.east ∧ 0≤a.north)
    (box : moveBox95 a u) : OnBoard n (add45 z u) := by
  simp [room95,moveBox95,box94,OnBoard,add45] at *
  omega

theorem moveRoute95 {n : ℕ} {z : P45} {a : Route95}
    (room : room95 n z a) (z5 : 5≤z.2)
    (nonneg : 0≤a.west ∧ 0≤a.east ∧ 0≤a.north)
    (bu : moveBox95 a a.g.u) (bt : moveBox95 a a.g.t) (move : move94 a.g=true) :
    WMove n (add45 z a.g.w) (add45 z a.g.q) z (add45 z a.g.u) (add45 z a.g.t) := by
  have U := boardRoute95 room z5 nonneg bu
  have T := boardRoute95 room z5 nonneg bt
  simp only [move94,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    nearShift94 (z:=z),nearFalseShift94 (z:=z),travelShift94 (z:=z),shiftZero94] at move
  rcases move with ⟨⟨⟨eq,adj⟩,neq,no⟩,safe⟩|⟨⟨eq,nt,nb⟩,reach⟩
  · exact Or.inl ⟨by rw [eq],U,adj,fun e=>neq (shiftEq94.mp e),
      fun e=>no (shiftEq94.mp (e.trans (shiftZero94 z).symm)),safe⟩
  · exact Or.inr ⟨by rw [eq],T,fun e=>nt (shiftEq94.mp e),
      fun e=>nb (shiftEq94.mp (e.trans (shiftZero94 z).symm)),reach⟩

/-- One branch updates time and the three real-edge reserves on the same
reply. In particular the lateral radius is altitude, not time remaining. -/
theorem keepBank95 {n : ℕ} {bot turns rate : ℤ} {a b : Route95} {z f : P45}
    (room : room95 n z a) (high : bot+1≤z.2) (move : bank95 bot turns rate a f b) :
    room95 n (add45 z f) b := by
  simp [room95,bank95,add45] at *
  omega

theorem winRoute95 {n k : ℕ} {bot turns rate : ℤ} {book : Array Route95} {a : Route95} {z : P45}
    (bot4 : 4≤bot) (pos : 0<rate)
    (verify : book.toList.all (checkRoute95 bot turns rate book)=true)
    (land : ∀ {j : ℕ} {s : P45} {r : Route95}, r∈book.toList → s.2=bot →
      room95 n s r → rate*s.2+r.g.p≤turns*(j:ℤ) →
      Win n j (add45 s r.g.w) (add45 s r.g.q) s)
    (ha : a∈book.toList) (room : room95 n z a) (clock : rate*z.2+a.g.p≤turns*(k:ℤ)) :
    Win n k (add45 z a.g.w) (add45 z a.g.q) z := by
  induction k generalizing a z with
  | zero =>
    have cert := List.all_eq_true.mp verify a ha
    simp only [checkRoute95,Bool.and_eq_true,decide_eq_true_eq] at cert
    have zpos : 0<z.2 := by have := room.1; omega
    have := mul_pos pos zpos
    simp only [Nat.cast_zero,mul_zero] at clock
    have := cert.1.1.1
    omega
  | succ k ih =>
    by_cases base : z.2=bot
    · exact land ha base room clock
    have cert := List.all_eq_true.mp verify a ha
    simp only [checkRoute95,Bool.and_eq_true,decide_eq_true_eq, Bool.not_eq_true',
      List.all_eq_true] at cert
    obtain ⟨⟨⟨gp,aw,ae,an,lo,bu,bt⟩,wm⟩,live,all⟩ := cert
    have high : bot+1≤z.2 := by have := room.1; omega
    have good : 0≤a.west ∧ 0≤a.east ∧ 0≤a.north := ⟨aw,ae,an⟩
    refine ⟨_,_,moveRoute95 room (by omega) good bu bt wm,?_,?_⟩
    · obtain ⟨f,fm⟩ := List.exists_mem_of_ne_nil _ (by simpa using live :
        replies94 a.g.u a.g.t≠[])
      have on : OnBoard n (add45 z f) := by
        have b := replyBox94 fm
        exact boardRoute95 room (by omega) good (by simp [moveBox95,box94] at *; omega)
      exact Or.inr ⟨add45 z f,replyShift94.mpr ⟨on,fm⟩⟩
    · intro raw bm
      let f := (raw.1-z.1,raw.2-z.2)
      have eq : add45 z f=raw := by simp [f,add45,Prod.ext_iff]
      rw [←eq] at bm ⊢
      have fm := (replyShift94.mp bm).2
      obtain ⟨nc,b,hb,bank⟩ := routeReply95 (all f fm)
      have rest := keepBank95 room high bank
      have pay : rate*(add45 z f).2+b.g.p≤turns*(k:ℤ) := by
        have ch := bank.2.2.1
        simp only [add45,Prod.snd,Int.natCast_succ,mul_add,mul_one] at clock ⊢
        omega
      have deeper := ih hb rest pay
      exact ⟨fun e=>nc (shiftEq94.mp e), by simpa only [←shiftAssoc94,bank.1,bank.2.1] using deeper⟩

#print axioms winRoute95
#print axioms keepBank95
end OMA.S_oeis_a225551.SolUpper95
