module
public import L14Lead
@[expose] public section
namespace OMA.S_oeis_a225551.SolLower14
open KnightRun Shared SolLower1 SolLower2 SolLower3 SolLower4 SolLower5 SolLower6 SolLower8 SolLower9 SolLower10 SolLower11 SolLower12 SolLower13
set_option linter.unusedSimpArgs false

def Gap (d : ℤ) (h : Heading) (w b a : P) : Prop :=
  along h b+d≤along h w ∧ along h a+d≤along h w

def TwoSeats (n : ℕ) (m : ℤ) (q b a : P) : Prop :=
  Edge n m b ∧ Edge n m a ∧ KAdj b a ∧ Free q b ∧ Free q a

/-- An ordinary two-seat fence and a one-square safety margin on
every other signed coordinate which can still lead for free. -/
def ShadowPair (s j z : ℕ) (C m : ℤ) (w q b : P) : Prop :=
  0≤m ∧ 2*m+2≤(N s:ℕ) ∧ Bill s j z w C m ∧
    ∃ a, TwoSeats (N s) m q b a ∧
      (∃ h, Leads (center s) w h ∧ Gap 2 h w b a) ∧
      ∀ h, Leads (center s) w h → Gap 1 h w b a

theorem signedApart {h : Heading} {w b : P} (gap : along h b+2≤along h w) :
    Apart w b := by
  cases h <;> simp [along] at gap <;> simp [Apart] <;> omega

theorem twoSeatsSwap {n : ℕ} {m : ℤ} {q b a : P} (e : TwoSeats n m q b a) :
    TwoSeats n m q a b := by
  rcases e with ⟨eb,ea,kb,fb,fa⟩
  have ka : KAdj a b := by simp [KAdj,abs_le,Prod.ext_iff] at kb ⊢; omega
  exact ⟨ea,eb,ka,fa,fb⟩

/-- One real black reply works for each free legal king move. Every
remaining active direction then has a full two-square margin. -/
theorem shadowKing {s j z : ℕ} {C m : ℤ} {w q b U : P}
    (g : ShadowPair s j z C m w q b) (_mv : WMove (N s) w q b U q)
    (adj : KAdj w U) (free : spread (center s) U=spread (center s) w+1) :
    ∃ f, BMove (N s) U q b f ∧ f≠q ∧ ShadowPair s (j+1) z C m U q f := by
  obtain ⟨floor,room,bill,a,seats,_,shadow⟩ := g
  have now (h : Heading) (lh : Leads (center s) U h) : Gap 2 h U a b := by
    obtain ⟨before,inc⟩ := leadStep adj free lh
    have x := shadow h before
    unfold Gap at x ⊢
    omega
  obtain ⟨h,lh⟩ := someLead (center s) U
  have on : OnBoard (N s) a := by have e := seats.2.1; simp [Edge,OnBoard] at e ⊢; omega
  have reply := replyOffRay on seats.2.2.1 (signedApart (now h lh).1) seats.2.2.2.2
  have ne : a≠q := by intro r; subst a; exact seats.2.2.2.2 (Or.inl rfl)
  refine ⟨a,reply,ne,floor,room,?_,b,twoSeatsSwap seats,⟨h,lh,now h lh⟩,?_⟩
  · unfold Bill pathDebt at bill ⊢
    omega
  · intro k lk
    have x := now k lk
    unfold Gap at x ⊢
    omega

private theorem geomFrame {s : ℕ} (h : Heading) {m : ℤ} {q b a : P}
    (g : TwoSeats (N s) m q b a) :
    TwoSeats (N s) m ((axisFrame s h).toFun q) ((axisFrame s h).toFun b) ((axisFrame s h).toFun a) := by
  cases h <;>
    simp [TwoSeats,Edge,Free,DefenseLine,KAdj,abs_le,Prod.ext_iff,axisFrame,west,east,north,south,
      coreFrame,Frame4.chain,Frame4.transpose,Frame4.mirror,Frame4.identity,DeepArrival.FileMirror.rot]
      at g ⊢ <;> omega

/-- As soon as the old diagonal tie breaks, the ordinary uniquely
leading fence can take arbitrary subsequent queen relocations. -/
theorem shadowStrict {s j z : ℕ} {C m : ℤ} {w q b : P} {h : Heading}
    (g : ShadowPair s j z C m w q b) (u : UniqueLead (center s) w h) :
    ∃ H, StrictFence s h H C m j z w q b := by
  obtain ⟨floor,room,bill,a,seats,⟨k,lk,gap⟩,_⟩ := g
  have e := u.2 k lk
  subst k
  let F := axisFrame s h
  let H := max (F.toFun b).2 (F.toFun a).2
  obtain ⟨eb,ea,adj,fb,fa⟩ := geomFrame h seats
  have dh := axisDiff s h b w
  have da := axisDiff s h a w
  have sep : H+2≤(F.toFun w).2 := by
    obtain ⟨gb,ga⟩ := gap
    change (F.toFun w).2-(F.toFun b).2=along h w-along h b at dh
    change (F.toFun w).2-(F.toFun a).2=along h w-along h a at da
    unfold H
    omega
  exact ⟨H,⟨floor,room,⟨F.toFun a,eb,le_max_left ..,fb,adj,ea,le_max_right ..,fa⟩,sep,bill⟩,u⟩

#print axioms shadowKing
#print axioms shadowStrict
end OMA.S_oeis_a225551.SolLower14

