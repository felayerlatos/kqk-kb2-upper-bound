import FinishRules

namespace OMA.S_oeis_a225551.Rail
abbrev Sq := ℤ × ℤ
def Far (a b : ℤ) : Prop := a+2≤b ∨ b+2≤a
def Escape (n : ℕ) (b q f : ℤ) : Prop :=
  0≤f ∧ f<n ∧ (f=b-1 ∨ f=b+1) ∧ Far f q

private theorem rowSlide {blk : Sq → Prop} {v x y : ℤ} (hne : v≠x)
    (hfree : ∀ u, ¬blk (u,y)) : Slide blk (v,y) (x,y) := by
  by_cases h : v<x
  · refine ⟨(1,0),by decide,(x-v).toNat,by omega,?_,?_⟩
    · simp [Prod.ext_iff]; omega
    · intro j _ _; simpa using hfree (v+(j:ℤ))
  · refine ⟨(-1,0),by decide,(v-x).toNat,by omega,?_,?_⟩
    · simp [Prod.ext_iff]; omega
    · intro j _ _; simpa [sub_eq_add_neg] using hfree (v-(j:ℤ))

private theorem rowAtk {r : ℤ} (k q x : ℤ) (hne : q≠x) (hr : 2≤r) : Attacked (k,r) (q,1) (x,1) :=
  by unfold Attacked Reach; apply rowSlide hne; intro u; simp [Prod.ext_iff]; omega
private theorem downOne {r : ℤ} (k q x : ℤ) : Attacked (k,r) (q,1) (x,0) ↔ |x-q|≤1 := by
  constructor
  · rintro ⟨d,hd,t,ht,he,_⟩
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Prod.ext_iff,abs_le] at he ⊢ <;> omega
  · intro h
    have ha : x=q-1 ∨ x=q ∨ x=q+1 := by simp [abs_le] at h; omega
    rcases ha with e|e|e
    · refine ⟨(-1,-1),by decide,1,by decide,?_,?_⟩
      · simp [Prod.ext_iff]; omega
      · intro j hj hj'; omega
    · refine ⟨(0,-1),by decide,1,by decide,?_,?_⟩
      · simp [e]
      · intro j hj hj'; omega
    · refine ⟨(1,-1),by decide,1,by decide,?_,?_⟩
      · simp [Prod.ext_iff]; omega
      · intro j hj hj'; omega

/-- After K(k,2) the physical edge and the pre-existing queen fence leave
    exactly one or two geometric candidates (or none, which must be rejected). -/
theorem rail_replies (n : ℕ) (k q b x y : ℤ) {r : ℤ} (gap : Far b q) (hn : 4≤n) (hr : 2≤r) :
    BMove n (k,r) (q,1) (b,0) (x,y) ↔ y=0 ∧ Escape n b q x := by
  constructor
  · rintro ⟨hon,hstep,_,_,hq⟩
    simp [OnBoard] at hon
    simp [KAdj,Prod.ext_iff,abs_le] at hstep
    have hy : y=0 ∨ y=1 := by omega
    rcases hy with rfl|rfl
    · refine ⟨rfl,hon.1,hon.2.1,by omega,?_⟩
      rcases hq with e|e
      · simp at e
      · rw [downOne,abs_le] at e; unfold Far; omega
    · have hne : q≠x := by unfold Far at gap; omega
      rcases hq with e|e
      · simp [Prod.ext_iff] at e; omega
      · exact False.elim (e (rowAtk k q x hne hr))
  · rintro ⟨rfl,hx,hxn,hstep,hfar⟩
    refine ⟨?_,?_,by simp [Prod.ext_iff]; omega,by simp [KAdj,Prod.ext_iff,abs_le]; omega,Or.inr ?_⟩
    · simp [OnBoard]; omega
    · simp [KAdj,Prod.ext_iff,abs_le]; omega
    · rw [downOne,abs_le]; unfold Far at hfar; omega

/-- A protected queen directly above the bare king mates; no checkmate lookup. -/
theorem head_no_reply (n : ℕ) (k b : ℤ) (cover : |k-b|≤1) :
    Attacked (k,2) (b,1) (b,0) ∧ ∀ t, ¬ BMove n (k,2) (b,1) (b,0) t := by
  constructor
  · apply (downOne ..).2; simp
  · rintro ⟨x,y⟩ ⟨hon,ha,_,hk,hq⟩
    simp [OnBoard] at hon
    simp [KAdj,Prod.ext_iff,abs_le] at ha
    have hy : y=0 ∨ y=1 := by omega
    rcases hy with rfl|rfl
    · rcases hq with e|h
      · simp at e
      · apply h; rw [downOne,abs_le]; omega
    · by_cases e : x=b
      · subst x; apply hk; simp [KAdj,abs_le]; simp [abs_le] at cover; omega
      · rcases hq with h|h
        · simp [e] at h
        · exact h (rowAtk k b x (Ne.symm e) (by decide))

/-- Two White moves from a pre-existing second-rank fence, with the king
    originally two rows behind the queen. Membership is entirely geometric. -/
theorem rail_win_two {n : ℕ} {w q b k : ℤ} (hn : 4≤n)
    (gap : Far b q) (hk : 0≤k ∧ k<n) (step : |k-w|≤1)
    (live : ∃ f, Escape n b q f)
    (cover : ∀ f, Escape n b q f → |k-f|≤1) :
    Win n 2 (w,3) (q,1) (b,0) := by
  refine ⟨(k,2),(q,1),Or.inl ⟨rfl,?_,?_,by simp,by simp,by simp [KAdj]⟩,?_,?_⟩
  · simp [OnBoard]; omega
  · simp [KAdj,abs_le] at step ⊢; omega
  · obtain ⟨f,hf⟩ := live
    exact Or.inr ⟨(f,0),(rail_replies n k q b f 0 gap hn (by decide : (2:ℤ)≤2)).2 ⟨rfl,hf⟩⟩
  · rintro ⟨f,y⟩ hb
    obtain ⟨rfl,hf⟩ := (rail_replies n k q b f y gap hn (by decide : (2:ℤ)≤2)).1 hb
    have hne : q≠f := by have h := hf.2.2.2; unfold Far at h; omega
    obtain ⟨hc,hm⟩ := head_no_reply n k f (cover f hf)
    refine ⟨by simp,(k,2),(f,1),Or.inr ⟨rfl,?_,by simp,by simp,?_⟩,Or.inl hc,?_⟩
    · have h0:=hf.1; have h1:=hf.2.1; simp [OnBoard]; omega
    · apply rowSlide hne; intro u; simp
    · intro t h; exact (hm t h).elim

/-- An upstream queen move guaranteed to establish the fence. The subsequent
    king target may depend on the actual first black reply g, not on the next f. -/
theorem seal_win_three {n : ℕ} {w q b : ℤ} {qold : Sq} (hn : 4≤n)
    (setup : WMove n (w,3) qold (b,0) (w,3) (q,1)) (gap : Far b q)
    (live : ∃ g, Escape n b q g)
    (follow : ∀ g, Escape n b q g →
      (∃ f, Escape n g q f) ∧
      ∃ k : ℤ, (0≤k ∧ k<n) ∧ |k-w|≤1 ∧ ∀ f, Escape n g q f → |k-f|≤1) :
    Win n 3 (w,3) qold (b,0) := by
  refine ⟨(w,3),(q,1),setup,?_,?_⟩
  · obtain ⟨g,hg⟩ := live
    exact Or.inr ⟨(g,0),(rail_replies n w q b g 0 gap hn (by decide : (2:ℤ)≤3)).2 ⟨rfl,hg⟩⟩
  · rintro ⟨g,y⟩ hb
    obtain ⟨rfl,hg⟩ := (rail_replies n w q b g y gap hn (by decide : (2:ℤ)≤3)).1 hb
    obtain ⟨hl,k,hk,hs,hc⟩ := follow g hg
    exact ⟨by simp,rail_win_two hn hg.2.2.2 hk hs hl hc⟩

-- Same queen-first seal, but Black starts one rank inward. Its three inward
-- neighbors must be guarded by the king or a one-step queen ray.
def Landing (n : ℕ) (b q g : ℤ) : Prop := 0≤g ∧ g<n ∧ |g-b|≤1 ∧ Far g q
private theorem upOne (w q x : ℤ) (h : |x-q|≤1) : Attacked (w,3) (q,1) (x,2) := by
  have ha : x=q-1 ∨ x=q ∨ x=q+1 := by simp [abs_le] at h; omega
  rcases ha with e|e|e
  · refine ⟨(-1,1),by decide,1,by decide,?_,?_⟩
    · simp [Prod.ext_iff]; omega
    · intro j h₁ h₂; omega
  · refine ⟨(0,1),by decide,1,by decide,?_,?_⟩
    · simp [e]
    · intro j h₁ h₂; omega
  · refine ⟨(1,1),by decide,1,by decide,?_,?_⟩
    · simp [Prod.ext_iff]; omega
    · intro j h₁ h₂; omega

theorem inside_replies {n : ℕ} {w q b : ℤ} (gap : Far b q) (hn : 4≤n)
    (wall : ∀ x : ℤ, 0≤x → x<n → |x-b|≤1 → |x-w|≤1 ∨ |x-q|≤1) (x y : ℤ) :
    BMove n (w,3) (q,1) (b,1) (x,y) ↔ y=0 ∧ Landing n b q x := by
  constructor
  · rintro ⟨hon,hstep,_,nowk,hq⟩
    simp [OnBoard] at hon
    simp [KAdj,Prod.ext_iff,abs_le] at hstep
    have hd : |x-b|≤1 := by simp [abs_le]; omega
    have hy : y=0 ∨ y=1 ∨ y=2 := by omega
    rcases hy with rfl|rfl|rfl
    · refine ⟨rfl,hon.1,hon.2.1,hd,?_⟩
      rcases hq with e|h
      · simp at e
      · rw [downOne,abs_le] at h; unfold Far; omega
    · have hne : q≠x := by unfold Far at gap; omega
      rcases hq with e|h
      · simp [Prod.ext_iff] at e; omega
      · exact (h (rowAtk w q x hne (by decide))).elim
    · rcases wall x hon.1 hon.2.1 hd with hk|hq'
      · exfalso; apply nowk; simp [KAdj,abs_le]; simp [abs_le] at hk; omega
      · rcases hq with e|h
        · simp at e
        · exact (h (upOne w q x hq')).elim
  · rintro ⟨rfl,hx,hxn,hd,hfar⟩
    refine ⟨by simp [OnBoard]; omega,?_,by simp,by simp [KAdj],Or.inr ?_⟩
    · simp [KAdj,abs_le]; simp [abs_le] at hd; omega
    · rw [downOne,abs_le]; unfold Far at hfar; omega

theorem inside_seal_win_three {n : ℕ} {w q b : ℤ} {qold : Sq} (hn : 4≤n)
    (setup : WMove n (w,3) qold (b,1) (w,3) (q,1)) (gap : Far b q)
    (wall : ∀ x : ℤ, 0≤x → x<n → |x-b|≤1 → |x-w|≤1 ∨ |x-q|≤1)
    (live : ∃ g, Landing n b q g)
    (follow : ∀ g, Landing n b q g →
      (∃ f, Escape n g q f) ∧
      ∃ k : ℤ, (0≤k ∧ k<n) ∧ |k-w|≤1 ∧ ∀ f, Escape n g q f → |k-f|≤1) :
    Win n 3 (w,3) qold (b,1) := by
  refine ⟨(w,3),(q,1),setup,?_,?_⟩
  · obtain ⟨g,hg⟩ := live
    exact Or.inr ⟨(g,0),(inside_replies gap hn wall g 0).2 ⟨rfl,hg⟩⟩
  · rintro ⟨g,y⟩ h
    obtain ⟨rfl,hg⟩ := (inside_replies gap hn wall g y).1 h
    obtain ⟨hl,k,hk,hs,hc⟩ := follow g hg
    exact ⟨by simp,rail_win_two hn hg.2.2.2 hk hs hl hc⟩

#print axioms inside_seal_win_three
#print axioms inside_replies
#print axioms seal_win_three
#print axioms rail_replies
#print axioms head_no_reply
#print axioms rail_win_two
end OMA.S_oeis_a225551.Rail




