import L61Table

namespace OMA.S_oeis_a225551.SolLower61
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower47
open SolLower51 SolLower52 SolLower53 SolLower57 SolLower58 SolLower60
open private legalOff57 notBoth57 keepPair57 from L57Vane
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2000000

/-- Equality is kept along with the four ray strips, since a
covered neighboring Queen can be a legal capture. -/
def SamePane61 (q t : P45) : Prop :=
  ∀ z, Local61 z → (z=q ↔ z=t) ∧ (DefenseLine q z ↔ DefenseLine t z)

local macro "ray61" : tactic =>
  `(tactic| (simp [Local61,DefenseLine,Prod.ext_iff] at * <;> omega))

/-- Every ray signature on the whole finite pane occurs in
the checked table. Beyond the inner 19×19 box, two active ray
strips cannot intersect at a common Queen position. The strips
are x∈[-3,3], y∈[-2,3], x-y∈[-6,5], x+y∈[-5,6]. -/
theorem paneBasis61 (q : P45) (ne : q≠(0,0)) :
    ∃ t v, packCheck61 t v=true ∧ SamePane61 q t := by
  by_cases near : -9≤q.1 ∧ q.1≤9 ∧ -9≤q.2 ∧ q.2≤9
  · let i : Fin 19 := ⟨(q.1+9).toNat,by omega⟩
    let j : Fin 19 := ⟨(q.2+9).toNat,by omega⟩
    have e : ((i.val:ℤ)-9,(j.val:ℤ)-9)=q := by
      dsimp [i,j]; ray61
    have nz : ((i.val:ℤ)-9,(j.val:ℤ)-9) ≠ ((0,0):P45) := by rw [e]; exact ne
    obtain ⟨v,hv⟩ := nearDataOk61 i j (by
      by_contra! h
      exact nz (Prod.ext h.1 h.2))
    exact ⟨q,v,by rwa [e] at hv,fun _ _ => ⟨Iff.rfl,Iff.rfl⟩⟩
  · by_cases col : -3≤q.1 ∧ q.1≤3
    · let i : Fin 7 := ⟨(q.1+3).toNat,by omega⟩
      have ix : (i.val:ℤ)-3=q.1 := by dsimp [i]; omega
      refine ⟨(q.1,10),_,by simpa only [ix] using colDataOk61 i,?_⟩
      intro z hz
      ray61
    · by_cases row : -2≤q.2 ∧ q.2≤3
      · let i : Fin 6 := ⟨(q.2+2).toNat,by omega⟩
        have iy : (i.val:ℤ)-2=q.2 := by dsimp [i]; omega
        refine ⟨(10,q.2),_,by simpa only [iy] using rowDataOk61 i,?_⟩
        intro z hz
        ray61
      · by_cases dm : -6≤q.1-q.2 ∧ q.1-q.2≤5
        · let i : Fin 12 := ⟨(q.1-q.2+6).toNat,by omega⟩
          have iy : 16-(i.val:ℤ)=10-(q.1-q.2) := by dsimp [i]; omega
          refine ⟨(10,10-(q.1-q.2)),_,by simpa only [iy] using diffDataOk61 i,?_⟩
          intro z hz
          ray61
        · by_cases sm : -5≤q.1+q.2 ∧ q.1+q.2≤6
          · let i : Fin 12 := ⟨(q.1+q.2+5).toNat,by omega⟩
            have iy : (i.val:ℤ)-15=q.1+q.2-10 := by dsimp [i]; omega
            refine ⟨(10,q.1+q.2-10),_,by simpa only [iy] using sumDataOk61 i,?_⟩
            intro z hz
            ray61
          · refine ⟨(10,-3),_,noneDataOk61 (0:Fin 1),?_⟩
            intro z hz
            ray61

theorem readyCopy61 {q t f : P45} {R : List P45} (sig : SamePane61 q t)
    (h : Ready61 t f R) : Ready61 q f R := by
  refine ⟨h.1,?_⟩
  rcases h.2 with e|⟨hm,loc,off,steps⟩
  · exact Or.inl ((sig f h.1).1.mpr e)
  · exact Or.inr ⟨hm,loc,fun z hz a => off z hz ((sig z (loc z hz)).2.mp a),steps⟩

theorem paneLocal61 (q w : P45) (ne : q≠(0,0)) (far : ¬close57 (0,0) w) :
    ∃ f R, KAdj (0,0) f ∧ ¬close57 f w ∧ Ready61 q f R := by
  obtain ⟨t,v,hv,sig⟩ := paneBasis61 q ne
  obtain ⟨a,c,span,l,r⟩ := checkPack61 hv
  rcases notBoth57 span far with al|cr
  · exact ⟨v.a,v.left,a,al,readyCopy61 sig l⟩
  · exact ⟨v.c,v.right,c,cr,readyCopy61 sig r⟩

theorem staticStep61 {n : ℕ} {w q b : P45} {R : List P45}
    (here : b ∈ R) (good : Static61 q R) (on : ∀ p ∈ R, OnBoard n p)
    (far : ¬close57 b w) :
    ∃ f, BMove n w q b f ∧ f≠q ∧ f ∈ R := by
  obtain ⟨a,ha,c,hc,ad,cd,span⟩ := good.2 b here
  exact keepPair57 span far ⟨on a ha,ad,good.1 a ha,ha⟩ ⟨on c hc,cd,good.1 c hc,hc⟩

theorem kingFar61 {b w : P45} (st : w≠b) (sep : ¬KAdj w b) :
    ¬close57 b w := by
  intro a
  exact sep ⟨st,by simpa [close57,abs_sub_comm] using a⟩

#print axioms paneBasis61
#print axioms paneLocal61
end OMA.S_oeis_a225551.SolLower61
