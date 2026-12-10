import U112Use
import U109Joint

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolLower45 SolUpper98 SolUpper100 SolUpper104 SolUpper105 SolUpper109
set_option maxHeartbeats 10000000
set_option linter.unnecessarySeqFocus false

local macro "rightWalk" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,abs_le,Prod.ext_iff,sw100] at * <;> omega))

/-- Same march as followNorth105. Carry the upper limit obtained by
allowing the king at most one file of travel per remaining turn. -/
theorem followRightAvoidCapped {n k : ℕ} {u v c M : ℤ}
    (wall : 3≤u ∧ 3≤v ∧ u<n ∧ v<n)
    (mid : ∀ i x y, OnBoard n (i,v+1) → x-2≤i → i≤x+1 →
      sw100 n u v x y → i≤M → ¬(i=M ∧ x=M-1) → Win n k (i,v+1) (u,v) (x,y))
    (limit : u-3≤c) (walk : ℕ)
    {i x y : ℤ} (wo : OnBoard n (i,v+1+(walk:ℤ)))
    (lo : min (c-(walk:ℤ)) (x-1)≤i ∨ (walk=0 ∧ x-2≤i)) (hi : i≤x+1)
    (cap : i+(walk:ℤ)≤M) (band : sw100 n u v x y)
    (avoid : walk=0 → ¬(i=M ∧ x=M-1)) :
    Win n (k+walk) (i,v+1+(walk:ℤ)) (u,v) (x,y) := by
  induction walk generalizing i x y with
  | zero =>
    simp only [Nat.cast_zero,add_zero,sub_zero] at lo wo cap ⊢
    have left : x-2≤min c (x-1) := by have b:=band.2.1; exact le_min (by omega) (by omega)
    exact mid i x y wo (lo.elim (le_trans left) And.right) hi band cap (avoid rfl)
  | succ L ih =>
    have baseLo := lo.resolve_right (by omega)
    let guard : Prop := L=0 ∧ i=M-1 ∧ x=M
    let j := if guard then i else pressFile100 i x
    have step : |i-j|≤1 ∧ min i x≤j ∧ j≤max i x := by
      by_cases hold : guard
      · simp [j,hold]
      · simp [j,hold,pressFile100,min_def,max_def]
        repeat split
        all_goals (simp [abs_le];omega)
    have b : OnBoard n (x,y) := band.1
    have minj : 0≤min i x := le_min wo.1 b.1
    have maxj : max i x<(n:ℤ) := max_lt wo.2.1 b.2.1
    have jw : OnBoard n (j,v+1+(L:ℤ)) := by rightWalk
    have king : WMove n (i,v+1+((L+1:ℕ):ℤ)) (u,v) (x,y) (j,v+1+(L:ℤ)) (u,v) := by
      left
      rightWalk
    have above : v<v+1+(L:ℤ) := by omega
    obtain ⟨f,g,adj,ok⟩ := swLive100 wall band
    refine ⟨_,_,king,Or.inr ⟨(f,g),(swReplies100 above band).2 ⟨adj,ok⟩⟩,?_⟩
    rintro ⟨F,G⟩ m
    obtain ⟨close,nb⟩ := (swReplies100 above band).1 m
    have A := close
    simp only [KAdj,abs_le,Prod.fst,Prod.snd] at A
    have track : (min (c-(L:ℤ)) (F-1)≤j ∨ (L=0 ∧ F-2≤j)) ∧ j≤F+1 := by
      by_cases hold : guard
      · have h : L=0 ∧ i=M-1 ∧ x=M := hold
        simp only [j,if_pos hold]
        exact ⟨Or.inr ⟨h.1,by omega⟩,by omega⟩
      · have z := pressCatch105 (f:=F) (by rightWalk) baseLo hi
        have rule : c-((L+1:ℕ):ℤ)+1=c-(L:ℤ) := by omega
        rw [rule] at z
        simpa only [j,if_neg hold] using (And.intro (Or.inl z.1) z.2 :
          (min (c-(L:ℤ)) (F-1)≤pressFile100 i x ∨ (L=0 ∧ F-2≤pressFile100 i x)) ∧ pressFile100 i x≤F+1)
    have capNext : j+(L:ℤ)≤M := by
      have sides := abs_le.mp step.1
      omega
    have nextAvoid : L=0 → ¬(j=M ∧ F=M-1) := by
      rintro l ⟨jj,ff⟩
      by_cases hold : guard
      · have h : L=0 ∧ i=M-1 ∧ x=M := hold
        simp only [j,if_pos hold] at jj
        omega
      · have k : i≤M-1 := by omega
        have v : x≥M := by
          have m := step.2.2
          rw [max_def] at m
          split at m <;> omega
        have xx : x=M := by omega
        have sides := abs_le.mp step.1
        have ii : i=M-1 := by omega
        exact hold ⟨l,ii,xx⟩
    exact ⟨by rightWalk,ih jw track.1 track.2 capNext nb nextAvoid⟩

theorem approachRightAvoidCapped {t : ℕ} (big : 16≤t)
    (tail : ∀ i x y : ℤ, OnBoard (board98 t) (i,(t:ℤ)-1) → x-2≤i → i≤x+1 →
      sw100 (board98 t) ((t:ℤ)+2) ((t:ℤ)-2) x y → i≤(t:ℤ)-1 → ¬(i=(t:ℤ)-1 ∧ x=(t:ℤ)-2) →
      Win (board98 t) (2*t-5) (i,(t:ℤ)-1) ((t:ℤ)+2,(t:ℤ)-2) (x,y))
    {d : ℤ} (case_ : d=-1 ∨ d=0) :
    Win (board98 t) (3*t-7) (1,1) (at98 t (2,0)) (at98 t (d,1)) := by
  let L : ℕ := t-2
  let h : ℤ := (t:ℤ)-2+1+(L:ℤ)
  have e : h=(board98 t:ℤ)-2 := by dsimp [h,L,board98];omega
  have h1 : (t:ℤ)-2+1=(t:ℤ)-1 := by omega
  have base : Win (board98 t) (2*t-5+L) (1,h)
      ((t:ℤ)+2,(t:ℤ)-2) ((t:ℤ)+d,(t:ℤ)-3) := by
    exact followRightAvoidCapped (n:=board98 t) (k:=2*t-5) (u:=(t:ℤ)+2) (v:=(t:ℤ)-2)
      (c:=(t:ℤ)-1) (M:=(t:ℤ)-1) (by simp [board98];omega)
      (by intro i x y A B H C D E; rw [h1] at A ⊢; exact tail i x y A B H C D (by omega))
      (by omega) L
      (by change OnBoard (board98 t) (1,h); rw [e];simp [OnBoard,board98];omega)
      (Or.inl (by apply le_trans (min_le_left ..);dsimp [L];omega))
      (by omega) (by dsimp [L];omega) (by simp [sw100,OnBoard,board98];omega)
      (by intro z;dsimp [L] at z;omega)
  have out := swapWin (DeepArrival.FileMirror.rotateWin (swapWin base))
  convert out using 1 <;>
    (try simp [Prod.swap,DeepArrival.FileMirror.rot,at98,add45,board98,L,Prod.ext_iff] at *) <;> omega


def rightAvoidInterior (t : ℕ) : Prop :=
  ∀ i x y : ℤ, OnBoard (board98 t) (i,(t:ℤ)-1) →
    x-2≤i → i≤x+1 → i≤(t:ℤ)-1 →
    sw100 (board98 t) ((t:ℤ)+2) ((t:ℤ)-2) x y → 1≤x → 1≤y →
    ¬(i=(t:ℤ)-1 ∧ x=(t:ℤ)-2) →
    Win (board98 t) (arriveClock109 t 4) (i,(t:ℤ)-1)
      ((t:ℤ)+2,(t:ℤ)-2) (x,y)

theorem rightRootAvoidCapped {t : ℕ} (big : 16≤t) (tail : rightAvoidInterior t) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (1,-1)) := by
  apply eastRootBeforeNorth109 big
  intro d D
  apply approachRightAvoidCapped big ?_ D
  intro i x y W lo hi B cap avoid
  let s : ℤ := (t:ℤ)-2
  have S : (14:ℤ)≤s ∧ ((board98 t):ℤ)=2*s+3 ∧ (3:ℤ)≤4 ∧ (4:ℤ)≤4 := by
    dsimp [board98,s];omega
  have ck : (2*s+3-4).toNat=arriveClock109 t 4 := by simp [arriveClock109,s];omega
  have H : s+1=(t:ℤ)-1 := by dsimp [s];omega
  have Q : s+4=(t:ℤ)+2 := by dsimp [s];omega
  have clockFix : arriveClock109 t 4=2*t-5 := by simp [arriveClock109];omega
  by_cases north : y=0
  · subst y
    have v := sharedNorthEdge109 (s:=s) (p:=4) S (by rwa [H]) ⟨by omega,hi⟩
      ⟨B.1.1,by have b:=B.2.1;omega⟩
    simpa only [ck,H,Q,s,clockFix] using v
  by_cases west : x=0
  · subst x
    have v := sharedWestEdge109 (s:=s) (p:=4) S ⟨W.1,by omega⟩
      ⟨B.1.2.2.1,by have e:=B.2.2.1;dsimp [s];omega⟩
    simpa only [ck,H,Q,s,clockFix] using v
  have v := tail i x y W lo hi cap B (by have a:=B.1.1;omega)
    (by have a:=B.1.2.2.1;omega) avoid
  simpa only [clockFix] using v

#print axioms rightRootAvoidCapped
end OMA.S_oeis_a225551.NearWestRecovery
