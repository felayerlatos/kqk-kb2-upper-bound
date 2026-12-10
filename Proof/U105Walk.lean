import U104EarlyBook
import U103Wall

namespace OMA.S_oeis_a225551.SolUpper105
open KnightRun Shared SolLower45 SolUpper98 SolUpper100 SolUpper103
open EdgeBridge (After)
set_option maxHeartbeats 6900000
set_option linter.unnecessarySeqFocus false

local macro "w105" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,abs_le,Prod.ext_iff,sw100] at * <;> omega))

/-- The White king can track both coordinates during the approach.
The lower file bank is the smaller of the catch-up line and Black's
one-file lag. It does not assume a chosen Black route. -/
theorem pressCatch105 {i x f c : ℤ} (next : |x-f|≤1)
    (lo : min c (x-1)≤i) (hi : i≤x+1) :
    min (c+1) (f-1)≤pressFile100 i x ∧ pressFile100 i x≤f+1 := by
  simp only [abs_le] at next
  by_cases go : i+1≤x
  · have eq : pressFile100 i x=i+1 := by simp [pressFile100,min_eq_left go,max_eq_right (by omega : i-1≤i+1)]
    rw [eq]
    refine ⟨?_,by omega⟩
    by_cases cost : c≤x-1
    · rw [min_eq_left cost] at lo
      exact le_trans (min_le_left ..) (by omega)
    · rw [min_eq_right (by omega)] at lo
      exact le_trans (min_le_right ..) (by omega)
  · have eq : pressFile100 i x=x := by
      simp [pressFile100,min_eq_right (by omega : x≤i+1),max_eq_right (by omega : i-1≤x)]
    rw [eq]
    exact ⟨le_trans (min_le_right ..) (by omega),by omega⟩

/-- Rank zero is the *actual* North edge after reflection. Carrier
k pays the receiver, and exactly one white turn is spent per descent
of the king. The queen never slides during this starting approach. -/
theorem followNorth105 {n k : ℕ} {u v c : ℤ}
    (wall : 3≤u ∧ 3≤v ∧ u<n ∧ v<n)
    (mid : ∀ i x y, OnBoard n (i,v+1) → |i-x|≤1 →
      sw100 n u v x y → Win n k (i,v+1) (u,v) (x,y))
    (limit : u-2≤c) (walk : ℕ)
    {i x y : ℤ} (wo : OnBoard n (i,v+1+(walk:ℤ)))
    (lo : min (c-(walk:ℤ)) (x-1)≤i) (hi : i≤x+1)
    (band : sw100 n u v x y) :
    Win n (k+walk) (i,v+1+(walk:ℤ)) (u,v) (x,y) := by
  induction walk generalizing i x y with
  | zero =>
    simp only [Nat.cast_zero,add_zero,sub_zero] at lo wo ⊢
    have left : x-1≤i := by
      have b := band.2.1
      have z : x-1≤c := by omega
      rwa [min_eq_right z] at lo
    exact mid i x y wo (by simp [abs_le];omega) band
  | succ L ih =>
    let j := pressFile100 i x
    have step : |i-j|≤1 ∧ min i x≤j ∧ j≤max i x := by
      simp [j,pressFile100,min_def,max_def]
      repeat split
      all_goals (simp [abs_le];omega)
    have b : OnBoard n (x,y) := band.1
    have minj : 0≤min i x := le_min wo.1 b.1
    have maxj : max i x<(n:ℤ) := max_lt wo.2.1 b.2.1
    have jw : OnBoard n (j,v+1+(L:ℤ)) := by w105
    have king : WMove n (i,v+1+((L+1:ℕ):ℤ)) (u,v) (x,y) (j,v+1+(L:ℤ)) (u,v) := by
      left
      w105
    have above : v<v+1+(L:ℤ) := by omega
    obtain ⟨f,g,adj,ok⟩ := swLive100 wall band
    refine ⟨_,_,king,Or.inr ⟨(f,g),(swReplies100 above band).2 ⟨adj,ok⟩⟩,?_⟩
    rintro ⟨F,G⟩ m
    obtain ⟨close,nb⟩ := (swReplies100 above band).1 m
    have track := pressCatch105 (f:=F) (by w105) lo hi
    have rule : c-((L+1:ℕ):ℤ)+1=c-(L:ℤ) := by omega
    rw [rule] at track
    exact ⟨by w105,ih jw track.1 track.2 nb⟩

/-- Same no-extra-tempo march for the two actual northern responses
to Q(t+1,t). At the handoff the horizontal king lag is at most one;
the black king is still in the real North rectangle. -/
theorem northApproach105 {t : ℕ} (big : 16≤t)
    (tail : ∀ i x y : ℤ, OnBoard (board98 t) (i,(t:ℤ)-1) → |i-x|≤1 →
      sw100 (board98 t) ((t:ℤ)+1) ((t:ℤ)-2) x y →
      Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,y))
    {d : ℤ} (case_ : d=-1 ∨ d=-2) :
    Win (board98 t) (3*t-6) (1,1) (at98 t (1,0)) (at98 t (d,1)) := by
  let L : ℕ := t-2
  let h : ℤ := (t:ℤ)-2+1+(L:ℤ)
  have e : h=(board98 t:ℤ)-2 := by dsimp [h,L,board98];omega
  have h1 : (t:ℤ)-2+1=(t:ℤ)-1 := by omega
  have base : Win (board98 t) (2*t-4+L) (1,h)
      ((t:ℤ)+1,(t:ℤ)-2) ((t:ℤ)+d,(t:ℤ)-3) := by
    exact followNorth105 (n:=board98 t) (k:=2*t-4) (u:=(t:ℤ)+1) (v:=(t:ℤ)-2)
      (c:=(t:ℤ)-1) (by simp [board98];omega)
      (by intro i x y A B C; rw [h1] at A ⊢; exact tail i x y A B C)
      (by omega) L
      (by change OnBoard (board98 t) (1,h); rw [e];simp [OnBoard,board98];omega)
      (by apply le_trans (min_le_left ..);dsimp [L];omega)
      (by omega) (by simp [sw100,OnBoard,board98];omega)
  have out := swapWin (DeepArrival.FileMirror.rotateWin (swapWin base))
  convert out using 1 <;>
    (try simp [Prod.swap,DeepArrival.FileMirror.rot,at98,add45,board98,L,Prod.ext_iff] at *) <;> omega

#print axioms pressCatch105
#print axioms followNorth105
#print axioms northApproach105
end OMA.S_oeis_a225551.SolUpper105
