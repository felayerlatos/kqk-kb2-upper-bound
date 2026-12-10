import U112Use

namespace OMA.S_oeis_a225551.SolUpper112
open KnightRun Shared SolLower45 SolUpper98 SolUpper100 SolUpper104 SolUpper105
set_option maxHeartbeats 10000000
set_option linter.unnecessarySeqFocus false

local macro "walk112" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,abs_le,Prod.ext_iff,sw100] at * <;> omega))

/-- Same march as followNorth105. Carry the upper limit obtained by
allowing the king at most one file of travel per remaining turn. -/
theorem followNorthCapped112 {n k : ℕ} {u v c M : ℤ}
    (wall : 3≤u ∧ 3≤v ∧ u<n ∧ v<n)
    (mid : ∀ i x y, OnBoard n (i,v+1) → |i-x|≤1 →
      sw100 n u v x y → i≤M → Win n k (i,v+1) (u,v) (x,y))
    (limit : u-2≤c) (walk : ℕ)
    {i x y : ℤ} (wo : OnBoard n (i,v+1+(walk:ℤ)))
    (lo : min (c-(walk:ℤ)) (x-1)≤i) (hi : i≤x+1)
    (cap : i+(walk:ℤ)≤M) (band : sw100 n u v x y) :
    Win n (k+walk) (i,v+1+(walk:ℤ)) (u,v) (x,y) := by
  induction walk generalizing i x y with
  | zero =>
    simp only [Nat.cast_zero,add_zero,sub_zero] at lo wo cap ⊢
    have left : x-1≤i := by
      have b := band.2.1
      have z : x-1≤c := by omega
      rwa [min_eq_right z] at lo
    exact mid i x y wo (by simp [abs_le];omega) band cap
  | succ L ih =>
    let j := pressFile100 i x
    have step : |i-j|≤1 ∧ min i x≤j ∧ j≤max i x := by
      simp [j,pressFile100,min_def,max_def]
      repeat split
      all_goals (simp [abs_le];omega)
    have b : OnBoard n (x,y) := band.1
    have minj : 0≤min i x := le_min wo.1 b.1
    have maxj : max i x<(n:ℤ) := max_lt wo.2.1 b.2.1
    have jw : OnBoard n (j,v+1+(L:ℤ)) := by walk112
    have king : WMove n (i,v+1+((L+1:ℕ):ℤ)) (u,v) (x,y) (j,v+1+(L:ℤ)) (u,v) := by
      left
      walk112
    have above : v<v+1+(L:ℤ) := by omega
    obtain ⟨f,g,adj,ok⟩ := swLive100 wall band
    refine ⟨_,_,king,Or.inr ⟨(f,g),(swReplies100 above band).2 ⟨adj,ok⟩⟩,?_⟩
    rintro ⟨F,G⟩ m
    obtain ⟨close,nb⟩ := (swReplies100 above band).1 m
    have track := pressCatch105 (f:=F) (by walk112) lo hi
    have rule : c-((L+1:ℕ):ℤ)+1=c-(L:ℤ) := by omega
    rw [rule] at track
    have capNext : j+(L:ℤ)≤M := by
      have sides := abs_le.mp step.1
      omega
    exact ⟨by walk112,ih jw track.1 track.2 capNext nb⟩

theorem northApproachCapped112 {t : ℕ} (big : 16≤t)
    (tail : ∀ i x y : ℤ, OnBoard (board98 t) (i,(t:ℤ)-1) → |i-x|≤1 →
      sw100 (board98 t) ((t:ℤ)+1) ((t:ℤ)-2) x y → i≤(t:ℤ)-1 →
      Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,y))
    {d : ℤ} (case_ : d=-1 ∨ d=-2) :
    Win (board98 t) (3*t-6) (1,1) (at98 t (1,0)) (at98 t (d,1)) := by
  let L : ℕ := t-2
  let h : ℤ := (t:ℤ)-2+1+(L:ℤ)
  have e : h=(board98 t:ℤ)-2 := by dsimp [h,L,board98];omega
  have h1 : (t:ℤ)-2+1=(t:ℤ)-1 := by omega
  have base : Win (board98 t) (2*t-4+L) (1,h)
      ((t:ℤ)+1,(t:ℤ)-2) ((t:ℤ)+d,(t:ℤ)-3) := by
    exact followNorthCapped112 (n:=board98 t) (k:=2*t-4) (u:=(t:ℤ)+1) (v:=(t:ℤ)-2)
      (c:=(t:ℤ)-1) (M:=(t:ℤ)-1) (by simp [board98];omega)
      (by intro i x y A B C D; rw [h1] at A ⊢; exact tail i x y A B C D)
      (by omega) L
      (by change OnBoard (board98 t) (1,h); rw [e];simp [OnBoard,board98];omega)
      (by apply le_trans (min_le_left ..);dsimp [L];omega)
      (by omega) (by dsimp [L];omega) (by simp [sw100,OnBoard,board98];omega)
  have out := swapWin (DeepArrival.FileMirror.rotateWin (swapWin base))
  convert out using 1 <;>
    (try simp [Prod.swap,DeepArrival.FileMirror.rot,at98,add45,board98,L,Prod.ext_iff] at *) <;> omega

theorem rootLeftWithCap112 {t : ℕ} (large : 16≤t)
    (tail : ∀ i x y : ℤ, OnBoard (board98 t) (i,(t:ℤ)-1) → |i-x|≤1 →
      sw100 (board98 t) ((t:ℤ)+1) ((t:ℤ)-2) x y → i≤(t:ℤ)-1 →
      ¬closedAt105 ((t:ℤ)-2) i x y →
      Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,y)) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (-1,0)) := by
  refine leftRootIfNorth104 large (fun d dd=> northApproachCapped112 large ?_ dd)
  intro i x y wo near sq cap
  by_cases closed : closedAt105 ((t:ℤ)-2) i x y
  · exact knownReceivers105 large wo near sq closed
  · exact tail i x y wo near sq cap closed

def fourthCapped112 (t : ℕ) (x y : ℤ) : Prop :=
  38≤t ∧ y=(t:ℤ)-6 ∧ 9≤x

/-- All fourth-row seats at least nine files from the true west edge.
The only two shapes not in the short plans would move the king more
than one file per turn during the actual approach. -/
theorem fourthReachable112 {t : ℕ} {i x y : ℤ}
    (h : fourthCapped112 t x y) (cap : i≤(t:ℤ)-1) (lag : |i-x|≤1)
    (sq : sw100 (board98 t) ((t:ℤ)+1) ((t:ℤ)-2) x y) :
    Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,y) := by
  obtain ⟨big,row,west⟩ := h
  have fit : reachesFourth112 t i x y := by
    refine ⟨big,row,west,?_⟩
    by_cases far : 9≤(t:ℤ)+1-x
    · exact Or.inl far
    right
    let c : ℤ := (t:ℤ)+1-x
    let j : ℤ := i-x
    have hx := sq.2.1
    have nd := sq.2.2.2
    have j0 := abs_le.mp lag
    have bnd : c=1 ∨ c=2 ∨ c=3 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 := by
      dsimp [c]
      omega
    have js : j=-1 ∨ j=0 ∨ j=1 := by dsimp [j];omega
    change (j,c) ∈
      ([(-1,1),(-1,2),(-1,3),(-1,5),(-1,6),(-1,7),(-1,8),
        (0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(0,8),
        (1,3),(1,5),(1,6),(1,7),(1,8)] : List (ℤ × ℤ))
    rcases js with jL|jM|jR
    · rw [jL]
      rcases bnd with d|d|d|d|d|d|d <;> rw [d] <;> decide
    · rw [jM]
      rcases bnd with d|d|d|d|d|d|d <;> rw [d] <;> decide
    · rw [jR]
      have hc : 3≤c := by dsimp [j,c] at jR ⊢;omega
      have reduced : c=3 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 := by omega
      rcases reduced with d|d|d|d|d <;> rw [d] <;> decide
  exact fourthBand112 fit lag sq

#print axioms followNorthCapped112
#print axioms fourthReachable112
#print axioms rootLeftWithCap112
end OMA.S_oeis_a225551.SolUpper112
