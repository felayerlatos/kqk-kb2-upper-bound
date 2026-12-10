import U100Track

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun
open EdgeBridge (After)
set_option maxHeartbeats 8000000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

local macro "earlyGeo100" : tactic =>
  `(tactic| (simp [se100,OnBoard,KAdj,abs_le,Prod.ext_iff] at * <;> omega))

/-- In the preceding port replace the fixed upward king step by the
West turn. In the only case gaining an extra horizontal Black reply
toward the far side, the King saves one vertical step immediately. -/
theorem earlyWestStripeIf100 {n : ℕ} {s d y : ℤ}
    (size : 14≤s ∧ 2*s+3≤n) (levels : 4≤d ∧ d≤s-3)
    (byy : d-1≤y ∧ y≤s-1) (book : westDockSpec100 n d) (corner : westCornerSpec100 n d) :
    Win n (2*s).toNat (s,s+2) (s+4,s) (d,y) := by
  have q : WMove n (s+2,s) (s,s+4) (y,d) (s+2,s) (d-3,d+1) := by
    right
    refine ⟨rfl,by earlyGeo100,by earlyGeo100,by earlyGeo100,
      (-1,-1),by decide,(s-d+3).toNat,by omega,by earlyGeo100,?_⟩
    intro j lo hi
    earlyGeo100
  have band : se100 n (d-3) (d+1) y d := by earlyGeo100
  have above : d+1<s := by omega
  obtain ⟨F,G,a⟩ := seLive100 (by omega) band
  have result : Win n (2*s).toNat (s+2,s) (s,s+4) (y,d) := by
    rw [show (2*s).toNat=(2*s-1).toNat+1 by omega]
    refine ⟨_,_,q,Or.inr ⟨(F,G),(seReplies100 above band).2 a⟩,?_⟩
    rintro ⟨f,g⟩ r
    obtain ⟨adj,b⟩ := (seReplies100 above band).1 r
    have fu : f≤s := by earlyGeo100
    let h : ℤ := if f=s then s-1 else s
    have alt : (f=s ∧ h=s-1) ∨ (f≤s-1 ∧ h=s) := by dsimp [h];split <;> omega
    have hm : d+2≤h ∧ f+1≤2*s-h := by omega
    have willing : WMove n (s+2,s) (d-3,d+1) (f,g) (s+1,h) (d-3,d+1) := by
      left
      earlyGeo100
    have cap : d+1<h := by omega
    obtain ⟨a₁,a₂,alive⟩ := seLive100 (by omega) b
    refine ⟨by earlyGeo100,?_⟩
    rw [show (2*s-1).toNat=(2*s-2).toNat+1 by omega]
    refine ⟨_,_,willing,Or.inr ⟨(a₁,a₂),(seReplies100 cap b).2 alive⟩,?_⟩
    rintro ⟨u,v⟩ r'
    obtain ⟨adj',band'⟩ := (seReplies100 cap b).1 r'
    let length : ℕ := (h-d-2).toNat
    have clock : (s+d).toNat+length≤(2*s-2).toNat := by dsimp [length];omega
    have height : d+2+(length:ℤ)=h := by dsimp [length];omega
    have lower : u-1≤s+1 := by earlyGeo100
    have upper : s+1≤max (u+3) (d+3+(length:ℤ)) := by
      rcases alt with ⟨e,hr⟩|⟨e,hr⟩
      · apply le_trans _ (le_max_left ..)
        earlyGeo100
      · exact le_trans (by omega) (le_max_right ..)
    have progress := westTrack100 size (by omega) book corner length (i:=s+1) (x:=u) (y:=v)
      (by rw [height];earlyGeo100) (by earlyGeo100) lower upper band'
    have tail := liftBudget progress clock
    exact ⟨by earlyGeo100,by simpa only [height] using tail⟩
  simpa [Prod.swap] using swapWin result

#print axioms earlyWestStripeIf100
end OMA.S_oeis_a225551.SolUpper100

