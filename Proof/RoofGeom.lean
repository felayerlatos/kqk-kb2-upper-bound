import WestBands
namespace OMA.S_oeis_a225551.WestClock
open KnightRun Shared EvenWindow DeepArrival
open EdgeBridge (After)
open private defense_attack_box from SharedRail
set_option linter.unnecessarySeqFocus false

theorem shifted {n : ℕ} (a h r f y i j : ℤ)
    (geo : 1≤a ∧ 3≤r ∧ r<n ∧ a+h<n ∧ f+4≤h) (band : Band r f y) :
    BMove n (a+h-1,2) (a+1,r) (a+f,y) (a+i,j) ↔
      KAdj (f,y) (i,j) ∧ Band r i j := by
  unfold Band at *
  constructor
  · rintro ⟨on,adj,_,_,safe⟩
    have delta:=adj
    simp [KAdj,Prod.ext_iff,abs_le] at delta
    have ne : (a+i,j)≠(a+1,r) := by simp [Prod.ext_iff];omega
    have miss : ¬DefenseLine (a+1,r) (a+i,j) := fun line =>
      (safe.resolve_left ne) (defense_attack_box line ne (Or.inl (by dsimp;omega)))
    simp [DefenseLine] at miss
    simp [OnBoard] at on
    exact ⟨by simpa [KAdj,Prod.ext_iff] using adj,by omega⟩
  · rintro ⟨adj,p⟩
    have delta:=adj
    simp [KAdj,Prod.ext_iff,abs_le] at delta
    exact ⟨by simp [OnBoard];omega,by simpa [KAdj,Prod.ext_iff] using adj,
      by simp [Prod.ext_iff];omega,by simp [KAdj,abs_le,Prod.ext_iff];omega,
      Or.inr (centre_not_attacked (by simp [DefenseLine];omega))⟩

end OMA.S_oeis_a225551.WestClock
