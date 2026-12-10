import WindowFacts
namespace OMA.S_oeis_a225551.EvenWindow
open KnightRun Shared
open private defense_attack_box from SharedRail
set_option linter.unnecessarySeqFocus false

def Band (r f y : ℤ) := 2≤f ∧ 0≤y ∧ y<r ∧ f-1≠r-y

/-- East distance is the first coordinate; the opposing king is west of file 1. -/
theorem trackReplies {n : ℕ} {h r f y i j : ℤ} (geo : 3≤r ∧ r<n ∧ h<n ∧ f+4≤h)
    (band : Band r f y) :
    BMove n (h-1,2) (1,r) (f,y) (i,j) ↔ KAdj (f,y) (i,j) ∧ Band r i j := by
  unfold Band at *
  constructor
  · rintro ⟨on,adj,_,_,safe⟩
    have delta:=adj
    simp [KAdj,Prod.ext_iff,abs_le] at delta
    have ne : (i,j)≠(1,r) := by simp [Prod.ext_iff];omega
    have miss : ¬ DefenseLine (1,r) (i,j) := fun line =>
      (safe.resolve_left ne) (defense_attack_box line ne (Or.inl (by dsimp;omega)))
    simp [DefenseLine] at miss
    simp [OnBoard] at on
    exact ⟨adj,by omega⟩
  · rintro ⟨adj,p⟩
    have delta:=adj
    simp [KAdj,Prod.ext_iff,abs_le] at delta
    exact ⟨by simp [OnBoard];omega,adj,by simp [Prod.ext_iff];omega,
      by simp [KAdj,abs_le,Prod.ext_iff];omega, Or.inr (centre_not_attacked (by simp [DefenseLine];omega))⟩

theorem trackLive {r f y : ℤ} (rank : 3≤r) (band : Band r f y) :
    ∃ i j, KAdj (f,y) (i,j) ∧ Band r i j := by
  unfold Band at *
  by_cases diag : f=r-y
  · let j:=if y=0 then 1 else y-1
    refine ⟨f+1,j,?_,?_⟩ <;> dsimp [j] <;> split_ifs <;>
      simp [KAdj,abs_le,Prod.ext_iff] <;> omega
  · exact ⟨f+1,y,by simp [KAdj,Prod.ext_iff],by omega⟩

end OMA.S_oeis_a225551.EvenWindow
