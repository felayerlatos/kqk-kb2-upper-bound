module
public import SolRules

@[expose] public section
namespace OMA.S_oeis_a225551.SolHandoff.RingCert
open StraightTurn KnightRun OffsetBands
open EdgeBridge (After tr unshift atk atk_ok tr_eq)
set_option maxHeartbeats 250000
def frame : Window := ⟨0,17,17,true⟩
private theorem fit {n : ℕ} (big : 17<n) : Fits n 0 frame := by simp [Fits,frame]; omega

def cover (w q b : Point) (zs : List Point) : Bool :=
  let rs := allowed frame w q b
  guarded frame b && (atk w q b || !rs.isEmpty) && rs.all fun z => decide (z≠q) && decide (z∈zs)

theorem checkAfter {n k : ℕ} (big : 17<n) (w q b : Point) (zs : List Point)
    (ok : cover w q b zs=true) (kids : Chain n k w q zs) :
    After n k (tr 0 w) (tr 0 q) (tr 0 b) := by
  simp only [cover,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨guard,live⟩,all⟩ := ok
  have spec := fun z => @replies_iff n 0 frame w q b z (fit big) guard
  refine ⟨?_,?_⟩
  · rcases live with check|can
    · exact Or.inl (atk_ok.mp check)
    · obtain ⟨z,h⟩ := List.exists_mem_of_ne_nil _ (by simpa using can : allowed frame w q b≠[])
      exact Or.inr ⟨_,(spec z).mp h⟩
  · intro p bm
    obtain ⟨z,rfl⟩ := unshift 0 p
    obtain ⟨ne,h⟩ := all z ((spec z).mpr bm)
    exact ⟨by simpa using ne,member kids h⟩

theorem checkMove {n k : ℕ} (big : 17<n) (w q b W Q : Point) (zs : List Point)
    (mv : whiteOK frame w q b W Q=true) (ok : cover W Q b zs=true) (kids : Chain n k W Q zs) :
    Win n (k+1) (tr 0 w) (tr 0 q) (tr 0 b) :=
  ⟨_,_,white_of (fit big) mv,checkAfter big W Q b zs ok kids⟩

end OMA.S_oeis_a225551.SolHandoff.RingCert
