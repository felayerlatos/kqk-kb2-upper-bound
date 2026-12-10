module
public import SolRules
@[expose] public section
namespace OMA.S_oeis_a225551.SolCert
open StraightTurn KnightRun
open EdgeBridge (After tr unshift atk atk_ok)

def Kids (n k : ℕ) (a : ℤ) (w q : Point) : List Point → Prop
  | [] => True
  | z::zs => Win n k (tr a w) (tr a q) (tr a z) ∧ Kids n k a w q zs

private theorem mem {n k a w q zs z} (p : Kids n k a w q zs) (hz : z∈zs) :
    Win n k (tr a w) (tr a q) (tr a z) := by
  induction zs with
  | nil => simp at hz
  | cons f rest ih =>
    rcases List.mem_cons.mp hz with rfl|h
    · exact p.1
    · exact ih p.2 h

def cover (v : Window) (w q b : Point) (zs : List Point) : Bool :=
  let rs := allowed v w q b
  guarded v b && (atk w q b || !rs.isEmpty) && rs.all fun z => decide (z≠q) && decide (z∈zs)

theorem fairAfter {n k a v} (fit : Fits n a v) (w q b : Point) (zs : List Point)
    (ok : cover v w q b zs=true) (kids : Kids n k a w q zs) :
    After n k (tr a w) (tr a q) (tr a b) := by
  simp only [cover,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨guard,live⟩,all⟩ := ok
  have spec := fun z => @replies_iff n a v w q b z fit guard
  refine ⟨?_,?_⟩
  · rcases live with check|can
    · exact Or.inl (atk_ok.mp check)
    · obtain ⟨z,h⟩ := List.exists_mem_of_ne_nil _ (by simpa using can : allowed v w q b≠[])
      exact Or.inr ⟨_,(spec z).mp h⟩
  · intro p bm
    obtain ⟨z,rfl⟩ := unshift a p
    obtain ⟨ne,h⟩ := all z ((spec z).mpr bm)
    exact ⟨by simpa using ne,mem kids h⟩

theorem fairMove {n k a v} (fit : Fits n a v) (w q b W Q : Point) (zs : List Point)
    (legal : whiteOK v w q b W Q=true) (ok : cover v W Q b zs=true) (kids : Kids n k a W Q zs) :
    Win n (k+1) (tr a w) (tr a q) (tr a b) :=
  ⟨_,_,white_of fit legal,fairAfter fit W Q b zs ok kids⟩
end OMA.S_oeis_a225551.SolCert
