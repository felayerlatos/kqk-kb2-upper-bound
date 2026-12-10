import U100Port

namespace OMA.S_oeis_a225551.SolUpper101
open KnightRun StraightTurn SolUpper91
open EdgeBridge (After tr atk atk_ok)
set_option linter.unnecessarySeqFocus false

def baseWindow101 : Window := ⟨0,22,22,true⟩

theorem baseFits101 {n : ℕ} (big : 22<n) : Fits n 0 baseWindow101 := by
  simp [Fits,baseWindow101]
  omega

def coverBase101 (u v b : Point) (children : List Point) : Bool :=
  let rs := allowed baseWindow101 u v b
  guarded baseWindow101 b && (atk u v b || !rs.isEmpty) &&
    rs.all (fun f => decide (f≠v) && decide (f∈children))

private theorem useBaseKid101 {n k : ℕ} {u v f : Point} {children : List Point}
    (cert : Kids91 n k 0 u v children) (mem : f∈children) :
    Win n k u v f := by
  induction children with
  | nil => simp at mem
  | cons a as ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · simpa [tr] using cert.1
    · exact ih cert.2 later

theorem checkedBaseAfter101 {n k : ℕ} {u v b : Point} {children : List Point}
    (big : 22<n) (ok : coverBase101 u v b children=true)
    (cert : Kids91 n k 0 u v children) : After n k u v b := by
  have fits := baseFits101 big
  simp only [coverBase101,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨guard,live⟩,all⟩ := ok
  refine ⟨?_,?_⟩
  · rcases live with c|moves
    · have h := (atk_ok (a:=0)).mp c
      exact Or.inl (by simpa [tr] using h)
    · obtain ⟨f,mem⟩ := List.exists_mem_of_ne_nil _
        (by simpa using moves : allowed baseWindow101 u v b≠[])
      have h := (replies_iff fits guard).1 mem
      exact Or.inr ⟨f,by simpa [tr] using h⟩
  · intro f m
    have trans : BMove n (tr 0 u) (tr 0 v) (tr 0 b) (tr 0 f) := by
      simpa [tr] using m
    obtain ⟨ne,mem⟩ := all f ((replies_iff fits guard).2 trans)
    exact ⟨ne,useBaseKid101 cert mem⟩

theorem checkedBaseMove101 {n k : ℕ} {w q b u v : Point} {children : List Point}
    (big : 22<n) (move : whiteOK baseWindow101 w q b u v=true)
    (ok : coverBase101 u v b children=true) (cert : Kids91 n k 0 u v children) :
    Win n (k+1) w q b := by
  have basic := white_of (baseFits101 big) move
  exact ⟨u,v,by simpa [tr] using basic,checkedBaseAfter101 big ok cert⟩

#print axioms checkedBaseAfter101
#print axioms checkedBaseMove101
end OMA.S_oeis_a225551.SolUpper101

