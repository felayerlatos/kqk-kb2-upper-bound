import U91Base

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared StraightTurn SolUpper91
open EdgeBridge (After tr tr_eq atk_ok unshift)
set_option linter.unnecessarySeqFocus false

/-- Only this receiver permits a left wall in addition to rank zero,
and its centre is the actual corner (0,0). -/
def floorCorner106 (r h : ℤ) : Window := ⟨0,r,h,true⟩

def cornerCover106 (r h : ℤ) (u t b : Point) (children : List Point) : Bool :=
  let p:=floorCorner106 r h
  let fs:=allowed p u t b
  guarded p b && (EdgeBridge.atk u t b || !fs.isEmpty) &&
    fs.all (fun f => decide (f≠t) && decide (f∈children))

private theorem getCorner106 {n k : ℕ} {u t f : Point} {children : List Point}
    (rows : Kids91 n k 0 u t children) (mem : f∈children) :
    Win n k (tr 0 u) (tr 0 t) (tr 0 f) := by
  induction children with
  | nil => contradiction
  | cons b r ih =>
    rcases List.mem_cons.mp mem with rfl|hr
    · exact rows.1
    · exact ih rows.2 hr

theorem fitCorner106 {n : ℕ} {r h : ℤ} (room : Room91 n 0 ⟨0,r,h⟩) :
    Fits n 0 (floorCorner106 r h) := by
  simpa [Room91,Fits,floorCorner106] using room

theorem cornerAfter106 {n k : ℕ} {r h : ℤ} {u t b : Point}
    {children : List Point}
    (room : Room91 n 0 ⟨0,r,h⟩) (check : cornerCover106 r h u t b children=true)
    (rows : Kids91 n k 0 u t children) :
    After n k (tr 0 u) (tr 0 t) (tr 0 b) := by
  have fits := fitCorner106 room
  simp only [cornerCover106,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨guard,live⟩,all⟩ := check
  refine ⟨?_,?_⟩
  · rcases live with chk|can
    · exact Or.inl (atk_ok.mp chk)
    · obtain ⟨f,mem⟩ := List.exists_mem_of_ne_nil _ (by
        simpa using can : allowed (floorCorner106 r h) u t b≠[])
      exact Or.inr ⟨tr 0 f,(replies_iff fits guard).1 mem⟩
  · intro f bm
    obtain ⟨z,rfl⟩ := unshift 0 f
    obtain ⟨ne,mem⟩ := all z ((replies_iff fits guard).2 bm)
    exact ⟨(fun e=>ne (tr_eq.mp e)), getCorner106 rows mem⟩

theorem cornerMove106 {n k : ℕ} {r h : ℤ} {w q b u t : Point}
    {children : List Point}
    (room : Room91 n 0 ⟨0,r,h⟩) (mv : whiteOK (floorCorner106 r h) w q b u t=true)
    (check : cornerCover106 r h u t b children=true) (rows : Kids91 n k 0 u t children) :
    Win n (k+1) (tr 0 w) (tr 0 q) (tr 0 b) :=
  ⟨_,_,white_of (fitCorner106 room) mv,cornerAfter106 room check rows⟩

#print axioms cornerMove106
end OMA.S_oeis_a225551.SolUpper106
