import L90Safer

namespace OMA.S_oeis_a225551.SolUpper91
open KnightRun StraightTurn
open EdgeBridge (tr tr_eq atk atk_ok unshift)

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

structure Hull91 where
  left : ℤ
  right : ℤ
  top : ℤ
deriving DecidableEq

def Hull91.window (p : Hull91) : Window := ⟨p.left,p.right,p.top,false⟩

/-- Only rank zero is a true edge of the certificate. The other
three sides of its hull have to fit inside the actual board. -/
def Room91 (n : ℕ) (a : ℤ) (p : Hull91) : Prop :=
  0≤a+p.left ∧ a+p.right<n ∧ p.top<n

theorem windowFits91 {n : ℕ} {a : ℤ} {p : Hull91} (h : Room91 n a p) :
    Fits n a p.window := by
  simpa [Room91,Fits,Hull91.window] using h

def Cover91 (p : Hull91) (u t b : Point) (children : List Point) : Bool :=
  let replies := allowed p.window u t b
  guarded p.window b && (atk u t b || !replies.isEmpty) &&
    replies.all (fun f => decide (f≠t) && decide (f∈children))

def Kids91 (n k : ℕ) (a : ℤ) (u t : Point) : List Point → Prop
  | [] => True
  | f::fs => Win n k (tr a u) (tr a t) (tr a f) ∧ Kids91 n k a u t fs

private theorem kid91 {n k : ℕ} {a : ℤ} {u t f : Point} {children : List Point}
    (rows : Kids91 n k a u t children) (mem : f∈children) :
    Win n k (tr a u) (tr a t) (tr a f) := by
  induction children with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with rfl|rest
    · exact rows.1
    · exact ih rows.2 rest

theorem checkedAfter91 {n k : ℕ} {a : ℤ} {p : Hull91} {u t b : Point}
    {children : List Point} (room : Room91 n a p) (check : Cover91 p u t b children=true)
    (rows : Kids91 n k a u t children) :
    EdgeBridge.After n k (tr a u) (tr a t) (tr a b) := by
  have fits := windowFits91 room
  simp only [Cover91,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨guard,live⟩,all⟩ := check
  refine ⟨?_,?_⟩
  · rcases live with atk|can
    · exact Or.inl (atk_ok.mp atk)
    · obtain ⟨f,mem⟩ := List.exists_mem_of_ne_nil _ (by simpa using can : allowed p.window u t b≠[])
      exact Or.inr ⟨tr a f,(replies_iff fits guard).1 mem⟩
  · intro f bm
    obtain ⟨z,rfl⟩ := unshift a f
    obtain ⟨ne,mem⟩ := all z ((replies_iff fits guard).2 bm)
    exact ⟨(fun e=>ne (tr_eq.mp e)),kid91 rows mem⟩

theorem checkedMove91 {n k : ℕ} {a : ℤ} {p : Hull91} {w q b u t : Point}
    {children : List Point} (room : Room91 n a p)
    (move : whiteOK p.window w q b u t=true) (check : Cover91 p u t b children=true)
    (rows : Kids91 n k a u t children) :
    Win n (k+1) (tr a w) (tr a q) (tr a b) :=
  ⟨_,_,white_of (windowFits91 room) move,checkedAfter91 room check rows⟩

def place91 (d : ℤ) (mirror : Bool) (p : Point) : Point :=
  (d+(if mirror then -p.1 else p.1),p.2)

def Wire91 (p c : Hull91) (d : ℤ) (mirror : Bool) : Prop :=
  p.left≤d+(if mirror then -c.right else c.left) ∧
  d+(if mirror then -c.left else c.right)≤p.right ∧ c.top≤p.top

instance (p c : Hull91) (d : ℤ) (m : Bool) : Decidable (Wire91 p c d m) := by
  unfold Wire91
  infer_instance

/-- This bridge moves the local origin with a Black reply and
may reflect it. It cannot introduce a spurious board side. -/
theorem link91 {n k h : ℕ} {a d : ℤ} {p c : Hull91} {m : Bool} {w q b : Point}
    (room : Room91 n a p) (wire : Wire91 p c d m) (time : h≤k)
    (win : ∀ x, Room91 n x c → Win n h (tr x w) (tr x q) (tr x b)) :
    Win n k (tr a (place91 d m w)) (tr a (place91 d m q)) (tr a (place91 d m b)) := by
  cases m
  · have fit : Room91 n (a+d) c := by simp [Room91,Wire91] at *;omega
    have eq (t : Point) : tr (a+d) t=tr a (place91 d false t) := by
      simp [tr,place91,add_assoc]
    simpa only [eq] using liftBudget (win (a+d) fit) time
  · let x : ℤ := (n:ℤ)-1-(a+d)
    have fit : Room91 n x c := by
      simp [Room91,Wire91] at room wire ⊢
      dsimp [x]
      omega
    have eq (t : Point) : DeepArrival.FileMirror.rot n (tr x t)=tr a (place91 d true t) := by
      simp [DeepArrival.FileMirror.rot,tr,place91,x]
      omega
    simpa only [eq] using liftBudget (DeepArrival.FileMirror.rotateWin (win x fit)) time

#print axioms checkedAfter91
#print axioms checkedMove91
#print axioms link91
end OMA.S_oeis_a225551.SolUpper91
