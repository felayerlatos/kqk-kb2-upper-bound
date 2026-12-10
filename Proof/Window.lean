import BridgeFinish
namespace OMA.S_oeis_a225551.StraightTurn
open EdgeBridge (tr tr_eq near near_ok atk atk_ok travel travel_ok neighbors neighbor_ok unshift After)
abbrev Point := ℤ × ℤ

structure Window where
  lo : ℤ
  hi : ℤ
  top : ℤ
  leftWall : Bool

def Fits (n : ℕ) (a : ℤ) (v : Window) : Prop :=
  0 ≤ a+v.lo ∧ a+v.hi<n ∧ v.top<n ∧ (v.leftWall=true → a+v.lo=0)

def inside (v : Window) (p : Point) := decide (v.lo ≤ p.1 ∧ p.1 ≤ v.hi ∧ 0 ≤ p.2 ∧ p.2 ≤ v.top)
def guarded (v : Window) (b : Point) := decide ((v.leftWall=true ∨ v.lo<b.1) ∧ b.1<v.hi ∧ b.2<v.top)
def whiteOK (v : Window) (w q b u t : Point) : Bool :=
  (decide (t=q) && inside v u && near w u && decide (u≠q ∧ u≠b) && !near u b) ||
  (decide (u=w) && inside v t && decide (t≠w ∧ t≠b) && travel w b q t)
def allowed (v : Window) (w q b : Point) : List Point :=
  (neighbors b).filter fun z => inside v z && decide (z≠w) && !near z w && (decide (z=q) || !atk w q z)

theorem on_of {n a v p} (h : Fits n a v) (hp : inside v p=true) : OnBoard n (tr a p) := by
  simp [inside,Fits,OnBoard,tr] at *;omega

theorem white_of {n a v w q b u t} (h : Fits n a v) (m : whiteOK v w q b u t=true) :
    WMove n (tr a w) (tr a q) (tr a b) (tr a u) (tr a t) := by
  simp only [whiteOK,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at m
  simp only [WMove,ne_eq,tr_eq,← near_ok,← travel_ok]
  rcases m with ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩|⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
  · exact Or.inl ⟨h1,on_of h h2,h3,h4.1,h4.2,by simp [h5]⟩
  · exact Or.inr ⟨h1,on_of h h2,h3.1,h3.2,h4⟩

theorem replies_iff {n a v w q b z} (h : Fits n a v) (gb : guarded v b=true) :
    z ∈ allowed v w q b ↔ BMove n (tr a w) (tr a q) (tr a b) (tr a z) := by
  simp only [allowed,List.mem_filter,neighbor_ok,Bool.and_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,Bool.not_eq_true',BMove,ne_eq,tr_eq,← near_ok,← atk_ok]
  constructor
  · rintro ⟨st,⟨⟨⟨hz,hw⟩,adj⟩,safe⟩⟩
    exact ⟨on_of h hz,st,hw,by simpa using adj,by simpa using safe⟩
  · rintro ⟨on,st,hw,adj,safe⟩
    refine ⟨st,⟨⟨⟨?_,hw⟩,by simpa using adj⟩,by simpa using safe⟩⟩
    simp [Fits] at h; simp [guarded] at gb
    simp [EdgeBridge.near,abs_le] at st
    simp [OnBoard,EdgeBridge.tr] at on
    simp [inside];rcases gb.1 with closed|off
    · have := h.2.2.2 closed;omega
    · omega

inductive Plan where
  | move (w q : Point) (kids : List (Point × Plan)) : Plan

def afterOK (v : Window) : ℕ → Point → Point → Point → List (Point × Plan) → Bool
  | 0,w,q,b,_ => guarded v b && atk w q b && (allowed v w q b).isEmpty
  | k+1,w,q,b,kids =>
    let rs := allowed v w q b
    guarded v b && (atk w q b || !rs.isEmpty) && rs.all fun z =>
      decide (z≠q) && kids.any fun (p,.move u t ks) =>
        decide (p=z) && whiteOK v w q z u t && afterOK v k u t z ks

theorem after_sound {n a v} (frame : Fits n a v) (k : ℕ) : ∀ w q b kids,
    afterOK v k w q b kids = true → After n k (tr a w) (tr a q) (tr a b) := by
  induction k with
  | zero =>
    intro w q b kids h
    simp only [afterOK,Bool.and_eq_true,List.isEmpty_iff] at h
    obtain ⟨⟨gb,ch⟩,rs⟩ := h
    refine ⟨Or.inl (atk_ok.mp ch),?_⟩
    intro t ht
    obtain ⟨z,rfl⟩ := unshift a t
    have := (replies_iff frame gb).2 ht
    simp [rs] at this
  | succ k ih =>
    intro w q b kids h
    simp only [afterOK,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨gb,live⟩,branches⟩ := h
    refine ⟨?_,?_⟩
    · rcases live with atk0|alive
      · exact Or.inl (atk_ok.mp atk0)
      · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ (by simpa using alive : allowed v w q b ≠ [])
        exact Or.inr ⟨tr a z,(replies_iff frame gb).1 hz⟩
    · intro t ht
      obtain ⟨z,rfl⟩ := unshift a t
      obtain ⟨notq,branch⟩ := branches z ((replies_iff frame gb).2 ht)
      rw [List.any_eq_true] at branch
      obtain ⟨⟨p,plan⟩,_,ok⟩ := branch
      obtain ⟨u,t,ks⟩ := plan
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ⟨by simpa using notq,u |> tr a,t |> tr a,white_of frame ok.1.2,ih u t z ks ok.2⟩

end OMA.S_oeis_a225551.StraightTurn
