import U106Diagonal
import U103Wall

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolLower45 SolUpper100 SolUpper103 SolUpper105
open EdgeBridge (After)
set_option maxHeartbeats 10500000
set_option linter.unnecessarySeqFocus false

def box107 (n : ℕ) (c r x y : ℤ) : Prop :=
  sw100 n c r x y ∨ se100 n c r x y

local macro "b107" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,DefenseLine,abs_le,Prod.ext_iff,sw100,se100,box107] at * <;> omega))

theorem boxInside107 {n : ℕ} {c r x y : ℤ} (b : box107 n c r x y) :
    OnBoard n (x,y) ∧ x≠c ∧ y<r := by
  rcases b with h|h <;> b107

/-- Starting with a newly moved queen may give check. The separation
condition excludes capture even on that first black turn. -/
theorem startSe107 {n k : ℕ} {c r i h x y : ℤ}
    (wall : 0≤c ∧ c+3<n ∧ 3≤r ∧ r<n) (high : r<h)
    (old : OnBoard n (x,y) ∧ c<x ∧ y<r) (apart : c+2≤x ∨ y≤r-2)
    (tail : ∀ f g, KAdj (x,y) (f,g) → se100 n c r f g →
      Win n k (i,h) (c,r) (f,g)) :
    After n k (i,h) (c,r) (x,y) := by
  refine ⟨?_,?_⟩
  · by_cases checked : x+y=c+r
    · exact Or.inl (defense_attack_box (by b107) (by b107) (Or.inr (by b107)))
    · have current : se100 n c r x y := by b107
      obtain ⟨f,g,m⟩ := seLive100 wall current
      exact Or.inr ⟨(f,g),(seReplies100 high current).2 m⟩
  · rintro ⟨f,g⟩ ⟨ob,adj,_,_,safe⟩
    have ne : (f,g)≠((c,r):P45) := by b107
    have clear : ¬DefenseLine (c,r) (f,g) := fun line =>
      (safe.resolve_left ne) (defense_attack_box line ne (Or.inr (by b107)))
    exact ⟨ne,tail f g adj (by b107)⟩

theorem stayBox107 {n k : ℕ} {c r i h x y : ℤ}
    (wall : 3≤c ∧ c+3<n ∧ 3≤r ∧ r<n) (high : r<h)
    (B : box107 n c r x y)
    (tail : ∀ f g, KAdj (x,y) (f,g) → box107 n c r f g → Win n k (i,h) (c,r) (f,g)) :
    After n k (i,h) (c,r) (x,y) := by
  rcases B with h0|h1
  · obtain ⟨f,g,live⟩ := swLive100 (by omega) h0
    refine ⟨Or.inr ⟨(f,g),(swReplies100 high h0).2 live⟩,?_⟩
    rintro ⟨f,g⟩ m
    have a := (swReplies100 high h0).1 m
    exact ⟨by have b:=a.2;b107,tail f g a.1 (Or.inl a.2)⟩
  · obtain ⟨f,g,live⟩ := seLive100 (by omega) h1
    refine ⟨Or.inr ⟨(f,g),(seReplies100 high h1).2 live⟩,?_⟩
    rintro ⟨f,g⟩ m
    have a := (seReplies100 high h1).1 m
    exact ⟨by have b:=a.2;b107,tail f g a.1 (Or.inr a.2)⟩

theorem pressBounds107 {i x : ℤ} :
    |pressFile100 i x-i|≤1 ∧ min i x≤pressFile100 i x ∧ pressFile100 i x≤max i x := by
  simp [pressFile100,min_def,max_def]
  repeat split
  all_goals (simp [abs_le];omega)

theorem pressLag107 {i x f L : ℤ} (L0 : 2≤L)
    (before : |i-x|≤L) (adj : |x-f|≤1) : |pressFile100 i x-f|≤L := by
  simp [pressFile100,min_def,max_def] 
  repeat split
  all_goals (simp [abs_le] at *;omega)

/-- Equal king and roof descent use exactly one tempo per rank.
The horizontal interval is paid by its expansion, not by adding
a second journey for the king. -/
theorem marchDrop107 {n k : ℕ} {c r lo hi L : ℤ}
    (wall : 3≤c ∧ c+3<n ∧ 3≤r ∧ r<n) (L0 : 2≤L)
    (recv : ∀ j x y, OnBoard n (j,r+1) → box107 n c r x y →
       lo≤j ∧ lo≤x ∧ j≤hi ∧ x≤hi → |j-x|≤L →
       Win n k (j,r+1) (c,r) (x,y))
    (steps : ℕ) {i x y : ℤ} (wo : OnBoard n (i,r+1+(steps:ℤ)))
    (inside : lo+(steps:ℤ)≤i ∧ lo+steps≤x ∧ i≤hi-steps ∧ x≤hi-steps)
    (near : |i-x|≤L) (old : box107 n c r x y) :
    Win n (k+steps) (i,r+1+(steps:ℤ)) (c,r) (x,y) := by
  induction steps generalizing i x y with
  | zero =>
    simp only [Nat.cast_zero,add_zero,sub_zero] at wo inside ⊢
    exact recv i x y wo old inside near
  | succ s ih =>
    let j := pressFile100 i x
    have track : |j-i|≤1 ∧ min i x≤j ∧ j≤max i x := pressBounds107
    have on := (boxInside107 old).1
    have mi : 0≤min i x := le_min wo.1 on.1
    have ma : max i x<(n:ℤ) := max_lt wo.2.1 on.2.1
    have w : OnBoard n (j,r+1+(s:ℤ)) := by b107
    have m : WMove n (i,r+1+((s+1:ℕ):ℤ)) (c,r) (x,y) (j,r+1+(s:ℤ)) (c,r) := by
      left
      have dr := (boxInside107 old).2.2
      b107
    refine ⟨_,_,m,stayBox107 wall (by omega) old ?_⟩
    intro f g a b
    have part : lo+(s:ℤ)≤j ∧ lo+s≤f ∧ j≤hi-s ∧ f≤hi-s := by
      simp [KAdj,abs_le] at a
      b107
    exact ih w part (pressLag107 L0 near (by simp [KAdj,abs_le] at a ⊢;omega)) b

/-- An actually deep king permits a single long queen drop on the
current file, irrespective of which side of that file is occupied. -/
theorem dropCycle107 {n k : ℕ} {c r a j f g L A B : ℤ}
    (wall : 3≤c ∧ c+3<n ∧ r+1<n)
    (wo : OnBoard n (j,r+1)) (box : box107 n c r f g)
    (deep : 3≤a ∧ a<r ∧ g≤a-2) (lag : 2≤L ∧ |j-f|≤L)
    (span : A≤j ∧ A≤f ∧ j≤B ∧ f≤B)
    (recv : ∀ i x y, OnBoard n (i,a+1) → box107 n c a x y →
       A-(r-a+1)≤i ∧ A-(r-a+1)≤x ∧ i≤B+(r-a+1) ∧ x≤B+(r-a+1) →
       |i-x|≤L+1 → Win n k (i,a+1) (c,a) (x,y)) :
    Win n (k+(r-a).toNat+1) (j,r+1) (c,r) (f,g) := by
  let m := (r-a).toNat
  have ma : (m:ℤ)=r-a := by dsimp [m];omega
  have w : 3≤c ∧ c+3<n ∧ 3≤a ∧ a<n := by omega
  have mv : WMove n (j,r+1) (c,r) (f,g) (j,r+1) (c,a) := by
    right
    have F := boxInside107 box
    refine ⟨rfl,by b107,by b107,by b107,
      (0,-1),by decide,m,by omega,by b107,?_⟩
    intro t h0 h1 E
    b107
  have bridge : ∀ x y, KAdj (f,g) (x,y) → box107 n c a x y →
      Win n (k+m) (j,r+1) (c,a) (x,y) := by
    intro x y adj nb
    have axis : |f-x|≤1 := by simp [KAdj,abs_le] at adj ⊢;omega
    have next : |j-x|≤L+1 := by simp [abs_le] at axis lag ⊢;omega
    have wr : a+1+(m:ℤ)=r+1 := by omega
    have bounds : r-a+1=(m:ℤ)+1 := by omega
    have q := marchDrop107 (lo:=A-(r-a+1)) (hi:=B+(r-a+1)) (L:=L+1)
      w (by omega) recv
      m (i:=j) (x:=x) (y:=y) (by rwa [wr])
      (by simp [abs_le] at axis;omega) next nb
    simpa only [wr] using q
  have after : After n (k+m) (j,r+1) (c,a) (f,g) := by
    rcases box with b|b
    · exact startSw105 (by omega) (by omega)
        ⟨b.1,b.2.1,by omega⟩ (Or.inr (by omega))
        (fun x y adj nb=>bridge x y adj (Or.inl nb))
    · exact startSe107 (by omega) (by omega)
        ⟨b.1,b.2.1,by omega⟩ (Or.inr (by omega))
        (fun x y adj nb=>bridge x y adj (Or.inr nb))
  exact ⟨_,_,mv,after⟩

#print axioms pressLag107
#print axioms marchDrop107
#print axioms dropCycle107
end OMA.S_oeis_a225551.SolUpper107
