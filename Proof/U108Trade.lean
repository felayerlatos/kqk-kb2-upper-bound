import U108Obstruction
import U98Gap

namespace OMA.S_oeis_a225551.SolUpper108
open KnightRun Shared SolLower38 SolLower45 SolLower90 SolUpper98 SolUpper100
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-- At the first trade in the high counterline, a king step using
the unchanged queen really does exclude the selected next Black
move. It is one move of a possible hybrid, not an induction claim. -/
theorem highTradeStep108 {a : ℕ} (big : 14≤a) :
    let n := 8*a+7
    let x : ℤ := 2*(a:ℤ)-2
    WMove n (x,x+5) (x+2,x) (x+1,x-2) (x-1,x+4) (x+2,x) ∧
    (∀ f g : ℤ, BMove n (x-1,x+4) (x+2,x) (x+1,x-2) (f,g) ↔
      OnBoard n (f,g) ∧ hookMenu108 true (x+1) (x-2) f g) ∧
    ¬ BMove n (x-1,x+4) (x+2,x) (x+1,x-2) (x,x-2) := by
  dsimp only
  have E : ∀ f g : ℤ, BMove (8*a+7) (2*(a:ℤ)-3,2*(a:ℤ)+2) (2*(a:ℤ),2*(a:ℤ)-2)
      (2*(a:ℤ)-1,2*(a:ℤ)-4) (f,g) ↔ OnBoard (8*a+7) (f,g) ∧
      hookMenu108 true (2*(a:ℤ)-1) (2*(a:ℤ)-4) f g := by
    intro f g
    have top := hookReplies108 (n:=8*a+7) (i:=2*(a:ℤ)-3) (h:=2*(a:ℤ)+2)
      (x:=2*(a:ℤ)-1) (y:=2*(a:ℤ)-4) (f:=f) (g:=g) true (by simp [OnBoard];omega) (by omega)
    have qeq : hookQueen108 true (2*(a:ℤ)-1) (2*(a:ℤ)-4)=(2*(a:ℤ),2*(a:ℤ)-2) := by
      unfold hookQueen108
      simp [Prod.ext_iff] <;> omega
    rw [qeq] at top
    exact top
  have eW : (2*(a:ℤ)-2-1,2*(a:ℤ)-2+4)=(2*(a:ℤ)-3,2*(a:ℤ)+2) := by
    apply Prod.ext <;> dsimp <;> omega
  have eQ : (2*(a:ℤ)-2+2,2*(a:ℤ)-2)=(2*(a:ℤ),2*(a:ℤ)-2) := by
    apply Prod.ext <;> dsimp <;> omega
  have eB : (2*(a:ℤ)-2+1,2*(a:ℤ)-2-2)=(2*(a:ℤ)-1,2*(a:ℤ)-4) := by
    apply Prod.ext <;> dsimp <;> omega
  have ep : 2*(a:ℤ)-2+1=2*(a:ℤ)-1 ∧ 2*(a:ℤ)-2-2=2*(a:ℤ)-4 := by omega
  refine ⟨Or.inl (by simp [OnBoard,KAdj,abs_le,Prod.ext_iff];omega),?_,?_⟩
  · simpa only [eW,eQ,eB,ep.1,ep.2] using E
  · intro no
    simp only [eW,eQ,eB,ep.1,ep.2] at no
    have m := (E (2*(a:ℤ)-2) (2*(a:ℤ)-4)).1 no
    simp [hookMenu108] at m
    omega

/-- One useful King move followed by a permanent orientation switch
still arrives too late on the independent second counterline. -/
theorem highSingleTradeLate108 {a : ℕ} (big : 14≤a) :
    ¬ Win (8*a+7) 9 (2*(a:ℤ)-3,2*(a:ℤ)+2) (2,3) (1,0) := by
  intro win
  have gap := fileBill108 (by omega) (by simp [OnBoard];omega) win
  dsimp at gap
  omega

/-- A different use of the hook: the king can be well on the
near-WEST side. Attacks in the one-step Black neighborhood are
unblocked as long as the king is still at least three files off. -/
private theorem aheadReply108 {n : ℕ} {i h x y f g : ℤ}
    (away : i+3≤x) :
    BMove n (i,h) (x+2,y+1) (x,y) (f,g) ↔
    OnBoard n (f,g) ∧ hookMenu108 false x y f g := by
  constructor
  · rintro ⟨on,adj,_,_,safe⟩
    simp [KAdj,abs_le,ne_eq,Prod.ext_iff] at adj
    have neq : (f,g)≠(x+2,y+1) := by simp [Prod.ext_iff];omega
    have free : ¬ DefenseLine (x+2,y+1) (f,g) := fun ray =>
      (safe.resolve_left neq) (centre_attack_leftBelow ray neq (Or.inl (by dsimp;omega)))
    simp [DefenseLine] at free
    exact ⟨on,by simp [hookMenu108];omega⟩
  · rintro ⟨on,menu⟩
    simp [hookMenu108] at menu
    refine ⟨on,?_,?_,?_,Or.inr (centre_not_attacked ?_)⟩
    all_goals simp [KAdj,abs_le,ne_eq,Prod.ext_iff,DefenseLine] <;> omega

/-- Comparison at the other first reply (+1,-1). Along the previously
verified common ingress and one actual check reply, the queen
is already a hook. The king can use the turn to move toward it.
This covers the real menu but it is not a mate certificate. -/
theorem eastReplyHookChoice108 {t : ℕ} (big : 16≤t) :
    let n := board98 t
    RootLine38 n (1,1) (1,0) (at98 t (1,-1)) 3 1 (4,4) (at98 t (2,1)) (at98 t (0,0)) ∧
    WMove n (4,4) (at98 t (2,1)) (at98 t (0,0)) (4,4) (at98 t (2,0)) ∧
    BMove n (4,4) (at98 t (2,0)) (at98 t (0,0)) (at98 t (0,-1)) ∧
    WMove n (4,4) (at98 t (2,0)) (at98 t (0,-1)) (5,5) (at98 t (2,0)) ∧
    (∀ f g : ℤ, BMove n (5,5) (at98 t (2,0)) (at98 t (0,-1)) (f,g) ↔
      OnBoard n (f,g) ∧ hookMenu108 false (t:ℤ) ((t:ℤ)-1) f g) ∧
    upperT90 n-7=3*t-11 := by
  dsimp only
  have a := commonSeatPaths98 big (d:=(1,-1)) (Or.inr rfl)
  have c := centerCheckLow98 big
  refine ⟨a.1,c.1,(c.2.1 (0,-1)).2 (by decide),?_,?_,?_⟩
  · left
    simp [at98,add45,board98,OnBoard,KAdj,abs_le,ne_eq,Prod.ext_iff]
    omega
  · intro f g
    have T := aheadReply108 (n:=board98 t) (i:=5) (h:=5) (x:=(t:ℤ))
      (y:=(t:ℤ)-1) (f:=f) (g:=g) (by omega)
    simpa [at98,add45,sub_eq_add_neg] using T
  · simp [upperT90,board98];omega

#print axioms highTradeStep108
#print axioms highSingleTradeLate108
#print axioms eastReplyHookChoice108
end OMA.S_oeis_a225551.SolUpper108
