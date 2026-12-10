module
public import R20Depth
@[expose] public section
namespace OMA.S_oeis_a225551.SolRim21
open KnightRun Shared SolRim20
set_option linter.unnecessarySeqFocus false
local macro "geo" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine] <;> omega))

private def safe (q f : ℤ×ℤ) : Prop := f=q ∨ ¬DefenseLine q f

private theorem deny {q f : ℤ×ℤ} (h : ¬safe q f) :
    f≠q ∧ DefenseLine q f := by
  constructor
  · exact fun e => h (Or.inl e)
  · by_contra off
    exact h (Or.inr off)

/-- The three rear/right choices can all be forbidden by the queen only
    at one of two points, excluding capture and the occupied black cell. -/
private theorem threeBlockers {u v x y : ℤ} (ne : (u,v)≠(x,y))
    (a : ¬safe (u,v) (x,y+1)) (b : ¬safe (u,v) (x+1,y+1))
    (c : ¬safe (u,v) (x+1,y)) :
    (u,v)=(x+1,y+2) ∨ (u,v)=(x+2,y+1) := by
  have A := deny a
  have B := deny b
  have C := deny c
  simp [DefenseLine,Prod.ext_iff] at A B C ne ⊢
  omega

/-- With the supporting king too far along x, at least one of the five
    non-descending neighbors survives every queen placement. -/
private theorem northPlan {u v x y : ℤ} (ne : (u,v)≠(x,y)) :
    ∃ f g : ℤ, x-1≤f ∧ f≤x+1 ∧ y≤g ∧ g≤y+1 ∧
      (f,g)≠(x,y) ∧ safe (u,v) (f,g) := by
  by_cases a : safe (u,v) (x-1,y+1)
  · exact ⟨x-1,y+1,by omega,by omega,by omega,by omega,by geo,a⟩
  by_cases b : safe (u,v) (x,y+1)
  · exact ⟨x,y+1,by omega,by omega,by omega,by omega,by geo,b⟩
  by_cases c : safe (u,v) (x+1,y+1)
  · exact ⟨x+1,y+1,by omega,by omega,by omega,by omega,by geo,c⟩
  by_cases d : safe (u,v) (x-1,y)
  · exact ⟨x-1,y,by omega,by omega,by omega,by omega,by geo,d⟩
  by_cases e : safe (u,v) (x+1,y)
  · exact ⟨x+1,y,by omega,by omega,by omega,by omega,by geo,e⟩
  have A := deny a
  have B := deny b
  have C := deny c
  have D := deny d
  have E := deny e
  simp [DefenseLine,Prod.ext_iff] at A B C D E ne
  exfalso
  omega

private theorem nonDescendingReply {n : ℕ} {i h u v x y f g : ℤ}
    (far : i+3≤x) (room : 1≤x ∧ x+1<n ∧ 0≤y ∧ y+1<n)
    (mx : x-1≤f ∧ f≤x+1) (my : y≤g ∧ g≤y+1) (ne : (f,g)≠(x,y))
    (s : safe (u,v) (f,g)) :
    BMove n (i,h) (u,v) (x,y) (f,g) := by
  have a : KAdj (x,y) (f,g) := ⟨Ne.symm ne,by geo,by geo⟩
  exact ⟨by geo,a,by geo,by geo,s.imp id (fun off => centre_not_attacked off)⟩

theorem northEscape {n : ℕ} {i h u v x y : ℤ}
    (far : i+3≤x) (room : 1≤x ∧ x+1<n ∧ 0≤y ∧ y+1<n) (ne : (u,v)≠(x,y)) :
    ∃ f g : ℤ, BMove n (i,h) (u,v) (x,y) (f,g) ∧
      x-1≤f ∧ f≤x+1 ∧ y≤g ∧ g≤y+1 := by
  obtain ⟨f,g,m1,m2,m3,m4,e,s⟩ := northPlan ne
  exact ⟨f,g,nonDescendingReply far room ⟨m1,m2⟩ ⟨m3,m4⟩ e s,m1,m2,m3,m4⟩

theorem northEastEscape {n : ℕ} {i h u v x y : ℤ}
    (far : i+3≤x) (room : 1≤x ∧ x+1<n ∧ 0≤y ∧ y+1<n) (ne : (u,v)≠(x,y))
    (p : (u,v)≠(x+1,y+2)) (q : (u,v)≠(x+2,y+1)) :
    ∃ f g : ℤ, BMove n (i,h) (u,v) (x,y) (f,g) ∧
      x≤f ∧ f≤x+1 ∧ y≤g ∧ g≤y+1 := by
  have put (f g : ℤ) (h1 : x≤f ∧ f≤x+1) (h2 : y≤g ∧ g≤y+1) (e : (f,g)≠(x,y))
      (S : safe (u,v) (f,g)) :
      ∃ f g : ℤ, BMove n (i,h) (u,v) (x,y) (f,g) ∧
        x≤f ∧ f≤x+1 ∧ y≤g ∧ g≤y+1 :=
    ⟨f,g,nonDescendingReply far room (by omega) h2 e S,h1.1,h1.2,h2.1,h2.2⟩
  by_cases a : safe (u,v) (x,y+1)
  · exact put x (y+1) (by omega) (by omega) (by geo) a
  by_cases b : safe (u,v) (x+1,y+1)
  · exact put (x+1) (y+1) (by omega) (by omega) (by geo) b
  by_cases c : safe (u,v) (x+1,y)
  · exact put (x+1) y (by omega) (by omega) (by geo) c
  exact False.elim ((threeBlockers ne a b c).elim p q)

theorem afterWhite {n : ℕ} {w q b W Q : ℤ×ℤ} (on : OnBoard n q) (ne : q≠b)
    (wm : WMove n w q b W Q) :
    W.1≤w.1+1 ∧ OnBoard n Q ∧ Q≠b ∧ (Q=q ∨ DefenseLine q Q) := by
  rcases wm with ⟨rfl,_,step,_⟩|⟨rfl,inb,_,neq,sl⟩
  · exact ⟨by simp [KAdj,abs_le] at step;omega,on,ne,Or.inl rfl⟩
  · refine ⟨by omega,inb,neq,Or.inr ?_⟩
    obtain ⟨d,hd,k,_,eq,_⟩ := sl
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases q with ⟨x,y⟩
    rcases Q with ⟨f,g⟩
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [DefenseLine,Prod.ext_iff] at eq ⊢ <;> omega

def roomOnHold (n d r : ℕ) (w b : ℤ×ℤ) : Prop :=
  (d:ℤ)+r≤b.1 ∧ b.1+(d:ℤ)+r<n ∧ (d:ℤ)≤b.2 ∧ b.2+(d:ℤ)+r<n ∧
  w.1+2*(r:ℤ)+2≤b.1

/-- Hold the current row depth for r legal replies, allowing the queen
    to change on every move. Then apply the old physical depth bound. -/
theorem holdNoTime {n d r : ℕ} {w q b : ℤ×ℤ} (pos : 1≤d)
    (on : OnBoard n q) (ne : q≠b) (hold : roomOnHold n d r w b) :
    ¬Win n (d+r) w q b := by
  induction r generalizing w q b with
  | zero =>
    unfold roomOnHold at hold
    simpa using depthBlocked (n:=n) (k:=d) on ne
      (by unfold covers;omega) (by unfold depth;omega)
  | succ r ih =>
    rintro ⟨W,Q,wm,_,all⟩
    have G := afterWhite on ne wm
    obtain ⟨x,y⟩ := b
    obtain ⟨i,h⟩ := W
    obtain ⟨u,v⟩ := Q
    unfold roomOnHold at hold
    obtain ⟨f,g,m,a1,a2,b1,b2⟩ :=
      northEscape (n:=n) (i:=i) (h:=h) (u:=u) (v:=v) (x:=x) (y:=y)
        (by dsimp at G hold;omega) (by dsimp at hold;omega) G.2.2.1
    have tail := all (f,g) m
    exact (ih G.2.1 (Ne.symm tail.1)
      (by unfold roomOnHold;dsimp at G hold ⊢;omega)) tail.2

/-- The old (15,13) queen cannot reach either blockade square on this
    pair of files. At a five-file gap this saves a full extra black
    tempo, including against a preparatory queen move. -/
theorem ninthBlocked {n : ℕ} {i h x : ℤ} (big : 25≤n) (xside : x=11 ∨ x=12)
    (far : i+5≤x) :
    ¬Win n 9 (i,h) (15,13) (x,7) := by
  rintro ⟨⟨I,H⟩,⟨u,v⟩,wm,_,all⟩
  have G := afterWhite (q:=((15:ℤ),13)) (by geo) (by geo) wm
  have qline := G.2.2.2
  simp [DefenseLine,Prod.ext_iff] at qline
  obtain ⟨f,g,m,a1,a2,b1,b2⟩ :=
    northEastEscape (n:=n) (i:=I) (h:=H) (u:=u) (v:=v) (x:=x) (y:=7)
      (by dsimp at G;omega) (by omega) G.2.2.1 (by geo) (by geo)
  have res := all (f,g) m
  exact holdNoTime (d:=7) (r:=1) (by decide) G.2.1 (Ne.symm res.1)
    (by unfold roomOnHold;dsimp at G ⊢;omega) res.2

#print axioms northEscape
#print axioms northEastEscape
#print axioms holdNoTime
#print axioms ninthBlocked
end OMA.S_oeis_a225551.SolRim21
