import L49Lead

namespace OMA.S_oeis_a225551.SolLower49
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower43 SolLower45 SolLower46 SolLower47 SolLower48
open private addFan47 addHop47 reverseHop47 from L47Fan
open private belowMove46 from L46Rail
open private rightRay47 from L47Trap
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

local macro "geo49" : tactic =>
  `(tactic| (simp [KAdj,DefenseLine,OnBoard,Prod.ext_iff,abs_le] at * <;> omega))

/-- The three non-east, non-down choices, even if the old seat has
just been checked. The only obstructions beyond capture distance
are these two ray intersections. -/
theorem upWedge49 {q : P45} (ne : q≠(0,0)) (apart : ¬KAdj q (0,0)) :
    (¬DefenseLine q (-1,0) ∨ ¬DefenseLine q (0,1) ∨ ¬DefenseLine q (-1,1)) ∨
    q=(-2,1) ∨ q=(-1,2) := by
  by_cases a : ¬DefenseLine q (-1,0)
  · exact Or.inl (Or.inl a)
  by_cases b : ¬DefenseLine q (0,1)
  · exact Or.inl (Or.inr (Or.inl b))
  by_cases c : ¬DefenseLine q (-1,1)
  · exact Or.inl (Or.inr (Or.inr c))
  right
  push Not at a b c
  geo49

/-- The first possible step into the physical two-row strip.
Keep the true target-depth on the one selected reply. Either
stay interior, capture, or enter the retired strip already paired.
There is no hypothesis that the old queen's line misses the king. -/
theorem stripGate49 {n : ℕ} {v : View46} {U Q b : P45}
    (size : 4≤n) (old : OnBoard n b) (onQ : OnBoard n Q) (no : Q≠b)
    (row : (view46 n v b).2=2) (room : 1≤(view46 n v b).1)
    (far : 5≤(view46 n v U).2) :
    ∃ f, BMove n U Q b f ∧
      (f=Q ∨
        sideDist42 n (target46 v) b≤sideDist42 n (target46 v) f ∧
        (2≤(view46 n v f).2 ∨ Rail46 n v (sideDist42 n (target46 v) b) Q f)) := by
  by_cases close : KAdj Q b
  · have diff := abs_le.mp ((viewAdj46 n v Q b).2 close).2.2
    have rep := belowMove46 (v:=v) (w:=U) onQ (reverseHop47 close)
      (by omega) (Or.inl rfl)
    exact ⟨Q,rep,Or.inl rfl⟩
  let o := view46 n v b
  let q := sub45 o (view46 n v Q)
  let f : P45 → P45 := fun u=>put46 n v (add45 o u)
  have atQ : add45 o q=view46 n v Q := by simp [q,add45,sub45,Prod.ext_iff]
  have atB : add45 o (0,0)=view46 n v b := by simp [o,add45,Prod.ext_iff]
  have atF (u : P45) : view46 n v (f u)=add45 o u := viewPut46 n v _
  have off : ¬KAdj q (0,0) := by
    intro h
    have a := (addHop47 o q (0,0)).2 h
    rw [atQ,atB] at a
    exact close ((viewAdj46 n v Q b).1 a)
  have eq : q≠(0,0) := by
    intro h
    have z : view46 n v Q=view46 n v b := by rw [←atQ,h,atB]
    exact no (by simpa only [putView46] using congrArg (put46 n v) z)
  have y (u : P45) : (view46 n v (f u)).2=2+u.2 := by
    rw [atF]
    simp [add45,o,row]
  have free (u : P45) (h : ¬DefenseLine q u) : ¬DefenseLine Q (f u) := by
    intro z
    have h' := (viewLine46 n v Q (f u)).2 z
    rw [←atQ,atF] at h'
    exact h ((addFan47 o q u).1 h')
  have fit (u : P45) (hx : -1≤u.1 ∧ u.1≤0) (hy : -2≤u.2 ∧ u.2≤1) :
      OnBoard n (f u) ∧ sideDist42 n (target46 v) b≤sideDist42 n (target46 v) (f u) := by
    have a := (viewBoard46 n v b).2 old
    constructor
    · apply (viewBoard46 n v (f u)).1
      rw [atF]
      simp [OnBoard,add45,o,row] at a ⊢
      omega
    · rw [←viewTarget46,←viewTarget46,atF]
      simp [add45,o] <;> omega
  have hop (u u' : P45) (h : KAdj u u') : KAdj (f u) (f u') := by
    apply (viewAdj46 n v (f u) (f u')).1
    rw [atF,atF]
    exact (addHop47 o u u').2 h
  have startHop (u : P45) (h : KAdj (0,0) u) : KAdj b (f u) := by
    apply (viewAdj46 n v b (f u)).1
    rw [←atB,atF]
    exact (addHop47 o (0,0) u).2 h
  have inside (u : P45) (hx : -1≤u.1 ∧ u.1≤0) (hy : 0≤u.2 ∧ u.2≤1)
      (h : KAdj (0,0) u) (off : ¬DefenseLine q u) : ∃ g, BMove n U Q b g ∧
        (g=Q ∨ sideDist42 n (target46 v) b≤sideDist42 n (target46 v) g ∧
          (2≤(view46 n v g).2 ∨ Rail46 n v (sideDist42 n (target46 v) b) Q g)) := by
    have ok := fit u hx (by omega)
    have rep := belowMove46 (v:=v) (w:=U) ok.1 (startHop u h)
      (by rw [y]; omega) (Or.inr (centre_not_attacked (free u off)))
    exact ⟨f u,rep,Or.inr ⟨ok.2,Or.inl (by rw [y]; omega)⟩⟩
  have rim (u u' : P45) (hx : -1≤u.1 ∧ u.1≤0) (hx' : -1≤u'.1 ∧ u'.1≤0)
      (hy : u.2= -1) (hy' : u'.2= -2)
      (h : KAdj (0,0) u) (pair : KAdj u u')
      (off : ¬DefenseLine q u) (off' : ¬DefenseLine q u') : ∃ g, BMove n U Q b g ∧
        (g=Q ∨ sideDist42 n (target46 v) b≤sideDist42 n (target46 v) g ∧
          (2≤(view46 n v g).2 ∨ Rail46 n v (sideDist42 n (target46 v) b) Q g)) := by
    have a := fit u hx (by omega)
    have c := fit u' hx' (by omega)
    have freeU := free u off
    have rep := belowMove46 (v:=v) (w:=U) a.1 (startHop u h)
      (by rw [y]; omega) (Or.inr (centre_not_attacked freeU))
    refine ⟨f u,rep,Or.inr ⟨a.2,Or.inr ⟨f u',a.1,c.1,?_,?_,a.2,c.2,hop u u' pair,freeU,free u' off'⟩⟩⟩
    · rw [y]; omega
    · rw [y]; omega
  rcases upWedge49 eq off with (h|h|h)|ex|ex
  · exact inside (-1,0) (by decide) (by decide) (by simp [KAdj,Prod.ext_iff,abs_le]) h
  · exact inside (0,1) (by decide) (by decide) (by geo49) h
  · exact inside (-1,1) (by decide) (by decide) (by geo49) h
  · exact rim (-1,-1) (-1,-2) (by decide) (by decide) rfl rfl (by simp [KAdj,Prod.ext_iff,abs_le]) (by simp [KAdj,Prod.ext_iff,abs_le])
      (by rw [ex]; simp [DefenseLine]) (by rw [ex]; simp [DefenseLine])
  · exact rim (0,-1) (0,-2) (by decide) (by decide) rfl rfl (by simp [KAdj,Prod.ext_iff,abs_le]) (by simp [KAdj,Prod.ext_iff,abs_le])
      (by rw [ex]; simp [DefenseLine]) (by rw [ex]; simp [DefenseLine])

/-- All White moves are handled from the same interface, without
preselecting which ray White will play. If a winning move exists,
at its selected first strip reply the exact rail bill is due now.
The round itself cannot count as a matched advance on the live side. -/
theorem stripStep49 {n k : ℕ} {v : View46} {w q b U Q : P45}
    (size : 4≤n) (st : Start n w q b) (mv : WMove n w q b U Q)
    (all : ∀ f, BMove n U Q b f → f≠Q ∧ Win n k U Q f)
    (only : Only46 n (k+1) w b (target46 v))
    (row : (view46 n v b).2=2) (room : 1≤(view46 n v b).1)
    (far : 5≤(view46 n v U).2) (gap : (k:ℤ)+2≤(view46 n v U).2) :
    ∃ f, BMove n U Q b f ∧ Win n k U Q f ∧
      jointStep47 n (target46 v) w U b f=0 ∧
      sideDist42 n (target46 v) b≤sideDist42 n (target46 v) f ∧
      (2≤(view46 n v f).2 ∨
        Rail46 n v (sideDist42 n (target46 v) b) Q f ∧
        sumDepth49 n (target46 v) U b-1≤(k:ℤ)) := by
  have on : OnBoard n Q := by
    rcases mv with p|p
    · rw [p.1]; exact st.2.1
    · exact p.2.1
  have no : Q≠b := by
    rcases mv with p|p
    · rw [p.1]; exact st.2.2.2.2.1
    · exact p.2.2.2.1
  obtain ⟨f,rep,gate⟩ := stripGate49 (v:=v) size st.2.2.1 on no row room far
  obtain ⟨noc,win⟩ := all f rep
  obtain ⟨stock,here⟩ := gate.resolve_left noc
  have zero : jointStep47 n (target46 v) w U b f=0 := by
    unfold jointStep47
    split <;> omega
  refine ⟨f,rep,win,zero,stock,?_⟩
  rcases here with up|rail
  · exact Or.inl up
  · have bill := railBill46 (by omega : 2≤n) (stepStart st mv rep noc) win
      (onlyStep46 only mv rep) gap rail
    exact Or.inr ⟨rail, by simpa only [sumDepth49,add_comm] using bill⟩

private theorem sameRow49 {w q b : P45} (neq : q≠b) (row : q.2=b.2)
    (clear : q.2≠w.2) : Attacked w q b := by
  by_cases r : q.1<b.1
  · exact rightRay47 (s:=0) (by decide) r (by simp [row]) (Or.inr ⟨rfl,clear⟩)
  have lt : b.1<q.1 := by by_contra! h; apply neq; simp [Prod.ext_iff,row]; omega
  let t := (q.1-b.1).toNat
  have len : (t:ℤ)=q.1-b.1 := by dsimp [t]; omega
  refine ⟨(-1,0),by decide,t,by omega,?_,?_⟩
  · simp [Prod.ext_iff,row,len]
  · intro j lo hi h
    have y := congrArg Prod.snd h
    exact clear (by simpa using y)

/-- Every actual one-step entrance to the literal lower48 mouth
from off the true edge admits the north mirror on the very same
White move. This is a Queen turn, hence no matched cost, and the
alternative preserves the actual surviving east depth. -/
theorem literalMouth49 {n r : ℕ} {w q b : P45}
    (size : 3*(r:ℤ)+9≤(n:ℤ))
    (st : Start n w q b) (off : 1≤b.2)
    (mv : WMove n w q b (lipW48 n r 0 0) (lipQ48 n r 0))
    (entry : BMove n (lipW48 n r 0 0) (lipQ48 n r 0) b (lipX48 n r,0)) :
    lipQ48 n r 0≠q ∧
    BMove n (lipW48 n r 0 0) (lipQ48 n r 0) b (lipX48 n r,2) ∧
    sideDist42 n .east (lipX48 n r,2)=sideDist42 n .east (lipX48 n r,0) := by
  have a := entry.2.1
  have row : b.2=1 := by geo49
  have oldW : 1<w.2 := by
    rcases mv with king|queen
    · have h := king.2.2.1
      simp [KAdj,abs_le,lipW48] at h
      omega
    · have h := congrArg Prod.snd queen.1
      simp [lipW48] at h
      omega
  have changed : lipQ48 n r 0≠q := by
    intro same
    have r : q.2=b.2 := by rw [←same]; simp [lipQ48,row]
    have clear : q.2≠w.2 := by omega
    exact st.2.2.2.2.2.2.2 (sameRow49 st.2.2.2.2.1 r clear)
  refine ⟨changed,⟨by simp [OnBoard,lipX48]; omega,by geo49,?_,?_,?_⟩,rfl⟩
  · simp [lipW48,Prod.ext_iff] <;> omega
  · simp [lipW48,KAdj,abs_le]
  · right
    apply centre_not_attacked
    simp [DefenseLine,lipQ48] <;> omega

#print axioms upWedge49
#print axioms stripGate49
#print axioms stripStep49
#print axioms literalMouth49
end OMA.S_oeis_a225551.SolLower49
