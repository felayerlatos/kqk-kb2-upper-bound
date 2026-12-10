import EvenHistory
namespace OMA.S_oeis_a225551.EvenWindow
open KnightRun Shared EastSwitch SouthTurn Delayed
set_option linter.unnecessarySeqFocus false

/-- C measures distance from the east wall, t is half the even board size.
The two actual first-west bands need only one free integer each. -/
def Bands (n : ℕ) (t : ℤ) : Prop := ∀ (C d : ℤ), 2≤C → d=0 ∨ d=1 →
  C≤t-4+d →
  Win n ((n:ℤ)-3+C-2*d).toNat (2,2) ((n:ℤ)-1-C,C+4-2*d) ((n:ℤ)-4-C,C+3-2*d)

theorem bandIff {n : ℕ} (t : ℤ) (face : (n:ℤ)=2*t) (size : 6≤t) :
    WestOnly n t ↔ Bands n t := by
  constructor
  · intro west C d lo mode hi
    let j:=(t-4+2*d-C).toNat
    have ji : (j:ℤ)=t-4+2*d-C := by dsimp [j];omega
    have di : (d.toNat:ℤ)=d := by omega
    have h:=west j d.toNat (by omega) (by omega)
    dsimp only at h
    have w:=h (by omega)
    convert w using 1 <;> (try simp [Prod.ext_iff]) <;> omega
  · intro bands j d bound one
    dsimp only
    intro inner
    let C:ℤ:=(n:ℤ)-1-(t+3+j-2*d)
    have eqC : C=(n:ℤ)-1-(t+3+j-2*d) := rfl
    have h:=bands C d (by omega) (by omega) (by omega)
    convert h using 1 <;> (try simp [Prod.ext_iff]) <;> omega

theorem reducedFourth {n : ℕ} (t : ℤ) (face : (n:ℤ)=2*t) (sz : 5≤t)
    (bands : 6≤t → Bands n t) :
    Win n (2*n-3-n/2-3) (2,2) (t+2,t+1) (t+1,t-1) := by
  by_cases big : 6≤t
  · exact fourth t face sz ((bandIff t face big).2 (bands big))
  · have en : n=10 := by omega
    have et : t=5 := by omega
    subst n;subst t
    have h:=gate (n:=10) (Or.inl rfl) 5 (Or.inr rfl)
    exact opening (n:=10) (t:=5) (by decide) (fun z hz =>
      (h.2 z ((SouthTurn.replies (n:=10) (u:=8) (v:=5) (by decide) _).2 hz)).2)

/-- A straight southeast transport ending in a chosen *west* reply. The
previous black turns always select southeast, all on the physical board. -/
private theorem transport {n : ℕ} (k : ℕ) (u v : ℤ) (w q : Sq)
    (room : 7≤u ∧ u+k<(n:ℤ)-1 ∧ 2≤v-k ∧ v<n)
    (mount : WMove n w q (u-2,v-1) (2,2) (u,v)) :
    Line n (k+1) w q (u-2,v-1) (2,2) (u+k,v-k) (u+k-3,v-k-1) := by
  induction k generalizing u v w q with
  | zero =>
    have b:=(SouthTurn.replies (n:=n) (u:=u) (v:=v) (by omega) _).2 (Or.inr (Or.inr rfl))
    simpa using Line.step mount b (.nil _ _ _)
  | succ k ih =>
    have ray : SouthTurn.Replies u v (u-1,v-2) := Or.inr (Or.inl rfl)
    have b:=(SouthTurn.replies (n:=n) (u:=u) (v:=v) (by omega) _).2 ray
    have m:=remount (n:=n) (by omega) ray (by omega)
    have mv : WMove n (2,2) (u,v) ((u+1)-2,(v-1)-1) (2,2) (u+1,v-1) := by
      convert m using 1 <;> simp [Prod.ext_iff] <;> omega
    have h:=ih (u+1) (v-1) _ _ (by omega) mv
    rw [show u+1-2=u-1 by omega,show v-1-1=v-2 by omega] at h
    have p:=Line.step mount b h
    convert p using 1 <;> simp [Prod.ext_iff] <;> omega

theorem bandHistory {n : ℕ} (t C d : ℤ) (face : (n:ℤ)=2*t) (big : 6≤t)
    (mode : d=0 ∨ d=1) (range : 2≤C ∧ C≤t-4+d) :
    let j:=(t-4+2*d-C).toNat
    Line n (j+1) (2,2) (t+2,t+1) (t+1,t-1) (2,2)
      ((n:ℤ)-1-C,C+4-2*d) ((n:ℤ)-4-C,C+3-2*d) ∧
    (2*n-3-n/2-(4+j):ℕ)=((n:ℤ)-3+C-2*d).toNat := by
  dsimp only
  have mv : WMove n (2,2) (t+2,t+1) (t+1,t-1) (2,2) (t+3,t) := by
    right;exact ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff],
      (1,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro j _ _;omega⟩
  constructor
  · rcases mode with rfl|rfl
    · rw [show t+1=t+3-2 by omega] at mv
      have p:=transport (t-4-C).toNat (t+3) t _ _ (by omega) mv
      convert p using 1 <;> simp [Prod.ext_iff] <;> omega
    · have b:=(SouthTurn.replies (n:=n) (u:=t+3) (v:=t) (by omega) _).2 (Or.inl rfl)
      have ray : SouthTurn.Replies (t+3) t ((t+3)-3,t-2) := Or.inl rfl
      have m:=remount (n:=n) (by omega) ray (by omega)
      have mv': WMove n (2,2) (t+3,t) (t+2-2,t-1-1) (2,2) (t+2,t-1) := by
        convert m using 1 <;> simp [Prod.ext_iff] <;> omega
      have tail:=transport (t-3-C).toNat (t+2) (t-1) _ _ (by omega) mv'
      rw [show t+2-2=t+3-3 by omega,show t-1-1=t-2 by omega] at tail
      rw [show t+1=t+3-2 by omega] at mv
      have p:=Line.step mv b tail
      convert p using 1 <;> simp [Prod.ext_iff] <;> omega
  · omega

#print axioms reducedFourth
#print axioms bandHistory
end OMA.S_oeis_a225551.EvenWindow