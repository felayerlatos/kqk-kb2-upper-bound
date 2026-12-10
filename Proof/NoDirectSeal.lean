import SocketShortcut

namespace OMA.S_oeis_a225551.WindowsSol
open KnightRun
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

private theorem sealLine {f : ℤ × ℤ → Prop} {u v : ℤ × ℤ} (h : Reach f u v) :
    u.1=v.1 ∨ u.2=v.2 ∨ u.1-u.2=v.1-v.2 ∨ u.1+u.2=v.1+v.2 := by
  obtain ⟨d, hd, j, hj, same, room⟩ := h
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Prod.ext_iff] at same <;> omega

private theorem invisibleBlackNeedsDefense {n : ℕ} {w q b z : ℤ × ℤ}
    (no : ¬ BMove n w q b z) (on : OnBoard n z)
    (adj : KAdj b z) (diff : z≠w) (far : ¬ KAdj z w) :
    q≠z ∧ Attacked w q z := by
  constructor
  · intro e; exact no ⟨on,adj,diff,far,Or.inl e.symm⟩
  · by_contra h; exact no ⟨on,adj,diff,far,Or.inr h⟩

/-- Even an unrestricted legal first white move cannot force the king to
take a step south at SameSocket. No queen-ray length is truncated. -/
theorem socketFirstNoDirectSouth {n : ℕ} {x y : ℤ} {u v : ℤ × ℤ}
    (hx : 2≤x) (hy : 1≤y) (hiX : x+2<(n:ℤ)) (hiY : y+3<(n:ℤ))
    (legal : WMove n (x,y+3) (x-2,y-1) (x,y) u v) :
    ∃ z, BMove n u v (x,y) z ∧ y≤z.2 := by
  rcases legal with ⟨rfl,_,walking,_,_,_⟩|⟨rfl,_,_,bad,fly⟩
  · have D : y+2≤u.2 := by
      simp only [KAdj,Prod.fst,Prod.snd,abs_le] at walking
      omega
    refine ⟨(x+1,y),?_,by omega⟩
    refine ⟨?_,?_,?_,?_,Or.inr ?_⟩
    · simp [OnBoard] <;> omega
    · simp [KAdj,Prod.ext_iff,abs_le] <;> omega
    · intro e
      have e2 := congrArg Prod.snd e
      simp only [Prod.snd] at e2
      omega
    · simp [KAdj,Prod.ext_iff,abs_le] <;> omega
    · intro qAt
      have l := sealLine qAt
      simp only [Prod.fst,Prod.snd] at l
      omega
  · by_contra absent
    have collect (a b : ℤ) (bs : y≤b ∧ b≤y+1) (as : x-1≤a ∧ a≤x+1)
        (ne : (a,b)≠(x,y)) : v≠(a,b) ∧ Attacked (x,y+3) v (a,b) := by
      have no : ¬ BMove n (x,y+3) v (x,y) (a,b) :=
        fun t => absent ⟨(a,b),t,bs.1⟩
      apply invisibleBlackNeedsDefense no
      · simp [OnBoard] <;> omega
      · exact ⟨Ne.symm ne,by simp [abs_le] <;> omega,by simp [abs_le] <;> omega⟩
      · simp [Prod.ext_iff] <;> omega
      · simp [KAdj,Prod.ext_iff,abs_le] <;> omega
    have A := collect (x-1) (y+1) (by omega) (by omega) (by simp [Prod.ext_iff] <;> omega)
    have B := collect x (y+1) (by omega) (by omega) (by simp [Prod.ext_iff] <;> omega)
    have C := collect (x+1) (y+1) (by omega) (by omega) (by simp [Prod.ext_iff] <;> omega)
    have D := collect (x-1) y (by omega) (by omega) (by simp [Prod.ext_iff] <;> omega)
    have E := collect (x+1) y (by omega) (by omega) (by simp [Prod.ext_iff] <;> omega)
    have a := sealLine A.2
    have b := sealLine B.2
    have c := sealLine C.2
    have d := sealLine D.2
    have e := sealLine E.2
    have impossible : v=(x,y+1) ∨ v=(x,y) := by
      simp only [Prod.ext_iff,Prod.fst,Prod.snd] at *
      omega
    exact impossible.elim B.1 bad

/-- The forced-east child also gives Black a non-south reply against
every legal White choice. In particular the expedited queen slide
cannot remove the second lateral reply by a different same-turn seal. -/
theorem socketForcedEastNoDirectSouth {n : ℕ} {x y : ℤ} {u v : ℤ × ℤ}
    (hx : 2≤x) (hy : 1≤y) (hiX : x+2<(n:ℤ)) (hiY : y+3<(n:ℤ))
    (legal : WMove n (x,y+2) (x-2,y-1) (x+1,y) u v) :
    ∃ z, BMove n u v (x+1,y) z ∧ y≤z.2 := by
  rcases legal with ⟨rfl,_,walking,_,_,keep⟩|⟨rfl,_,noW,noB,fly⟩
  · have W : x-1≤u.1 ∧ u.1≤x+1 ∧ y+1≤u.2 := by
      simp only [KAdj,Prod.fst,Prod.snd,abs_le] at walking
      omega
    have far : ¬KAdj (x+2,y) u := by
      intro adjacent
      have h : u.1=x+1 ∧ u.2=y+1 := by
        simp only [KAdj,Prod.fst,Prod.snd,abs_le] at adjacent
        omega
      rcases u with ⟨a,b⟩
      simp only [Prod.fst,Prod.snd] at h
      rcases h with ⟨rfl,rfl⟩
      exact keep (by simp [KAdj,Prod.ext_iff,abs_le])
    refine ⟨(x+2,y),?_,by omega⟩
    refine ⟨?_,?_,?_,far,Or.inr ?_⟩
    · simp [OnBoard] <;> omega
    · simp [KAdj,Prod.ext_iff,abs_le] <;> omega
    · intro e
      have e1 := congrArg Prod.fst e
      simp only [Prod.fst] at e1
      omega
    · intro qAt
      have l := sealLine qAt
      simp only [Prod.fst,Prod.snd] at l
      omega
  · by_contra absent
    have a : v≠(x,y) ∧ Attacked (x,y+2) v (x,y) := by
      apply invisibleBlackNeedsDefense (fun t => absent ⟨(x,y),t,by omega⟩) <;>
        simp [OnBoard,KAdj,Prod.ext_iff,abs_le] <;> omega
    have b : v≠(x+2,y) ∧ Attacked (x,y+2) v (x+2,y) := by
      apply invisibleBlackNeedsDefense (fun t => absent ⟨(x+2,y),t,by omega⟩) <;>
        simp [OnBoard,KAdj,Prod.ext_iff,abs_le] <;> omega
    have c : v≠(x+2,y+1) ∧ Attacked (x,y+2) v (x+2,y+1) := by
      apply invisibleBlackNeedsDefense (fun t => absent ⟨(x+2,y+1),t,by omega⟩) <;>
        simp [OnBoard,KAdj,Prod.ext_iff,abs_le] <;> omega
    have ba := sealLine a.2
    have bb := sealLine b.2
    have bc := sealLine c.2
    have bf := sealLine fly
    simp only [ne_eq,Prod.ext_iff,Prod.fst,Prod.snd] at *
    omega

#print axioms socketFirstNoDirectSouth
#print axioms socketForcedEastNoDirectSouth
end OMA.S_oeis_a225551.WindowsSol

