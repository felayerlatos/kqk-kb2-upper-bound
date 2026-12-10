import U104ZoneTop
import U102Bridge

namespace OMA.S_oeis_a225551.SixthEastFlat
open KnightRun Shared SolLower45 SolUpper94 SolUpper96 SolUpper102 SolUpper104

private def Line (q s : ℤ × ℤ) : Prop :=
  s.1=q.1 ∨ s.2=q.2 ∨ s.1+s.2=q.1+q.2 ∨ s.1-s.2=q.1-q.2

private theorem reachLine {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ}
    (h : Reach blk q s) : Line q s := by
  rcases h with ⟨v,hv,k,hk,rfl,_⟩
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Line] <;> omega

private theorem flatReply {n : ℕ} {x d u v : ℤ} {q : ℤ × ℤ}
    (hx : 1≤x) (hr : x+1<(n:ℤ)) (hy : 0≤d) (ht : d+1<(n:ℤ))
    (hpos : (u = -1 ∧ v=0) ∨ (u=1 ∧ v=0) ∨ (u=0 ∧ v=1) ∨ (u=1 ∧ v=1))
    (free : (x+u,d+v)=q ∨ ¬ Line q (x+u,d+v)) :
    BMove n (x-2,d+2) q (x,d) (x+u,d+v) := by
  have nAtk : (x+u,d+v)=q ∨ ¬ Attacked (x-2,d+2) q (x+u,d+v) :=
    free.imp id (fun N h=> N (reachLine h))
  refine ⟨?_,?_,?_,?_,nAtk⟩ <;>
    simp [OnBoard,KAdj,Prod.ext_iff,abs_le] <;> omega

/-- Refutes one-round north descent from the east-flat posture. The Black
response may capture the queen or step into the interior. It does not bound Win. -/
theorem eastFlatNonDescent {n : ℕ} {x d : ℤ} {w q : ℤ × ℤ}
    (hx : 1≤x) (hr : x+1<(n:ℤ)) (hy : 0≤d) (ht : d+1<(n:ℤ))
    (h : WMove n (x-2,d+2) (x-2,d+1) (x,d) w q) :
    ∃ f, BMove n w q (x,d) f ∧ d≤f.2 := by
  rcases h with ⟨rfl,_,hking,_,_,_⟩ | ⟨rfl,_,_,_,hqueen⟩
  · rcases w with ⟨u,v⟩
    refine ⟨(x+1,d),⟨?_,?_,?_,?_,Or.inr ?_⟩,by simp⟩
    · simp [OnBoard];omega
    · simp [KAdj,Prod.ext_iff]
    · simp [KAdj,Prod.ext_iff,abs_le] at hking
      simp [Prod.ext_iff]; omega
    · simp [KAdj,Prod.ext_iff,abs_le] at hking ⊢; omega
    · intro A
      have L := reachLine A
      simp [Line] at L
      omega
  · by_contra N
    have bad {u v : ℤ} (hu : (u = -1 ∧ v=0) ∨ (u=1 ∧ v=0) ∨
        (u=0 ∧ v=1) ∨ (u=1 ∧ v=1)) :
        Line q (x+u,d+v) ∧ (x+u,d+v)≠q := by
      constructor
      · by_contra H
        exact N ⟨_,flatReply hx hr hy ht hu (Or.inr H),by simp; omega⟩
      · intro H
        exact N ⟨_,flatReply hx hr hy ht hu (Or.inl H),by simp; omega⟩
    have A := bad (u:= -1) (v:=0) (by decide)
    have B := bad (u:= 1) (v:=0) (by decide)
    have C := bad (u:= 0) (v:=1) (by decide)
    have D := bad (u:= 1) (v:=1) (by decide)
    have L := reachLine hqueen
    rcases q with ⟨u,v⟩
    simp [Line,Prod.ext_iff] at A B C D L
    have A₁ := A.1
    have B₁ := B.1
    have C₁ := C.1
    have D₁ := D.1
    have A₂ := A.2
    have B₂ := B.2
    have C₂ := C.2
    have D₂ := D.2
    rcases A₁ with H|H|H|H <;> rcases B₁ with J|J|J|J <;> omega

theorem remainingSlack {k d d' : ℤ} (D : d-1≤d' ∧ d'≤d+1) :
    (d'=d-1 → k-1-2*d'=k-2*d+1) ∧
    (d'=d   → k-1-2*d'=k-2*d-1) ∧
    (d'=d+1 → k-1-2*d'=k-2*d-3) := by omega

private theorem northernSibling {n d : ℕ} {x : ℤ}
    (D : 6≤d) (L : (d:ℤ)+4≤x) (R : x+d+4≤(n:ℤ))
    (N : d+8≤n) :
    Win n (2*d) (x-2,(d:ℤ)+2) (x-2,(d:ℤ)+1) (x-1,(d:ℤ)-1) := by
  have id : lane104_70∈topBook104.toList := by decide
  have room : room96 n (x-1,(d:ℤ)-1) lane104_70 := by
    simp [room96,lane104_70]; omega
  have h := topWin104 (n:=n) (z:=(x-1,(d:ℤ)-1)) (k:=2*d) (by omega)
    id (by simp;omega) room (by simp [lane104_70];omega) (by simp;omega)
  convert h using 1 <;> (try simp [add45,lane104_70,Prod.ext_iff]) <;> omega

/-- Last common decision 574, in coordinates with true north at row zero.
The second Black reply is the only missing hypothesis of this early queen move. -/
theorem mode574OfFlat {n d : ℕ} {x : ℤ}
    (D : 6≤d) (L : (d:ℤ)+4≤x) (R : x+d+4≤(n:ℤ))
    (N : d+8≤n)
    (flat : Win n (2*d) (x-2,(d:ℤ)+2) (x-2,(d:ℤ)+1) (x,d)) :
    Win n (2*d+1) (x-2,(d:ℤ)+2) (x-4,(d:ℤ)-1) (x-1,d) := by
  let z : P45 := (x-1,d)
  have h : Win n (2*d+1) (add45 z (-1,2)) (add45 z (-3,-1)) z := by
    refine stepBridge102 (z:=z) (w:=(-1,2)) (q:=(-3,-1))
      (u:=(-1,2)) (v:=(-1,1)) (f₀:= (0,-1)) (by decide)
      (by simp [z,add45,OnBoard];omega) (by simp [z,add45,OnBoard];omega)
      (by decide) (by simp [z,add45,OnBoard];omega) ?_
    intro f hf
    have H : List.Perm (replies94 (-1,2) (-1,1)) [(0,-1),(1,0)] := by decide
    have E := H.mem_iff.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl|rfl
    · refine ⟨by decide,?_⟩
      convert northernSibling D L R N using 1 <;>
        (try simp [z,add45,Prod.ext_iff]) <;> omega
    · refine ⟨by decide,?_⟩
      convert flat using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega
  convert h using 1 <;> (try simp [z,add45,Prod.ext_iff]) <;> omega

#print axioms eastFlatNonDescent
#print axioms remainingSlack
#print axioms mode574OfFlat
#check @eastFlatNonDescent
#check @mode574OfFlat
end OMA.S_oeis_a225551.SixthEastFlat


