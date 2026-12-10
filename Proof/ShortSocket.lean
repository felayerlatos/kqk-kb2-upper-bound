import SocketFrame
import EarlySocketCompression

namespace OMA.S_oeis_a225551.WindowsSol
open KnightRun SocketFrame
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 3200000

private theorem sameInteriorMenu {x y : ℤ} {u v z : P}
    (hx : 1≤x) (hy : 1≤y) :
    z ∈ menu110 x y u v (0,0) ↔ z ∈ menu110 1 1 u v (0,0) := by
  simp only [menu110,List.mem_filter]
  have here (nb : z ∈ EdgeBridge.neighbors (0,0)) :
      floors110 x y z = true ∧ floors110 1 1 z = true := by
    have h := EdgeBridge.neighbor_ok.mp nb
    simp only [EdgeBridge.near,decide_eq_true_eq,abs_le] at h
    simp only [floors110,decide_eq_true_eq,Prod.fst,Prod.snd] at *
    exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩
  constructor
  · rintro ⟨nb,h⟩
    exact ⟨nb,by simpa [(here nb).1,(here nb).2] using h⟩
  · rintro ⟨nb,h⟩
    exact ⟨nb,by simpa [(here nb).1,(here nb).2] using h⟩

theorem interiorMenuSocket {n : ℕ} {x y : ℤ} {u v z : P}
    (hx : 1≤x) (hy : 1≤y) (hiX : x+1<(n:ℤ)) (hiY : y+1<(n:ℤ)) :
    z∈menu110 1 1 u v (0,0) ↔
      BMove n (shift110 x y u) (shift110 x y v) (x,y) (shift110 x y z) := by
  have h := (sameInteriorMenu (u:=u) (v:=v) (z:=z) hx hy).symm.trans
    (blackShift110 (n:=n) (x:=x) (y:=y) (b:=(0,0)) (by simpa using And.intro hiX hiY))
  simpa only [shift110,Prod.fst,Prod.snd,add_zero] using h

theorem socketTurn {n k : ℕ} {x y : ℤ} {w q u v : P} {S : List P}
    (hx : 1≤x) (hy : 1≤y) (hiX : x+1<(n:ℤ)) (hiY : y+1<(n:ℤ))
    (ou : OnBoard n (shift110 x y u)) (ov : OnBoard n (shift110 x y v))
    (legal : geomWhite110 w q (0,0) u v=true)
    (menu : menu110 1 1 u v (0,0)=S) (live : S≠[])
    (done : ∀ z∈S, z≠v ∧ Win n k (shift110 x y u) (shift110 x y v) (shift110 x y z)) :
    Win n (k+1) (shift110 x y w) (shift110 x y q) (x,y) := by
  have real (f : P) := interiorMenuSocket (u:=u) (v:=v) (z:=f) hx hy hiX hiY
  have first := whiteShift110 (w:=w) (q:=q) (b:=(0,0)) ou ov legal
  have e : shift110 x y (0,0)=(x,y) := by simp [shift110]
  rw [e] at first
  refine ⟨_,_,first,?_,?_⟩
  · obtain ⟨z,mem⟩ := List.exists_mem_of_ne_nil _ live
    exact Or.inr ⟨_,(real z).1 (by rwa [menu])⟩
  · intro z black
    obtain ⟨f,rfl⟩ := unshift110 x y z
    obtain ⟨ne,win⟩ := done f (by simpa only [menu] using (real f).2 black)
    exact ⟨fun e'=>ne (shiftInj110.mp e'),win⟩

/-- The near queen stops one rank earlier than the old double slide's
target. This forces the diagonal south reply, not the horizontal one. -/
theorem shortForcedSouth {n : ℕ} {x y : ℤ} {z : P}
    (hx : 2≤x) (hy : 2≤y) (hiX : x+2<(n:ℤ)) (hiY : y+3<(n:ℤ)) :
    BMove n (x+1,y+2) (x-1,y-2) (x,y) z ↔ z=(x+1,y-1) := by
  obtain ⟨z,rfl⟩ := unshift110 x y z
  have a := (interiorMenuSocket (n:=n) (x:=x) (y:=y) (u:=(1,2))
    (v:=(-1,-2)) (z:=z) (by omega) (by omega) (by omega) (by omega)).symm
  have m : menu110 1 1 (1,2) (-1,-2) (0,0)=[(1,-1)] := by decide
  rw [m] at a
  simpa [shift110,Prod.ext_iff,sub_eq_add_neg] using a

theorem shortSocket {n k : ℕ} {x y : ℤ}
    (hx : 2≤x) (hy : 2≤y) (hiX : x+2<(n:ℤ)) (hiY : y+3<(n:ℤ))
    (paid : Win n k (x+1,y+2) (x-1,y-2) (x+1,y-1)) :
    Win n (k+1) (x+1,y+2) (x-1,y+3) (x,y) := by
  have v := socketTurn (n:=n) (k:=k) (x:=x) (y:=y) (w:=(1,2)) (q:=(-1,3))
    (u:=(1,2)) (v:=(-1,-2)) (S:=[(1,-1)])
    (by omega) (by omega) (by omega) (by omega)
    (by simp [OnBoard,shift110];omega) (by simp [OnBoard,shift110];omega)
    (by decide) (by decide) (by decide) ?_
  · simpa [shift110,sub_eq_add_neg] using v
  · intro z h
    have e : z=(1,-1) := by simpa using h
    subst z
    exact ⟨by decide,by simpa [shift110,sub_eq_add_neg] using paid⟩

/-- The old approach has three actual south replies, and just one stays
on its original rank. The latter is now a forced one-move socket. -/
theorem preW3OfSouthAndSocket {n k : ℕ} {x y j : ℤ}
    (hx : 3≤x) (hy : 3≤y) (hiX : x+3<(n:ℤ)) (hiY : y+4<(n:ℤ))
    (lag : j∈([-1,0,1]:List ℤ))
    (south : ∀ d∈([-1,0,1]:List ℤ),
      Win n (k+1) (x,y+2) (x-2,y+3) (x+d,y-1))
    (socket : Win n k (x,y+2) (x-2,y-2) (x,y-1)) :
    Win n (k+2) (x+j,y+3) (x-2,y+3) (x,y) := by
  have entry : geomWhite110 (j,3) (-2,3) (0,0) (0,2) (-2,3)=true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at lag
    rcases lag with rfl|rfl|rfl <;> decide
  have pay := shortSocket (n:=n) (k:=k) (x:=x-1) (y:=y)
    (by omega) (by omega) (by omega) (by omega)
    (by convert socket using 1 <;> simp [Prod.ext_iff] <;> omega)
  have go := socketTurn (n:=n) (k:=k+1) (x:=x) (y:=y) (w:=(j,3)) (q:=(-2,3))
    (u:=(0,2)) (v:=(-2,3)) (S:=[(-1,0),(0,-1),(1,-1),(-1,-1)])
    (by omega) (by omega) (by omega) (by omega)
    (by simp [OnBoard,shift110];omega) (by simp [OnBoard,shift110];omega)
    entry (by decide) (by decide) ?_
  · simpa [shift110,sub_eq_add_neg] using go
  · intro z h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · refine ⟨by decide,?_⟩
      convert pay using 1 <;> simp [shift110,Prod.ext_iff] <;> omega
    · exact ⟨by decide,by simpa [shift110,sub_eq_add_neg] using south 0 (by decide)⟩
    · exact ⟨by decide,by simpa [shift110,sub_eq_add_neg] using south 1 (by decide)⟩
    · exact ⟨by decide,by simpa [shift110,sub_eq_add_neg] using south (-1) (by decide)⟩

theorem shortOneClock {s : ℕ} (hs : 36≤s) :
    ((2*s-6:ℕ):ℤ)-2*((s:ℤ)-4)=2 ∧
    ((2*s-7:ℕ):ℤ)-2*((s:ℤ)-5)=3 ∧
    ((2*s-7:ℕ):ℤ)-2*((s:ℤ)-3)= -1 ∧
    ((2*s-6:ℕ):ℤ)-2*(s:ℤ)= -6 ∧
    ((2*s-6:ℕ):ℤ)-2*((s:ℤ)+1)= -8 := by omega

/-- A sound west-facing attempt from the early socket. It needs two
actual south children and the northwest switch, not only the latter. -/
theorem guardSocketWest {n k : ℕ} {x y : ℤ}
    (hx : 2≤x) (hy : 2≤y) (hiX : x+2<(n:ℤ)) (hiY : y+3<(n:ℤ))
    (southLeft : Win n k (x,y+3) (x+1,y+2) (x-1,y-1))
    (northLeft : Win n k (x,y+3) (x+1,y+2) (x-1,y+1))
    (south : Win n k (x,y+3) (x+1,y+2) (x,y-1)) :
    Win n (k+1) (x,y+3) (x-2,y-1) (x,y) := by
  have go := socketTurn (n:=n) (k:=k) (x:=x) (y:=y) (w:=(0,3)) (q:=(-2,-1))
    (u:=(0,3)) (v:=(1,2)) (S:=[(0,-1),(-1,1),(-1,-1)])
    (by omega) (by omega) (by omega) (by omega)
    (by simp [OnBoard,shift110];omega) (by simp [OnBoard,shift110];omega)
    (by decide) (by decide) (by decide) ?_
  · simpa [shift110,sub_eq_add_neg] using go
  · intro z h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact ⟨by decide,by simpa [shift110,sub_eq_add_neg] using south⟩
    · exact ⟨by decide,by simpa [shift110,sub_eq_add_neg] using northLeft⟩
    · exact ⟨by decide,by simpa [shift110,sub_eq_add_neg] using southLeft⟩

#print axioms interiorMenuSocket
#print axioms socketTurn
#print axioms shortForcedSouth
#print axioms shortSocket
#print axioms preW3OfSouthAndSocket
#print axioms shortOneClock
#print axioms guardSocketWest
end OMA.S_oeis_a225551.WindowsSol
