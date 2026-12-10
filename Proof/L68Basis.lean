import L68Data

namespace OMA.S_oeis_a225551.SolLower68
open KnightRun Shared SolLower41 SolLower42 SolLower45 SolLower57 SolLower61
set_option maxHeartbeats 2000000

def sig68 (q t : P45) : Prop := ∀ z, pane68 z → (DefenseLine q z ↔ DefenseLine t z)

local macro "ray68" : tactic =>
  `(tactic| (simp [pane68,DefenseLine,Prod.ext_iff] at * <;> omega))

/-- Complete ray representatives for the 7×7 relative window, not a restriction on board width. -/
theorem basis68 (q : P45) (normal : reg68 q) :
    ∃ t v, pairOk68 t 2 v=true ∧ sig68 q t := by
  by_cases near : -9≤q.1 ∧ q.1≤9 ∧ -9≤q.2 ∧ q.2≤9
  · let i : Fin 19 := ⟨(q.1+9).toNat,by omega⟩
    let j : Fin 19 := ⟨(q.2+9).toNat,by omega⟩
    have e : ((i.val:ℤ)-9,(j.val:ℤ)-9)=q := by dsimp [i,j]; ray68
    obtain ⟨v,hv⟩ := nearOk68 i j (by rwa [e])
    exact ⟨q,v,by rwa [e] at hv,fun _ _ => Iff.rfl⟩
  · by_cases col : -3≤q.1 ∧ q.1≤3
    · let i : Fin 7 := ⟨(q.1+3).toNat,by omega⟩
      have ix : (i.val:ℤ)-3=q.1 := by dsimp [i]; omega
      refine ⟨(q.1,10),_,by simpa only [ix] using farOkcol i,?_⟩
      intro z hz
      ray68
    · by_cases row : -3≤q.2 ∧ q.2≤3
      · let i : Fin 7 := ⟨(q.2+3).toNat,by omega⟩
        have iy : (i.val:ℤ)-3=q.2 := by dsimp [i]; omega
        refine ⟨(10,q.2),_,by simpa only [iy] using farOkrow i,?_⟩
        intro z hz
        ray68
      · by_cases dm : -6≤q.1-q.2 ∧ q.1-q.2≤6
        · let i : Fin 13 := ⟨(q.1-q.2+6).toNat,by omega⟩
          have iy : 16-(i.val:ℤ)=10-(q.1-q.2) := by dsimp [i]; omega
          refine ⟨(10,10-(q.1-q.2)),_,by simpa only [iy] using farOkdiff i,?_⟩
          intro z hz
          ray68
        · by_cases sm : -6≤q.1+q.2 ∧ q.1+q.2≤6
          · let i : Fin 13 := ⟨(q.1+q.2+6).toNat,by omega⟩
            have iy : (i.val:ℤ)-16=q.1+q.2-10 := by dsimp [i]; omega
            refine ⟨(10,q.1+q.2-10),_,by simpa only [iy] using farOksum i,?_⟩
            intro z hz
            ray68
          · refine ⟨(10,17),_,noneOk68,?_⟩
            intro z hz
            ray68

private theorem seatCopy68 {q t : P45} {d : ℤ} {v : Seat68}
    (sig : sig68 q t) (d3 : d≤3) (a : SeatGood68 t d v) : SeatGood68 q d v := by
  refine ⟨a.1,a.2.1,a.2.2.1,?_,a.2.2.2.2⟩
  intro z hz bad
  exact a.2.2.2.1 z hz ((sig z (boxPane68 (a.2.2.1 z hz) d3)).mp bad)

theorem regularSeats68 {q : P45} (normal : reg68 q) :
    ∃ a b, a.dir≠b.dir ∧ SeatGood68 q 2 a ∧ SeatGood68 q 2 b := by
  obtain ⟨t,v,h,sig⟩ := basis68 q normal
  obtain ⟨ne,a,b⟩ := pairSound68 h
  exact ⟨v.a,v.b,ne,seatCopy68 sig (by decide) a,seatCopy68 sig (by decide) b⟩

theorem axisSeatsH68 {q : P45} (ax : axisH68 q) :
    ∃ a b, a.dir=.south ∧ b.dir=.north ∧ SeatGood68 q 3 a ∧ SeatGood68 q 3 b := by
  rcases ax with ⟨y,x|x⟩
  · have eq : q=(2,0) := Prod.ext x y
    rw [eq]
    exact ⟨axhr.a,axhr.b,axOkhr.2.2.1,axOkhr.2.2.2,seatSound68 axOkhr.1,seatSound68 axOkhr.2.1⟩
  · have eq : q=(-2,0) := Prod.ext x y
    rw [eq]
    exact ⟨axhl.a,axhl.b,axOkhl.2.2.1,axOkhl.2.2.2,seatSound68 axOkhl.1,seatSound68 axOkhl.2.1⟩

theorem axisSeatsV68 {q : P45} (ax : axisV68 q) :
    ∃ a b, a.dir=.west ∧ b.dir=.east ∧ SeatGood68 q 3 a ∧ SeatGood68 q 3 b := by
  rcases ax with ⟨x,y|y⟩
  · have eq : q=(0,2) := Prod.ext x y
    rw [eq]
    exact ⟨axvu.a,axvu.b,axOkvu.2.2.1,axOkvu.2.2.2,seatSound68 axOkvu.1,seatSound68 axOkvu.2.1⟩
  · have eq : q=(0,-2) := Prod.ext x y
    rw [eq]
    exact ⟨axvd.a,axvd.b,axOkvd.2.2.1,axOkvd.2.2.2,seatSound68 axOkvd.1,seatSound68 axOkvd.2.1⟩

#print axioms regularSeats68
#print axioms axisSeatsH68
#print axioms axisSeatsV68
end OMA.S_oeis_a225551.SolLower68