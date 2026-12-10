import KeeperData
namespace OMA.S_oeis_a225551.KeeperDescent
open KnightRun Upstream Delayed
set_option maxHeartbeats 1600000
open EdgeBridge (offset tr up)

def Six (b : ℤ × ℤ) : Prop :=
  b=(-1,-1) ∨ b=(-1,1) ∨ b=(0,-1) ∨ b=(-2,0) ∨ b=(-2,1) ∨ b=(0,0)

theorem six_paid {m n : ℕ} (hm : 16 ≤ m) (board : 2*m+9 ≤ n) {b : ℤ × ℤ} (s : Six b) :
    Win n (3*m+4) (shift m (2,1)) (shift m (1,2)) (shift m b) := by
  rcases s with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact exit0 hm board | exact exit1 hm board | exact exit2 hm board |
                    exact exit3 hm board | exact exit4 hm board | exact exit5 hm board

/-- The same three-exit turn works with every chronological credit D. -/
theorem adjacent_keeper {n a c r : ℕ} (deep : 17 ≤ min c r)
    (balanced : c+1=r ∨ r+1=c) (stop : a=min c r+1)
    (board : 2*(min c r-1)+9 ≤ n) :
    Win n (a+c+r) (pair a a) (pair c r) (turnB c r) := by
  let m:=min c r-1
  have hm : 16 ≤ m := by dsimp [m];omega
  have geom : min c r=m+1 ∧ a=m+2 := by dsimp [m];omega
  have side : 2*m+9 ≤ n := board
  obtain ⟨I,J,choice,leg,all,_⟩ := @three_exits n a c r 0 (by omega) (by omega)
  rw [show a+c+r=(3*m+4)+1 by omega]
  refine ⟨_,_,leg,Or.inr ⟨((c:ℤ)-1,(r:ℤ)-2),(all _ _).2 (by omega)⟩,?_⟩
  rintro ⟨f,g⟩ move
  have loc := (all f g).1 move
  refine ⟨by simp [pair,Prod.ext_iff];omega,?_⟩
  have use := @six_paid m n hm side
  rcases choice with ch|ch
  · obtain ⟨le,rfl,rfl⟩ := ch
    have c0 : (c:ℤ)=m+1 := by omega
    have r0 : (r:ℤ)=m+2 := by omega
    let b : ℤ × ℤ := (f-m,g-m)
    have e : Six b := by simp [Six,b,Prod.ext_iff];omega
    convert use e using 1 <;> simp [shift,offset,tr,up,pair,b,Prod.ext_iff] <;> omega
  · obtain ⟨le,rfl,rfl⟩ := ch
    have c0 : (c:ℤ)=m+2 := by omega
    have r0 : (r:ℤ)=m+1 := by omega
    let b : ℤ × ℤ := (g-m,f-m)
    have e : Six b := by simp [Six,b,Prod.ext_iff];omega
    convert swapWin (use e) using 1 <;> simp [shift,offset,tr,up,pair,b,Prod.ext_iff,Prod.swap] <;> omega

theorem earliest_paid {m h : ℕ} (hm : 16 ≤ m) (hh : h ≤ m) :
    ∃ c r, ((c=m+1 ∧ r=m+2) ∨ (c=m+2 ∧ r=m+1)) ∧
      Seen (dim m h) (fw (A m h) 0) (fq m 0) (pair m m) (6+3*h)
        (pair (m+2) (m+2)) (pair c r) (turnB c r) ∧
      Win (dim m h) (3*m+5) (pair (m+2) (m+2)) (pair c r) (turnB c r) ∧
      (6+3*h)+(3*m+5)=target (dim m h) := by
  obtain ⟨c,r,shape,_,seen,stop,_,eq⟩ := first_open (by omega : 10 ≤ m) hh
  have h := @adjacent_keeper (dim m h) (m+2) c r (by omega) (by omega) stop (by unfold dim;omega)
  exact ⟨c,r,shape,seen,by convert h using 1; omega,by omega⟩

/-- Every original black branch remains covered by the old tree. Only its
open callbacks outside the new band are required of the next proof. -/
theorem original_remaining {m h : ℕ} (hm : 1 ≤ m) (hh : h ≤ m)
    (finish : ∀ a c r K U D : ℕ, Pre m (A m h) a c r K U D →
      Seen (dim m h) (pair (A m h+1) (A m h+1)) (pair (m+1) (m+2)) (pair m m)
        (1+K+U) (pair a a) (pair c r) (turnB c r) →
      3 ≤ c → 3 ≤ r → a=min c r+1 → D+10 < min c r → min c r ≤ D+(m+1) →
      ¬(17 ≤ min c r ∧ (c+1=r ∨ r+1=c)) →
      (1+K+U)+(a+c+r+D)=target (dim m h) →
      Win (dim m h) (a+c+r+D) (pair a a) (pair c r) (turnB c r)) :
    Win (dim m h) (target (dim m h)) (pair (A m h+1) (A m h+1))
      (pair (m+1) (m+2)) (pair m m) := by
  apply (original hm hh).2
  intro a c r K U D path seen cpos rpos stop costly cap
  by_cases band : 17 ≤ min c r ∧ (c+1=r ∨ r+1=c)
  · have w := widths path
    exact liftBudget (adjacent_keeper band.1 band.2 stop (by unfold dim;omega)) (by omega)
  · exact finish a c r K U D path seen cpos rpos stop costly cap band (accounts path)

/-- With one more white move than the old earliest cut, the sole remaining shape
is the square obtained by one straight restoration. -/
theorem next_clock {m h a c r K U D : ℕ} (hm : 16 ≤ m)
    (p : Pre m (A m h) a c r K U D) (stop : a=min c r+1)
    (outside : ¬(17 ≤ min c r ∧ (c+1=r ∨ r+1=c))) (early : 1+K+U ≤ 7+3*h) :
    1+K+U=7+3*h ∧ U=1 ∧ D=0 ∧ a=m+2 ∧ c=m+1 ∧ r=m+1 := by
  have e := earliest p stop
  have w := widths p
  have v := inventory p
  unfold A at v
  omega

#print axioms next_clock
#print axioms adjacent_keeper
#print axioms earliest_paid
#print axioms original_remaining
end OMA.S_oeis_a225551.KeeperDescent