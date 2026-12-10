
import ShortSocket
import NoDirectSeal

namespace OMA.S_oeis_a225551.WindowsSol
open KnightRun SocketFrame
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 5000000

def AxialLine (q p : P) : Prop :=
  q.1=p.1 ∨ q.2=p.2 ∨ q.1-q.2=p.1-p.2 ∨ q.1+q.2=p.1+p.2

private theorem reachLine {f : P → Prop} {q p : P} (h : Reach f q p) : AxialLine q p := by
  obtain ⟨d,hd,j,hj,eq,room⟩ := h
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Prod.ext_iff] at eq <;> simp [AxialLine] <;> omega

private theorem lineTranslate {q p : P} (x y : ℤ) :
    AxialLine (shift110 x y q) (shift110 x y p) ↔ AxialLine q p := by
  simp only [AxialLine,shift110,Prod.fst,Prod.snd]
  omega

private theorem reachTwoCandidates {n : ℕ} {x y wx : ℤ} {q u v : P}
    (hx : 1≤x) (hy : 1≤y) (hiX : x+1<(n:ℤ)) (hiY : y+1<(n:ℤ))
    (legal : WMove n (wx,y+3) q (x,y) u v)
    (kingWay : ∃ j, |j|=1 ∧ ¬AxialLine q (x+j,y)) :
    ∃ z, BMove n u v (x,y) z ∧ y≤z.2 := by
  rcases legal with ⟨rfl,board,near,_,_,_⟩|⟨rfl,board,noW,noB,fly⟩
  · obtain ⟨j,ej,off⟩ := kingWay
    have away : y+2≤u.2 := by
      have lo := (abs_le.mp near.2.2).2
      dsimp at lo
      omega
    refine ⟨(x+j,y),⟨?_,?_,?_,?_,Or.inr ?_⟩,le_rfl⟩
    · simp [OnBoard]
      have J := abs_le.mp (show |j|≤1 by omega)
      omega
    · simp [KAdj,Prod.ext_iff,abs_le]
      have J := abs_le.mp (show |j|≤1 by omega)
      have nn : j≠0 := by intro h; simp [h] at ej
      omega
    · intro h; have equ := congrArg Prod.snd h; dsimp at equ <;> omega
    · intro adj
      have e := abs_le.mp adj.2.2
      dsimp at e
      omega
    · exact fun a => off (reachLine a)
  · by_contra none
    have attack (i j : ℤ) (hi : x-1≤i ∧ i≤x+1) (hj : y≤j ∧ j≤y+1)
        (different : (i,j)≠(x,y)) : v≠(i,j) ∧ AxialLine v (i,j) := by
      have not : ¬ BMove n (wx,y+3) v (x,y) (i,j) := fun a => none ⟨_,a,hj.1⟩
      have on : OnBoard n (i,j) := by simp [OnBoard] <;> omega
      have ad : KAdj (x,y) (i,j) := by
        exact ⟨Ne.symm different,by simp [abs_le] <;> omega,by simp [abs_le] <;> omega⟩
      have dif : (i,j)≠(wx,y+3) := by simp [Prod.ext_iff] <;> omega
      have far : ¬KAdj (i,j) (wx,y+3) := by simp [KAdj,Prod.ext_iff,abs_le] <;> omega
      refine ⟨fun eq=>not ⟨on,ad,dif,far,Or.inl eq.symm⟩,?_⟩
      have h : Attacked (wx,y+3) v (i,j) := by
        by_contra lacked
        exact not ⟨on,ad,dif,far,Or.inr lacked⟩
      exact reachLine h
    have A := attack (x-1) (y+1) (by omega) (by omega) (by simp [Prod.ext_iff] <;> omega)
    have B := attack x (y+1) (by omega) (by omega) (by simp [Prod.ext_iff] <;> omega)
    have C := attack (x+1) (y+1) (by omega) (by omega) (by simp [Prod.ext_iff] <;> omega)
    have D := attack (x-1) y (by omega) (by omega) (by simp [Prod.ext_iff] <;> omega)
    have E := attack (x+1) y (by omega) (by omega) (by simp [Prod.ext_iff] <;> omega)
    have equ : v=(x,y+1) ∨ v=(x,y) := by
      have hA := A.2;have hB := B.2;have hC := C.2;have hD := D.2;have hE := E.2
      simp only [AxialLine,Prod.fst,Prod.snd,Prod.ext_iff] at *
      omega
    exact equ.elim B.1 noB

def TwoTurnBlock (n : ℕ) (x y : ℤ) (u v : P) : Prop :=
  ∃ z, BMove n u v (x,y) z ∧ y≤z.2 ∧
    (z=v ∨ y<z.2 ∨
      ∀ u' v', WMove n u v z u' v' →
        ∃ f, BMove n u' v' z f ∧ y≤f.2)

private theorem firstEndsAbove {n : ℕ} {x y : ℤ} {u v : P} {d : ℤ}
    (h : BMove n u v (x,y) (x+d,y+1)) : TwoTurnBlock n x y u v :=
  ⟨_,h,by simp,Or.inr (Or.inl (by simp))⟩

private theorem menuHere {n : ℕ} {x y : ℤ} {U V d : P}
    (hx : 3≤x) (hy : 1≤y) (ex : x+3<(n:ℤ)) (ey : y+4<(n:ℤ))
    (good : d∈menu110 1 1 U V (0,0)) :
    BMove n (shift110 x y U) (shift110 x y V) (x,y) (shift110 x y d) :=
  (interiorMenuSocket (by omega) (by omega) (by omega) (by omega)).1 good

private theorem leftOrRightShape {v : P}
    (fly : AxialLine (-2,-1) v)
    (nonzero : v≠(0,0))
    (notL : ¬(¬AxialLine v (-1,0) ∧
      (¬AxialLine v (-2,0) ∨ ¬AxialLine v (0,0))))
    (notR : ¬(¬AxialLine v (1,0) ∧
      (¬AxialLine v (2,0) ∨ ¬AxialLine v (0,0)))) :
    v=(-3,0) ∨ v=(-2,0) ∨ v=(-1,-2) ∨ v=(-1,0) ∨
      v=(0,-1) ∨ v=(0,1) ∨ v=(1,2) := by
  have l : AxialLine v (-1,0) ∨ (AxialLine v (-2,0) ∧ AxialLine v (0,0)) := by
    by_cases A : AxialLine v (-1,0)
    · exact Or.inl A
    · exact Or.inr ⟨by by_contra h;exact notL ⟨A,Or.inl h⟩,
        by by_contra h;exact notL ⟨A,Or.inr h⟩⟩
  have r : AxialLine v (1,0) ∨ (AxialLine v (2,0) ∧ AxialLine v (0,0)) := by
    by_cases A : AxialLine v (1,0)
    · exact Or.inl A
    · exact Or.inr ⟨by by_contra h;exact notR ⟨A,Or.inl h⟩,
        by by_contra h;exact notR ⟨A,Or.inr h⟩⟩
  rcases v with ⟨a,b⟩
  clear notL notR
  rcases l with l|⟨L,N⟩ <;> rcases r with r|⟨R,N'⟩ <;>
    simp only [AxialLine,Prod.ext_iff,Prod.fst,Prod.snd] at * <;> omega

theorem shortSocketCanHoldTwoSouth {n : ℕ} {x y : ℤ} {u v : P}
    (hx : 3≤x) (hy : 1≤y) (ex : x+3<(n:ℤ)) (ey : y+4<(n:ℤ))
    (white : WMove n (x,y+3) (x-2,y-1) (x,y) u v) :
    TwoTurnBlock n x y u v := by
  rcases white with ⟨rfl,_,neighbor,_,_,_⟩|⟨rfl,_,unequalW,unequalB,reach⟩
  · obtain ⟨U,rfl⟩ := unshift110 x y u
    have adj : KAdj (0,3) U := by
      rcases U with ⟨a,b⟩
      simp [KAdj,shift110,Prod.ext_iff,abs_le] at neighbor ⊢
      simpa only [eq_comm] using neighbor
    have opt : U=(-1,2) ∨ U=(-1,3) ∨ U=(-1,4) ∨ U=(0,2) ∨
        U=(0,4) ∨ U=(1,2) ∨ U=(1,3) ∨ U=(1,4) := by
      rcases U with ⟨a,b⟩
      simp [KAdj,Prod.ext_iff,abs_le] at adj ⊢
      omega
    rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact firstEndsAbove (by simpa [shift110,sub_eq_add_neg] using
        (menuHere (x:=x) (y:=y) (U:=(-1,2)) (V:=(-2,-1)) (d:=(1,1)) hx hy ex ey (by decide)))
    · exact firstEndsAbove (by simpa [shift110,sub_eq_add_neg] using
        (menuHere (x:=x) (y:=y) (U:=(-1,3)) (V:=(-2,-1)) (d:=(-1,1)) hx hy ex ey (by decide)))
    · exact firstEndsAbove (by simpa [shift110,sub_eq_add_neg] using
        (menuHere (x:=x) (y:=y) (U:=(-1,4)) (V:=(-2,-1)) (d:=(-1,1)) hx hy ex ey (by decide)))
    · have f := menuHere (x:=x) (y:=y) (U:=(0,2)) (V:=(-2,-1)) (d:=(1,0)) hx hy ex ey (by decide)
      refine ⟨(x+1,y),by simpa [shift110,sub_eq_add_neg] using f,le_rfl,Or.inr (Or.inr ?_)⟩
      intro u' v' follow
      apply socketForcedEastNoDirectSouth (x:=x) (y:=y) (by omega) hy (by omega) (by omega)
      simpa [shift110] using follow
    · exact firstEndsAbove (by simpa [shift110,sub_eq_add_neg] using
        (menuHere (x:=x) (y:=y) (U:=(0,4)) (V:=(-2,-1)) (d:=(-1,1)) hx hy ex ey (by decide)))
    · exact firstEndsAbove (by simpa [shift110,sub_eq_add_neg] using
        (menuHere (x:=x) (y:=y) (U:=(1,2)) (V:=(-2,-1)) (d:=(-1,1)) hx hy ex ey (by decide)))
    · exact firstEndsAbove (by simpa [shift110,sub_eq_add_neg] using
        (menuHere (x:=x) (y:=y) (U:=(1,3)) (V:=(-2,-1)) (d:=(-1,1)) hx hy ex ey (by decide)))
    · exact firstEndsAbove (by simpa [shift110,sub_eq_add_neg] using
        (menuHere (x:=x) (y:=y) (U:=(1,4)) (V:=(-2,-1)) (d:=(-1,1)) hx hy ex ey (by decide)))
  · obtain ⟨V,rfl⟩ := unshift110 x y v
    have fly : AxialLine (-2,-1) V := by
      have a := reachLine reach
      rw [show (x-2,y-1)=shift110 x y (-2,-1) by simp [shift110,sub_eq_add_neg]] at a
      exact (lineTranslate x y).1 a
    have away : V≠(0,0) := by intro e; apply unequalB; simp [e,shift110]
    by_cases L : ¬AxialLine V (-1,0) ∧
        (¬AxialLine V (-2,0) ∨ ¬AxialLine V (0,0))
    · have B : BMove n (x,y+3) (shift110 x y V) (x,y) (x-1,y) := by
        refine ⟨by simp [OnBoard] <;> omega,by simp [KAdj,abs_le,Prod.ext_iff] <;> omega,
          by simp [Prod.ext_iff] <;> omega,by simp [KAdj,abs_le,Prod.ext_iff] <;> omega,Or.inr ?_⟩
        intro h
        have line := reachLine h
        apply L.1
        apply (lineTranslate x y).1
        simpa [shift110,sub_eq_add_neg] using line
      refine ⟨(x-1,y),B,le_rfl,Or.inr (Or.inr ?_)⟩
      intro u' v' move
      apply reachTwoCandidates (x:=x-1) (y:=y) (wx:=x) (by omega) hy (by omega) (by omega) move
      rcases L.2 with w|e
      · refine ⟨-1,by decide,?_⟩
        intro A
        apply w
        apply (lineTranslate x y).1
        convert A using 1 <;> simp [shift110,Prod.ext_iff] <;> omega
      · refine ⟨1,by decide,?_⟩
        intro A
        apply e
        apply (lineTranslate x y).1
        convert A using 1 <;> simp [shift110,Prod.ext_iff] <;> omega
    · by_cases R : ¬AxialLine V (1,0) ∧
          (¬AxialLine V (2,0) ∨ ¬AxialLine V (0,0))
      · have B : BMove n (x,y+3) (shift110 x y V) (x,y) (x+1,y) := by
          refine ⟨by simp [OnBoard] <;> omega,by simp [KAdj,abs_le,Prod.ext_iff] <;> omega,
            by simp [Prod.ext_iff] <;> omega,by simp [KAdj,abs_le,Prod.ext_iff] <;> omega,Or.inr ?_⟩
          intro h
          apply R.1
          apply (lineTranslate x y).1
          simpa [shift110] using reachLine h
        refine ⟨(x+1,y),B,le_rfl,Or.inr (Or.inr ?_)⟩
        intro u' v' move
        apply reachTwoCandidates (x:=x+1) (y:=y) (wx:=x) (by omega) hy (by omega) (by omega) move
        rcases R.2 with e|w
        · refine ⟨1,by decide,?_⟩
          intro A
          apply e
          apply (lineTranslate x y).1
          convert A using 1 <;> simp [shift110,Prod.ext_iff] <;> omega
        · refine ⟨-1,by decide,?_⟩
          intro A
          apply w
          apply (lineTranslate x y).1
          convert A using 1 <;> simp [shift110,Prod.ext_iff] <;> omega
      · rcases leftOrRightShape fly away L R with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact firstEndsAbove (d:=0) (by simpa [shift110,sub_eq_add_neg] using
            (menuHere (x:=x) (y:=y) (U:=(0,3)) (V:=(-3,0)) (d:=(0,1)) hx hy ex ey (by decide)))
        · exact firstEndsAbove (d:=0) (by simpa [shift110,sub_eq_add_neg] using
            (menuHere (x:=x) (y:=y) (U:=(0,3)) (V:=(-2,0)) (d:=(0,1)) hx hy ex ey (by decide)))
        · exact firstEndsAbove (d:=0) (by simpa [shift110,sub_eq_add_neg] using
            (menuHere (x:=x) (y:=y) (U:=(0,3)) (V:=(-1,-2)) (d:=(0,1)) hx hy ex ey (by decide)))
        · refine ⟨shift110 x y (-1,0),?_,?_,Or.inl rfl⟩
          · simpa [shift110] using
              (menuHere (x:=x) (y:=y) (U:=(0,3)) (V:=(-1,0)) (d:=(-1,0)) hx hy ex ey (by decide))
          · simp [shift110]
        · exact firstEndsAbove (by simpa [shift110,sub_eq_add_neg] using
            (menuHere (x:=x) (y:=y) (U:=(0,3)) (V:=(0,-1)) (d:=(-1,1)) hx hy ex ey (by decide)))
        · exact firstEndsAbove (d:=0) (by simpa [shift110,sub_eq_add_neg] using
            (menuHere (x:=x) (y:=y) (U:=(0,3)) (V:=(0,1)) (d:=(0,1)) hx hy ex ey (by decide)))
        · exact firstEndsAbove (by simpa [shift110,sub_eq_add_neg] using
            (menuHere (x:=x) (y:=y) (U:=(0,3)) (V:=(1,2)) (d:=(-1,1)) hx hy ex ey (by decide)))

/-- Obstruction to a two-white-turn block which needs a southern layer.
It includes all legal queen rays, and does not exclude a mate before the
second Black reply (the proposed bridge specifies a live second menu). -/
theorem noTwoTurnSouthBlock {n : ℕ} {x y : ℤ} {u v : P}
    (hx : 3≤x) (hy : 1≤y) (ex : x+3<(n:ℤ)) (ey : y+4<(n:ℤ))
    (white : WMove n (x,y+3) (x-2,y-1) (x,y) u v)
    (strategy : ∀ z, BMove n u v (x,y) z →
      z≠v ∧ ∃ U V, WMove n u v z U V ∧
        (∃ f, BMove n U V z f) ∧ ∀ f, BMove n U V z f → f.2<y) :
    False := by
  obtain ⟨z,B,hold,more⟩ := shortSocketCanHoldTwoSouth hx hy ex ey white
  obtain ⟨nocap,U,V,m,witness,drops⟩ := strategy z B
  rcases more with cap|up|stay
  · exact nocap cap
  · obtain ⟨f,k⟩ := witness
    have geo := abs_le.mp k.2.1.2.2
    have wrong := drops f k
    omega
  · obtain ⟨f,k,h⟩ := stay U V m
    have wrong := drops f k
    omega

#print axioms shortSocketCanHoldTwoSouth
#print axioms noTwoTurnSouthBlock
end OMA.S_oeis_a225551.WindowsSol
