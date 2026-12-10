import U100Port

namespace OMA.S_oeis_a225551.SolUpper101
open KnightRun SolUpper91 SolUpper100
open EdgeBridge (After tr)
set_option maxHeartbeats 8000000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

local macro "rightGeo101" : tactic =>
  `(tactic| (simp [se100,OnBoard,KAdj,abs_le,Prod.ext_iff] at * <;> omega))

private theorem payReceiver101 {n : ℕ} {s : ℤ} {w q b u v : ℤ×ℤ}
    (big : 15≤s) (m : WMove n w q b u v) (tail : After n 18 u v b) :
    Win n (s+4).toNat w q b := by
  rw [show (s+4).toNat=(s+3).toNat+1 by omega]
  refine ⟨u,v,m,tail.1,?_⟩
  intro f r
  exact ⟨(tail.2 f r).1,liftBudget (tail.2 f r).2 (by omega)⟩

/-- Bank 5 from upper100 is reused at a movable file. If the queen
already occupies the ready square, the reset is a harmless king move. -/
theorem rightReceiver101 {n : ℕ} {s p i x y : ℤ}
    (big : 15≤s) (size : (n:ℤ)=p+2*s+3) (extra : 0≤p)
    (wide : x≤p+2*s-6) (lo : x-1≤i) (hi : i≤max (x+3) (p+8))
    (band : se100 n (p+4) 6 x y) :
    Win n (s+4).toNat (i,7) (p+4,6) (x,y) := by
  have xlo : p+5≤x := by rightGeo101
  have top : i≤x+3 := by rw [max_eq_left (by omega)] at hi;exact hi
  have room : Room91 n x ⟨-4,8,14⟩ := by simp [Room91];omega
  have proofAt {j : ℤ} (offset : -1≤j-x ∧ j-x≤3) :
      After n 18 (j,7) (x-2,6) (x,y) := by
    have a := westDock5_100 (a:=x) (i:=j-x) (y:=y) room offset (by rightGeo101)
    simpa [tr,sub_eq_add_neg] using a
  by_cases same : x-2=p+4
  · let j : ℤ := if i=x+3 then i-1 else i+1
    have off : -1≤j-x ∧ j-x≤3 := by dsimp [j];split <;> omega
    have m : WMove n (i,7) (p+4,6) (x,y) (j,7) (p+4,6) := by
      left
      dsimp [j]
      split <;> rightGeo101
    simpa only [same] using (payReceiver101 (u:=(j,7)) (v:=(p+4,6)) big m (by
      simpa only [same] using proofAt off))
  · have m : WMove n (i,7) (p+4,6) (x,y) (i,7) (x-2,6) := by
      right
      refine ⟨rfl,by rightGeo101,by rightGeo101,by rightGeo101,?_⟩
      by_cases left : x-2<p+4
      · refine ⟨(-1,0),by decide,(p+4-(x-2)).toNat,by omega,by rightGeo101,?_⟩
        intro j lo hi
        rightGeo101
      · refine ⟨(1,0),by decide,(x-2-(p+4)).toNat,by omega,by rightGeo101,?_⟩
        intro j lo hi
        rightGeo101
    exact payReceiver101 big m (proofAt (by omega))

/-- With the new roof in place the same king steps both descend and track
Black's file. The artificial offset p does not stand for a board edge. -/
private theorem trackRight101 {n : ℕ} {s p : ℤ}
    (big : 15≤s) (size : (n:ℤ)=p+2*s+3) (extra : 0≤p)
    (L : ℕ) {i x y : ℤ}
    (on : OnBoard n (i,7+(L:ℤ)))
    (wide : x≤p+2*s-6-(L:ℤ))
    (lo : x-1≤i) (hi : i≤max (x+3) (p+8+(L:ℤ)))
    (band : se100 n (p+4) 6 x y) :
    Win n ((s+4).toNat+L) (i,7+(L:ℤ)) (p+4,6) (x,y) := by
  induction L generalizing i x y with
  | zero =>
    simp only [Nat.cast_zero,add_zero,sub_zero] at wide hi ⊢
    exact rightReceiver101 big size extra wide lo hi band
  | succ L ih =>
    let j : ℤ := pressFile100 i x
    have press (F : ℤ) (step : x-1≤F ∧ F≤x+1) :
        i-1≤j ∧ j≤i+1 ∧ min i x≤j ∧ j≤max i x ∧
        F-1≤j ∧ j≤max (F+3) (p+8+(L:ℤ)) := by
      have a := pressOrCorner100 (d:=p+5) (l:=L) lo (by
        have e : p+5+3+(L:ℤ)+1=p+8+((L+1:ℕ):ℤ) := by omega
        simpa only [e] using hi) step
      have e : p+5+3+(L:ℤ)=p+8+(L:ℤ) := by omega
      simpa only [e] using a
    have ax := press x (by omega)
    have side : 0≤j ∧ j<n := by
      simp [OnBoard,se100] at on band
      have low : 0≤min i x := le_min on.1 band.1.1
      have high : max i x<n := max_lt on.2.1 band.1.2.1
      omega
    have nj : OnBoard n (j,7+(L:ℤ)) := by rightGeo101
    have wm : WMove n (i,7+((L+1:ℕ):ℤ)) (p+4,6) (x,y)
        (j,7+(L:ℤ)) (p+4,6) := by
      left
      rightGeo101
    have above : (6:ℤ)<7+(L:ℤ) := by omega
    obtain ⟨f,g,alive⟩ := seLive100 (by omega) band
    refine ⟨_,_,wm,Or.inr ⟨(f,g),(seReplies100 above band).2 alive⟩,?_⟩
    rintro ⟨F,G⟩ m
    obtain ⟨adj,nb⟩ := (seReplies100 above band).1 m
    have next := press F (by rightGeo101)
    exact ⟨by rightGeo101,ih nj (by rightGeo101) next.2.2.2.2.1 next.2.2.2.2.2 nb⟩

theorem rightLowRimInt101 {n : ℕ} {s y : ℤ} (big : 15≤s) (room : 2*s+3≤n)
    (row : 1≤y ∧ y≤5) :
    Win n (2*s-1).toNat (s,s+1) (s+4,s) (s+3,y) := by
  let p : ℤ := (n:ℤ)-(2*s+3)
  let L : ℕ := (s-6).toNat
  have extra : 0≤p := by dsimp [p];omega
  have size : (n:ℤ)=p+2*s+3 := by dsimp [p];omega
  have q : WMove n (p+s+2,s+1) (p+s-2,s) (p+s-1,y)
      (p+s+2,s+1) (p+4,6) := by
    right
    refine ⟨rfl,by rightGeo101,by rightGeo101,by rightGeo101,
      (-1,-1),by decide,L,by dsimp [L];omega,by dsimp [L];rightGeo101,?_⟩
    intro j lo hi
    dsimp [L] at hi
    rightGeo101
  have band : se100 n (p+4) 6 (p+s-1) y := by rightGeo101
  have high : (6:ℤ)<s+1 := by omega
  obtain ⟨f,g,a⟩ := seLive100 (by omega) band
  have moved : Win n (2*s-1).toNat (p+s+2,s+1) (p+s-2,s) (p+s-1,y) := by
    rw [show (2*s-1).toNat=(s+4).toNat+L+1 by dsimp [L];omega]
    refine ⟨_,_,q,Or.inr ⟨(f,g),(seReplies100 high band).2 a⟩,?_⟩
    rintro ⟨F,G⟩ m
    obtain ⟨adj,c⟩ := (seReplies100 high band).1 m
    have h : 7+(L:ℤ)=s+1 := by dsimp [L];omega
    have cap : p+s+2≤max (F+3) (p+8+(L:ℤ)) :=
      le_trans (by omega) (le_max_right ..)
    have proof := trackRight101 big size extra L (i:=p+s+2) (x:=F) (y:=G)
      (by rw [h];rightGeo101) (by dsimp [L];rightGeo101) (by rightGeo101) cap c
    exact ⟨by rightGeo101,by simpa only [h] using proof⟩
  have result := DeepArrival.FileMirror.rotateWin moved
  convert result using 1 <;> (try simp [DeepArrival.FileMirror.rot,Prod.ext_iff]) <;> omega

/-- Five entire low ranks on the formerly open right rim, all replies,
and also usable in a smaller box on the same original board. -/
theorem rightLowRim101 {n s : ℕ} {y : ℤ} (big : 15≤s) (room : 2*s+3≤n)
    (row : 1≤y ∧ y≤5) : clockBox100 n s ((s:ℤ)+3) y := by
  have p := rightLowRimInt101 (n:=n) (s:=(s:ℤ)) (by omega) (by omega) row
  unfold clockBox100
  convert p using 1 <;> omega

#print axioms rightReceiver101
#print axioms rightLowRimInt101
#print axioms rightLowRim101
end OMA.S_oeis_a225551.SolUpper101

