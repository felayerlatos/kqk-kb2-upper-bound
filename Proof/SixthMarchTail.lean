import SixthWideScope
import SixthNewStockPorts
import SixthWestStockPorts

namespace OMA.S_oeis_a225551.SixthRecovery
open KnightRun Shared SolUpper98 SolUpper100 SolUpper110 NearWestRecovery
set_option maxHeartbeats 8000000

def detourRemainingFour (h c j : ℤ) : Prop :=
  (h=1 ∧ c=5 ∧ j=-1) ∨
  (h=1 ∧ c=5 ∧ j=1) ∨
  (h=2 ∧ c=5 ∧ j=-1) ∨
  (h=2 ∧ c=5 ∧ j=1)

private def Paid (h c j : ℤ) : Prop :=
  (h=1 ∧ c=4 ∧ j=-1) ∨
  (h=1 ∧ c=6 ∧ j=-1) ∨
  (h=1 ∧ c=6 ∧ j=1) ∨
  (h=1 ∧ c=7 ∧ j=-1) ∨
  (h=1 ∧ c=7 ∧ j=1) ∨
  (h=1 ∧ c=8 ∧ j=-1) ∨
  (h=1 ∧ c=8 ∧ j=1) ∨
  (h=1 ∧ c=9 ∧ j=-1) ∨
  (h=1 ∧ c=9 ∧ j=1) ∨
  (h=2 ∧ c=4 ∧ j=-1) ∨
  (h=2 ∧ c=7 ∧ j=-1) ∨
  (h=2 ∧ c=7 ∧ j=1) ∨
  (h=2 ∧ c=8 ∧ j=-1) ∨
  (h=2 ∧ c=8 ∧ j=1) ∨
  (h=2 ∧ c=9 ∧ j=-1) ∨
  (h=2 ∧ c=9 ∧ j=1) ∨
  (h=2 ∧ c=1 ∧ j=-3) ∨
  (h=2 ∧ c=6 ∧ j=-1) ∨
  (h=2 ∧ c=6 ∧ j=1) ∨
  (h=3 ∧ c=1 ∧ j=-3) ∨
  (h=4 ∧ c=1 ∧ j=-3) ∨
  (h=5 ∧ c=1 ∧ j=-3) ∨
  (h=6 ∧ c=1 ∧ j=-3)

private theorem partition (h c j : ℤ) (G : wideFiveSeamShape h c j) :
    detourRemainingFour h c j ∨ Paid h c j := by
  unfold detourRemainingFour Paid
  unfold wideFiveSeamShape at G
  rcases G with ⟨L,U,rfl,rfl⟩ | ⟨L,U,C1,C2,J,X⟩
  · have H : h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 := by omega
    rcases H with rfl|rfl|rfl|rfl|rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl⟩))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl⟩)))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl⟩))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl⟩)))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl⟩)))))))))))))))))))))))
  · have H : h=1 ∨ h=2 := by omega
    have C : c=4 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 ∨ c=9 := by omega
    rcases H with rfl|rfl <;> rcases C with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases J with rfl|rfl
    · exact Or.inr (Or.inl (⟨rfl,rfl,rfl⟩))
    · omega
    · exact Or.inl (Or.inl (⟨rfl,rfl,rfl⟩))
    · exact Or.inl (Or.inr (Or.inl (⟨rfl,rfl,rfl⟩)))
    · exact Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl⟩))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl⟩)))))))))))
    · omega
    · exact Or.inl (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl⟩))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl⟩)))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl⟩))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl⟩))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl⟩)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl⟩))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl⟩)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl⟩))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl⟩)))))))))))))))))

def detourPendingFour (t : ℕ) : Prop :=
  ∀ i x y : ℤ, OnBoard (board98 t) (i,(t:ℤ)-1) →
    min ((t:ℤ)-1) (x-1)≤i → i≤x+1 → i≤(t:ℤ)-1 →
    sw100 (board98 t) ((t:ℤ)+3) ((t:ℤ)-2) x y →
    detourRemainingFour ((t:ℤ)-2-y) ((t:ℤ)+3-x) (i-x) →
    Win (board98 t) (2*t-5) (i,(t:ℤ)-1) ((t:ℤ)+3,(t:ℤ)-2) (x,y)

private theorem provedSubset {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (good : Paid ((t:ℤ)-2-y) ((t:ℤ)+3-x) (i-x)) :
    Win (board98 t) (2*t-5) (i,(t:ℤ)-1) ((t:ℤ)+3,(t:ℤ)-2) (x,y) := by
  let s : ℤ := (t:ℤ)-2
  have board : (board98 t:ℤ)=2*s+3 := by simp [board98,s];omega
  have size : 36≤s := by dsimp [s];omega
  unfold Paid at good
  rcases good with ⟨H0,C0,J0⟩|⟨H1,C1,J1⟩|⟨H2,C2,J2⟩|⟨H3,C3,J3⟩|⟨H4,C4,J4⟩|⟨H5,C5,J5⟩|⟨H6,C6,J6⟩|⟨H7,C7,J7⟩|⟨H8,C8,J8⟩|⟨H9,C9,J9⟩|⟨H10,C10,J10⟩|⟨H11,C11,J11⟩|⟨H12,C12,J12⟩|⟨H13,C13,J13⟩|⟨H14,C14,J14⟩|⟨H15,C15,J15⟩|⟨H16,C16,J16⟩|⟨H17,C17,J17⟩|⟨H18,C18,J18⟩|⟨H19,C19,J19⟩|⟨H20,C20,J20⟩|⟨H21,C21,J21⟩|⟨H22,C22,J22⟩
  · have z := sixthNewStockHub_0 size board
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  · have z := sixthNewStockHub_1 size board
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  · have z := sixthNewStockHub_2 size board
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  · have z := sixthNewStockHub_3 size board
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  · have z := sixthNewStockHub_4 size board
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  · have z := sixthNewStockHub_5 size board
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  · have z := sixthNewStockHub_6 size board
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  · have z := sixthNewStockHub_7 size board
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  · have z := sixthNewStockHub_8 size board
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  · have z := sixthNewStockHub_9 size board
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  · have z := sixthNewStockHub_10 size board
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  · have z := sixthNewStockHub_11 size board
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  · have z := sixthNewStockHub_12 size board
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  · have z := sixthNewStockHub_13 size board
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  · have z := sixthNewStockHub_14 size board
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  · have z := sixthNewStockHub_15 size board
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  · have z := sixthWestStockHub_0 size board
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  · have z := sixthWestStockHub_1 size board
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  · have z := sixthWestStockHub_2 size board
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  · have z := sixthWestStockHub_3 size board
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  · have z := sixthWestStockHub_4 size board
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  · have z := sixthWestStockHub_5 size board
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  · have z := sixthWestStockHub_6 size board
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega

theorem detourNamedCentreIfFour75 {t : ℕ} (big : 38≤t) (left : detourPendingFour t) :
    Win (board98 t) (3*t-4) (0,0) (1,0) ((t:ℤ),(t:ℤ)) := by
  apply namedCentreIfWideFinite75 big
  intro i x y W lo hi cap B G
  rcases partition _ _ _ G with C|C
  · exact left i x y W lo hi cap B C
  · exact provedSubset big C

#print axioms detourNamedCentreIfFour75
private theorem tailOutsidePoint {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (W : OnBoard (board98 t) (i,(t:ℤ)-1))
    (lo : min ((t:ℤ)-1) (x-1)≤i) (hi : i≤x+1) (cap : i≤(t:ℤ)-1)
    (B : sw100 (board98 t) ((t:ℤ)+3) ((t:ℤ)-2) x y)
    (remain : wideFiveSeamShape ((t:ℤ)-2-y) ((t:ℤ)+3-x) (i-x) →
      Win (board98 t) (2*t-5) (i,(t:ℤ)-1) ((t:ℤ)+3,(t:ℤ)-2) (x,y)) :
    Win (board98 t) (2*t-5) (i,(t:ℤ)-1) ((t:ℤ)+3,(t:ℤ)-2) (x,y) := by
  let s : ℤ := (t:ℤ)-2
  let h := s-y
  let c := s+5-x
  let j := i-x
  have cEq : c=((t:ℤ)+3-x) := by dsimp [c,s];omega
  have Bd : (board98 t:ℤ)=2*s+3 := by simp [board98,s];omega
  have boxS : 36≤s := by dsimp [s];omega
  have W' : OnBoard (board98 t) (i,s+1) := by
    have A : s+1=(t:ℤ)-1 := by dsimp [s];omega
    rwa [A]
  have loExact : 3≤c → -1≤j := by
    intro C
    have E : x-1≤(t:ℤ)-1 := by dsimp [c,s] at C;omega
    rw [min_eq_right E] at lo
    dsimp [j]
    omega
  have X := B.1.1
  have Y := B.1.2.2.1
  have ct : 1≤c := by have a:=B.2.1;dsimp [s,c];omega
  have hh : 1≤h := by have a:=B.2.2.1;dsimp [s,h];omega
  have nd : c≠h := by have a:=B.2.2.2;dsimp [s,c,h];omega
  have east : x≤s+4 := by dsimp [c] at ct;omega
  have lag := wideFiveLag lo cap B
  have lag' : x-2≤i ∨ (x=s+4 ∧ i=s+1) := by dsimp [s] at *;omega
  by_cases yy : y=0
  · subst y
    have z := wideFiveNorthEdge (p:=5) (⟨by omega,Bd,rfl⟩ : 14≤s ∧ (board98 t:ℤ)=2*s+3 ∧ (5:ℤ)=5)
      W' ⟨by omega,hi⟩ ⟨X,by omega⟩
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  by_cases xx : x=0
  · subst x
    have z := wideFiveWestEdge (p:=5) (⟨by omega,Bd,rfl⟩ : 14≤s ∧ (board98 t:ℤ)=2*s+3 ∧ (5:ℤ)=5)
      ⟨W.1,by omega⟩ ⟨Y,by dsimp [h] at hh;omega⟩
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  have X1 : 1≤x := by omega
  have Y1 : 1≤y := by omega
  have W0 : OnBoard (board98 t) (x+j,s+1) := by simpa [j] using W'
  by_cases corner : x≤8 ∧ 8≤h
  · have z := wideFiveCorner Bd boxS Y1 corner.2 X1 corner.1 ⟨by dsimp [j] at *;omega,by dsimp [j];omega⟩ W0
    convert z using 1 <;> simp [s,j,Prod.ext_iff] <;> omega
  by_cases west : x≤18 ∧ x+14≤y ∧ 5≤h
  · have z := wideFiveWestMarch Bd boxS west.2.1 west.2.2 X1 west.1
      ⟨by dsimp [j] at *;omega,by dsimp [j];omega⟩ W0
    convert z using 1 <;> simp [s,j,Prod.ext_iff] <;> omega
  by_cases edge : c=1 ∧ h≤6
  · have j0 : j=-3 := by
      have E : x=s+4 := by dsimp [c] at *;omega
      rw [min_def] at lo
      split at lo <;> dsimp [s,j] at * <;> omega
    exact remain (Or.inl ⟨by omega,edge.2,(by rw [←cEq];exact edge.1),j0⟩)
  by_cases small : h≤4
  · have C2 : 2≤c := by omega
    have lo2 : x-2≤i := by dsimp [c] at *;omega
    by_cases medium : c=10
    · have L := loExact (by omega)
      exact wideFiveTightWidth75 big lo2 hi B (by rw [←cEq];exact medium) small (by dsimp [j] at L;omega)
    by_cases cheap : 11≤c ∨ c≤9 ∧ closeCovered h j c
    · exact wideFiveLow75 big W lo2 hi B X1 small (by rw [←cEq];exact cheap)
    have L := loExact (by unfold closeCovered at cheap;omega)
    apply remain
    unfold wideFiveSeamShape
    unfold closeCovered at cheap
    dsimp [s,h,c,j] at *
    omega
  by_cases roof : h≤6
  · have C2 : 2≤c := by omega
    have lo2 : x-2≤i := by dsimp [c] at *;omega
    have x16 : 16≤x := by dsimp [h] at *;omega
    exact wideFiveRoof75 big lo2 hi B x16 (by omega)
  by_cases seven : h=7
  · have x16 : 16≤x := by dsimp [h] at *;omega
    have z := wideFiveSevenCut Bd boxS seven x16 east (by dsimp [h] at *;omega) lag' hi W'
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  by_cases band : h≤11
  · have x12 : 12≤x := by dsimp [h] at *;omega
    have z := wideFiveBandDropNear Bd boxS ⟨by omega,band⟩ x12 east (by dsimp [h] at *;omega) lag' hi W'
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  by_cases seam : x=s+4 ∧ y=1
  · have Ii : i=s+1 := by
      rw [min_def] at lo
      split at lo <;> dsimp [s] at * <;> omega
    have z := wideFiveLastSeamAtOne Bd boxS
    convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega
  have wd : 9≤x ∧ (10≤x ∨ 14≤s-y) := by dsimp [h] at *;omega
  have z := wideFiveDeepDropNear Bd boxS (by omega) wd east Y1 (by omega) lag' hi W'
  convert z using 1 <;> simp [s,Prod.ext_iff] <;> omega

theorem tailOutsideFour {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (W : OnBoard (board98 t) (i,(t:ℤ)-1))
    (lo : min ((t:ℤ)-1) (x-1)≤i) (hi : i≤x+1) (cap : i≤(t:ℤ)-1)
    (B : sw100 (board98 t) ((t:ℤ)+3) ((t:ℤ)-2) x y)
    (good : ¬detourRemainingFour ((t:ℤ)-2-y) ((t:ℤ)+3-x) (i-x)) :
    Win (board98 t) (2*t-5) (i,(t:ℤ)-1) ((t:ℤ)+3,(t:ℤ)-2) (x,y) := by
  apply tailOutsidePoint big W lo hi cap B
  intro g
  rcases partition _ _ _ g with h | h
  · exact False.elim (good h)
  · exact provedSubset big h

#print axioms tailOutsideFour
end OMA.S_oeis_a225551.SixthRecovery
