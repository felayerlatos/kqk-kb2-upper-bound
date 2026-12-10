import Window
namespace OMA.S_oeis_a225551.SouthTurn
open StraightTurn
open EdgeBridge (After tr)
private def box : Window := ⟨0,11,11,true⟩
private theorem frame {n : ℕ} (big : 11<n) : Fits n 0 box := by simp [Fits,box];omega
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def p0 : Plan := .move (2,2) (1,3) []
private def p1 : Plan := .move (2,3) (1,3) []
private def p2 : Plan := .move (2,3) (3,5) [((0,3),p1)]
private def p3 : Plan := .move (2,2) (3,5) [((0,3),p0),((0,4),p2)]
private def p4 : Plan := .move (2,2) (4,5) [((1,4),p3)]
private def p5 : Plan := .move (3,2) (4,1) []
private def p6 : Plan := .move (4,2) (4,1) []
private def p7 : Plan := .move (4,2) (6,3) [((4,0),p6)]
private def p8 : Plan := .move (3,2) (6,3) [((4,0),p5),((5,0),p7)]
private def p9 : Plan := .move (3,2) (6,4) [((5,1),p8)]
private def p10 : Plan := .move (2,2) (6,4) [((5,2),p9)]
private def p11 : Plan := .move (2,2) (4,0) []
private def p12 : Plan := .move (2,2) (5,1) [((2,0),p11)]
private def p13 : Plan := .move (2,2) (5,0) []
private def p14 : Plan := .move (2,2) (6,1) [((3,0),p13)]
private def p15 : Plan := .move (2,2) (7,1) [((4,0),p14)]
private def p16 : Plan := .move (4,2) (6,3) [((4,0),p6)]
private def p17 : Plan := .move (3,1) (6,3) [((5,0),p16)]
private def p18 : Plan := .move (2,2) (5,5) [((4,3),p10),((2,4),p4)]
private def p19 : Plan := .move (3,2) (2,1) []
private def p20 : Plan := .move (3,2) (4,1) []
private def p21 : Plan := .move (3,2) (6,1) [((2,0),p19),((4,0),p20)]
private def p22 : Plan := .move (2,2) (6,1) [((3,0),p13)]
private def p23 : Plan := .move (3,3) (6,1) [((3,0),p21),((4,0),p22)]
private def p24 : Plan := .move (4,2) (6,0) []
private def p25 : Plan := .move (4,2) (6,4) [((4,0),p24)]
private def p26 : Plan := .move (4,2) (6,3) [((5,0),p25)]
private def p27 : Plan := .move (4,2) (6,3) [((4,0),p6)]
private def p28 : Plan := .move (3,3) (6,3) [((4,0),p26),((5,0),p27)]
private def p29 : Plan := .move (3,3) (6,4) [((4,1),p23),((5,1),p28)]
private def p30 : Plan := .move (3,3) (6,5) [((5,2),p29)]
private theorem end3_5 {n : ℕ} (big : 11<n) : After n 7 (2,2) (3,5) (1,4) := by
  exact after_sound (frame big) 7 (2,2) (3,5) (1,4) [((0,3),p0),((0,4),p2)] (by decide +kernel)
private theorem end4_5 {n : ℕ} (big : 11<n) : After n 8 (2,2) (4,5) (2,4) := by
  exact after_sound (frame big) 8 (2,2) (4,5) (2,4) [((1,4),p3)] (by decide +kernel)
private theorem end5_5 {n : ℕ} (big : 11<n) : After n 9 (2,2) (5,5) (3,4) := by
  exact after_sound (frame big) 9 (2,2) (5,5) (3,4) [((2,4),p4),((4,3),p10)] (by decide +kernel)
private theorem end6_2 {n : ℕ} (big : 11<n) : After n 4 (2,2) (6,2) (4,1) := by
  exact after_sound (frame big) 4 (2,2) (6,2) (4,1) [((3,0),p12),((5,0),p15)] (by decide +kernel)
private theorem end6_3 {n : ℕ} (big : 11<n) : After n 6 (2,2) (6,3) (4,2) := by
  exact after_sound (frame big) 6 (2,2) (6,3) (4,2) [((5,1),p17)] (by decide +kernel)
private theorem end6_4 {n : ℕ} (big : 11<n) : After n 8 (2,2) (6,4) (4,3) := by
  exact after_sound (frame big) 8 (2,2) (6,4) (4,3) [((5,2),p9)] (by decide +kernel)
private theorem end6_5 {n : ℕ} (big : 11<n) : After n 10 (2,2) (6,5) (4,4) := by
  exact after_sound (frame big) 10 (2,2) (6,5) (4,4) [((3,4),p18),((5,3),p30)] (by decide +kernel)
theorem smallFloor {n : ℕ} {u v : ℤ} (big : 11<n) (geo : 3≤u ∧ u≤6 ∧ 2≤v ∧ v≤5 ∧ (u=6 ∨ v=5)) :
    After n (2*v+u-6).toNat (2,2) (u,v) (u-2,v-1) := by
  obtain ⟨ul,uh,vl,vh,last⟩:=geo
  interval_cases u <;> interval_cases v <;> first | omega | exact end3_5 big | exact end4_5 big | exact end5_5 big | exact end6_2 big | exact end6_3 big | exact end6_4 big | exact end6_5 big
#print axioms smallFloor
end OMA.S_oeis_a225551.SouthTurn
