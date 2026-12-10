import U95Root
import U96Land
import U96Slab00
import U96Slab01
import U96Slab02
import U96Slab03
import U96Slab04
import U96Slab05
import U96Slab06
import U96Slab07
import U96Slab08

namespace OMA.S_oeis_a225551.SolUpper96
open KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem verifyTop96 : topBook96.toList.all (verifyRow96 4 14 topBook96 topFoot96)=true := by
  have t71 : (topBook96.toList.drop 852).all (verifyRow96 4 14 topBook96 topFoot96)=true := by decide
  have t70 : (topBook96.toList.drop 840).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=840) (m:=12) slice96_70 t71
  have t69 : (topBook96.toList.drop 828).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=828) (m:=12) slice96_69 t70
  have t68 : (topBook96.toList.drop 816).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=816) (m:=12) slice96_68 t69
  have t67 : (topBook96.toList.drop 804).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=804) (m:=12) slice96_67 t68
  have t66 : (topBook96.toList.drop 792).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=792) (m:=12) slice96_66 t67
  have t65 : (topBook96.toList.drop 780).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=780) (m:=12) slice96_65 t66
  have t64 : (topBook96.toList.drop 768).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=768) (m:=12) slice96_64 t65
  have t63 : (topBook96.toList.drop 756).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=756) (m:=12) slice96_63 t64
  have t62 : (topBook96.toList.drop 744).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=744) (m:=12) slice96_62 t63
  have t61 : (topBook96.toList.drop 732).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=732) (m:=12) slice96_61 t62
  have t60 : (topBook96.toList.drop 720).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=720) (m:=12) slice96_60 t61
  have t59 : (topBook96.toList.drop 708).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=708) (m:=12) slice96_59 t60
  have t58 : (topBook96.toList.drop 696).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=696) (m:=12) slice96_58 t59
  have t57 : (topBook96.toList.drop 684).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=684) (m:=12) slice96_57 t58
  have t56 : (topBook96.toList.drop 672).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=672) (m:=12) slice96_56 t57
  have t55 : (topBook96.toList.drop 660).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=660) (m:=12) slice96_55 t56
  have t54 : (topBook96.toList.drop 648).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=648) (m:=12) slice96_54 t55
  have t53 : (topBook96.toList.drop 636).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=636) (m:=12) slice96_53 t54
  have t52 : (topBook96.toList.drop 624).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=624) (m:=12) slice96_52 t53
  have t51 : (topBook96.toList.drop 612).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=612) (m:=12) slice96_51 t52
  have t50 : (topBook96.toList.drop 600).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=600) (m:=12) slice96_50 t51
  have t49 : (topBook96.toList.drop 588).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=588) (m:=12) slice96_49 t50
  have t48 : (topBook96.toList.drop 576).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=576) (m:=12) slice96_48 t49
  have t47 : (topBook96.toList.drop 564).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=564) (m:=12) slice96_47 t48
  have t46 : (topBook96.toList.drop 552).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=552) (m:=12) slice96_46 t47
  have t45 : (topBook96.toList.drop 540).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=540) (m:=12) slice96_45 t46
  have t44 : (topBook96.toList.drop 528).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=528) (m:=12) slice96_44 t45
  have t43 : (topBook96.toList.drop 516).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=516) (m:=12) slice96_43 t44
  have t42 : (topBook96.toList.drop 504).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=504) (m:=12) slice96_42 t43
  have t41 : (topBook96.toList.drop 492).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=492) (m:=12) slice96_41 t42
  have t40 : (topBook96.toList.drop 480).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=480) (m:=12) slice96_40 t41
  have t39 : (topBook96.toList.drop 468).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=468) (m:=12) slice96_39 t40
  have t38 : (topBook96.toList.drop 456).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=456) (m:=12) slice96_38 t39
  have t37 : (topBook96.toList.drop 444).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=444) (m:=12) slice96_37 t38
  have t36 : (topBook96.toList.drop 432).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=432) (m:=12) slice96_36 t37
  have t35 : (topBook96.toList.drop 420).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=420) (m:=12) slice96_35 t36
  have t34 : (topBook96.toList.drop 408).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=408) (m:=12) slice96_34 t35
  have t33 : (topBook96.toList.drop 396).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=396) (m:=12) slice96_33 t34
  have t32 : (topBook96.toList.drop 384).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=384) (m:=12) slice96_32 t33
  have t31 : (topBook96.toList.drop 372).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=372) (m:=12) slice96_31 t32
  have t30 : (topBook96.toList.drop 360).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=360) (m:=12) slice96_30 t31
  have t29 : (topBook96.toList.drop 348).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=348) (m:=12) slice96_29 t30
  have t28 : (topBook96.toList.drop 336).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=336) (m:=12) slice96_28 t29
  have t27 : (topBook96.toList.drop 324).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=324) (m:=12) slice96_27 t28
  have t26 : (topBook96.toList.drop 312).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=312) (m:=12) slice96_26 t27
  have t25 : (topBook96.toList.drop 300).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=300) (m:=12) slice96_25 t26
  have t24 : (topBook96.toList.drop 288).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=288) (m:=12) slice96_24 t25
  have t23 : (topBook96.toList.drop 276).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=276) (m:=12) slice96_23 t24
  have t22 : (topBook96.toList.drop 264).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=264) (m:=12) slice96_22 t23
  have t21 : (topBook96.toList.drop 252).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=252) (m:=12) slice96_21 t22
  have t20 : (topBook96.toList.drop 240).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=240) (m:=12) slice96_20 t21
  have t19 : (topBook96.toList.drop 228).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=228) (m:=12) slice96_19 t20
  have t18 : (topBook96.toList.drop 216).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=216) (m:=12) slice96_18 t19
  have t17 : (topBook96.toList.drop 204).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=204) (m:=12) slice96_17 t18
  have t16 : (topBook96.toList.drop 192).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=192) (m:=12) slice96_16 t17
  have t15 : (topBook96.toList.drop 180).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=180) (m:=12) slice96_15 t16
  have t14 : (topBook96.toList.drop 168).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=168) (m:=12) slice96_14 t15
  have t13 : (topBook96.toList.drop 156).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=156) (m:=12) slice96_13 t14
  have t12 : (topBook96.toList.drop 144).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=144) (m:=12) slice96_12 t13
  have t11 : (topBook96.toList.drop 132).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=132) (m:=12) slice96_11 t12
  have t10 : (topBook96.toList.drop 120).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=120) (m:=12) slice96_10 t11
  have t9 : (topBook96.toList.drop 108).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=108) (m:=12) slice96_9 t10
  have t8 : (topBook96.toList.drop 96).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=96) (m:=12) slice96_8 t9
  have t7 : (topBook96.toList.drop 84).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=84) (m:=12) slice96_7 t8
  have t6 : (topBook96.toList.drop 72).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=72) (m:=12) slice96_6 t7
  have t5 : (topBook96.toList.drop 60).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=60) (m:=12) slice96_5 t6
  have t4 : (topBook96.toList.drop 48).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=48) (m:=12) slice96_4 t5
  have t3 : (topBook96.toList.drop 36).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=36) (m:=12) slice96_3 t4
  have t2 : (topBook96.toList.drop 24).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=24) (m:=12) slice96_2 t3
  have t1 : (topBook96.toList.drop 12).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=12) (m:=12) slice96_1 t2
  have t0 : (topBook96.toList.drop 0).all (verifyRow96 4 14 topBook96 topFoot96)=true :=
    chunkJoin95 (i:=0) (m:=12) slice96_0 t1
  simpa only [List.drop_zero] using t0

theorem topWin96 {n k : ℕ} {a : Route96} {z : P45}
    (size : 14≤(n:ℤ)) (id : a∈topBook96.toList) (high : 4<z.2)
    (room : room96 n z a) (pay : 2*z.2+a.g.p≤(k:ℤ)) (north : (k:ℤ)+16≤2*(n:ℤ)) :
    Win n k (add45 z a.g.w) (add45 z a.g.q) z :=
  winRoute96 (by decide) size verifyTop96 topLanding96 id high room pay north

/-- One proof for the whole high end of the before-copy family.
Its upper endpoint is the minimally budgeted distance-from-top case. -/
theorem beforeCopyTop96 {r V : ℕ} (high : 9≤V) (top : V≤2*r+2) :
    let z := beforeCopy95 r V
    After (4*r+15) (2*V+5) z.w z.q z.b := by
  dsimp only
  obtain ⟨w,q,b⟩ := beforeCopyCoords95 r V
  rw [w,q,b]
  refine beforeCopyAfter95 ?_ ?_ ?_ ?_
  · simp [OnBoard,wb95,add45] <;> omega
  · have id : lane96_0∈topBook96.toList := by decide
    have room : room96 (4*r+15) (add45 (wb95 r V) (0,-1)) lane96_0 := by
      simp [room96,wb95,add45,lane96_0] <;> omega
    have pay : 2*(add45 (wb95 r V) (0,-1)).2+lane96_0.g.p≤((2*V+5:ℕ):ℤ) := by
      simp [wb95,add45,lane96_0] <;> omega
    have wx : add45 (0,-1) lane96_0.g.w=(-6,2) := by decide
    have qx : add45 (0,-1) lane96_0.g.q=(1,2) := by decide
    have won := topWin96 (by omega) id (by simp [wb95,add45];omega) room pay (by omega)
    simpa only [←shiftAssoc94,wx,qx] using won
  · have id : lane96_834∈topBook96.toList := by decide
    have room : room96 (4*r+15) (add45 (wb95 r V) (-1,1)) lane96_834 := by
      simp [room96,wb95,add45,lane96_834] <;> omega
    have pay : 2*(add45 (wb95 r V) (-1,1)).2+lane96_834.g.p≤((2*V+5:ℕ):ℤ) := by
      simp [wb95,add45,lane96_834] <;> omega
    have wx : add45 (-1,1) lane96_834.g.w=(-6,2) := by decide
    have qx : add45 (-1,1) lane96_834.g.q=(1,2) := by decide
    have won := topWin96 (by omega) id (by simp [wb95,add45];omega) room pay (by omega)
    simpa only [←shiftAssoc94,wx,qx] using won
  · have id : lane96_836∈topBook96.toList := by decide
    have room : room96 (4*r+15) (add45 (wb95 r V) (-1,-1)) lane96_836 := by
      simp [room96,wb95,add45,lane96_836] <;> omega
    have pay : 2*(add45 (wb95 r V) (-1,-1)).2+lane96_836.g.p≤((2*V+5:ℕ):ℤ) := by
      simp [wb95,add45,lane96_836] <;> omega
    have wx : add45 (-1,-1) lane96_836.g.w=(-6,2) := by decide
    have qx : add45 (-1,-1) lane96_836.g.q=(1,2) := by decide
    have won := topWin96 (by omega) id (by simp [wb95,add45];omega) room pay (by omega)
    simpa only [←shiftAssoc94,wx,qx] using won


theorem earlierCopyFull96 {r V : ℕ} (high : 9≤V) (top : V≤2*r+2) :
    let n := 4*r+15
    let a := earlyArm90 (2*r+8)
    let z := beforeCopy95 r V
    RootLine38 n (0,0) (1,0) (((2*r+8:ℕ):ℤ),((2*r+8:ℕ):ℤ)) 4 0 a.w (1,0) a.b ∧
    WMove n a.w (1,0) a.b a.w a.q ∧
    WestTrace91 n (4*r+8-V) a z ∧
    upperT90 n=(4*r+13-V)+(2*r+V+7) ∧
    After n (2*r+V+7) z.w z.q z.b := by
  dsimp only
  have pre := beforeCopyTrace95 high top
  have tail := beforeCopyTop96 high top
  refine ⟨pre.1,pre.2.1,pre.2.2.1,pre.2.2.2,tail.1,?_⟩
  intro f bm
  exact ⟨(tail.2 f bm).1,liftBudget (tail.2 f bm).2 (by omega)⟩

theorem distanceFromTop96 {r V d : ℕ} (eq : V+d=2*r+2) (high : 9≤V) :
    let z := beforeCopy95 r V
    2*r+V+7=2*V+5+d ∧ After (4*r+15) (2*V+5+d) z.w z.q z.b := by
  dsimp only
  have clock : 2*r+V+7=2*V+5+d := by omega
  exact ⟨clock,by rw [←clock];exact (earlierCopyFull96 high (by omega)).2.2.2.2⟩

#print axioms beforeCopyTop96
#print axioms earlierCopyFull96
#print axioms distanceFromTop96

end OMA.S_oeis_a225551.SolUpper96
