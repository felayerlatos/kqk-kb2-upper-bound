import U104ZoneLand
import U104ZoneSlab00
import U104ZoneSlab01
import U104ZoneSlab02
import U104ZoneSlab03
import U104ZoneSlab04
import U104ZoneSlab05
import U104ZoneSlab06
import U104ZoneSlab07
import U104ZoneSlab08
import U104ZoneSlab09
import U104ZoneSlab10
import U104ZoneSlab11
import U95Root
import U96Zone

namespace OMA.S_oeis_a225551.SolUpper104
open SolUpper96 KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem verifyTop104 : topBook104.toList.all (verifyRow96 4 14 topBook104 topFoot104)=true := by
  have t94 : (topBook104.toList.drop 1128).all (verifyRow96 4 14 topBook104 topFoot104)=true := by decide
  have t93 : (topBook104.toList.drop 1116).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=1116) (m:=12) slice104_93 t94
  have t92 : (topBook104.toList.drop 1104).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=1104) (m:=12) slice104_92 t93
  have t91 : (topBook104.toList.drop 1092).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=1092) (m:=12) slice104_91 t92
  have t90 : (topBook104.toList.drop 1080).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=1080) (m:=12) slice104_90 t91
  have t89 : (topBook104.toList.drop 1068).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=1068) (m:=12) slice104_89 t90
  have t88 : (topBook104.toList.drop 1056).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=1056) (m:=12) slice104_88 t89
  have t87 : (topBook104.toList.drop 1044).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=1044) (m:=12) slice104_87 t88
  have t86 : (topBook104.toList.drop 1032).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=1032) (m:=12) slice104_86 t87
  have t85 : (topBook104.toList.drop 1020).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=1020) (m:=12) slice104_85 t86
  have t84 : (topBook104.toList.drop 1008).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=1008) (m:=12) slice104_84 t85
  have t83 : (topBook104.toList.drop 996).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=996) (m:=12) slice104_83 t84
  have t82 : (topBook104.toList.drop 984).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=984) (m:=12) slice104_82 t83
  have t81 : (topBook104.toList.drop 972).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=972) (m:=12) slice104_81 t82
  have t80 : (topBook104.toList.drop 960).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=960) (m:=12) slice104_80 t81
  have t79 : (topBook104.toList.drop 948).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=948) (m:=12) slice104_79 t80
  have t78 : (topBook104.toList.drop 936).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=936) (m:=12) slice104_78 t79
  have t77 : (topBook104.toList.drop 924).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=924) (m:=12) slice104_77 t78
  have t76 : (topBook104.toList.drop 912).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=912) (m:=12) slice104_76 t77
  have t75 : (topBook104.toList.drop 900).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=900) (m:=12) slice104_75 t76
  have t74 : (topBook104.toList.drop 888).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=888) (m:=12) slice104_74 t75
  have t73 : (topBook104.toList.drop 876).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=876) (m:=12) slice104_73 t74
  have t72 : (topBook104.toList.drop 864).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=864) (m:=12) slice104_72 t73
  have t71 : (topBook104.toList.drop 852).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=852) (m:=12) slice104_71 t72
  have t70 : (topBook104.toList.drop 840).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=840) (m:=12) slice104_70 t71
  have t69 : (topBook104.toList.drop 828).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=828) (m:=12) slice104_69 t70
  have t68 : (topBook104.toList.drop 816).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=816) (m:=12) slice104_68 t69
  have t67 : (topBook104.toList.drop 804).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=804) (m:=12) slice104_67 t68
  have t66 : (topBook104.toList.drop 792).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=792) (m:=12) slice104_66 t67
  have t65 : (topBook104.toList.drop 780).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=780) (m:=12) slice104_65 t66
  have t64 : (topBook104.toList.drop 768).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=768) (m:=12) slice104_64 t65
  have t63 : (topBook104.toList.drop 756).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=756) (m:=12) slice104_63 t64
  have t62 : (topBook104.toList.drop 744).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=744) (m:=12) slice104_62 t63
  have t61 : (topBook104.toList.drop 732).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=732) (m:=12) slice104_61 t62
  have t60 : (topBook104.toList.drop 720).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=720) (m:=12) slice104_60 t61
  have t59 : (topBook104.toList.drop 708).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=708) (m:=12) slice104_59 t60
  have t58 : (topBook104.toList.drop 696).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=696) (m:=12) slice104_58 t59
  have t57 : (topBook104.toList.drop 684).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=684) (m:=12) slice104_57 t58
  have t56 : (topBook104.toList.drop 672).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=672) (m:=12) slice104_56 t57
  have t55 : (topBook104.toList.drop 660).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=660) (m:=12) slice104_55 t56
  have t54 : (topBook104.toList.drop 648).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=648) (m:=12) slice104_54 t55
  have t53 : (topBook104.toList.drop 636).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=636) (m:=12) slice104_53 t54
  have t52 : (topBook104.toList.drop 624).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=624) (m:=12) slice104_52 t53
  have t51 : (topBook104.toList.drop 612).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=612) (m:=12) slice104_51 t52
  have t50 : (topBook104.toList.drop 600).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=600) (m:=12) slice104_50 t51
  have t49 : (topBook104.toList.drop 588).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=588) (m:=12) slice104_49 t50
  have t48 : (topBook104.toList.drop 576).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=576) (m:=12) slice104_48 t49
  have t47 : (topBook104.toList.drop 564).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=564) (m:=12) slice104_47 t48
  have t46 : (topBook104.toList.drop 552).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=552) (m:=12) slice104_46 t47
  have t45 : (topBook104.toList.drop 540).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=540) (m:=12) slice104_45 t46
  have t44 : (topBook104.toList.drop 528).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=528) (m:=12) slice104_44 t45
  have t43 : (topBook104.toList.drop 516).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=516) (m:=12) slice104_43 t44
  have t42 : (topBook104.toList.drop 504).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=504) (m:=12) slice104_42 t43
  have t41 : (topBook104.toList.drop 492).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=492) (m:=12) slice104_41 t42
  have t40 : (topBook104.toList.drop 480).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=480) (m:=12) slice104_40 t41
  have t39 : (topBook104.toList.drop 468).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=468) (m:=12) slice104_39 t40
  have t38 : (topBook104.toList.drop 456).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=456) (m:=12) slice104_38 t39
  have t37 : (topBook104.toList.drop 444).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=444) (m:=12) slice104_37 t38
  have t36 : (topBook104.toList.drop 432).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=432) (m:=12) slice104_36 t37
  have t35 : (topBook104.toList.drop 420).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=420) (m:=12) slice104_35 t36
  have t34 : (topBook104.toList.drop 408).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=408) (m:=12) slice104_34 t35
  have t33 : (topBook104.toList.drop 396).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=396) (m:=12) slice104_33 t34
  have t32 : (topBook104.toList.drop 384).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=384) (m:=12) slice104_32 t33
  have t31 : (topBook104.toList.drop 372).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=372) (m:=12) slice104_31 t32
  have t30 : (topBook104.toList.drop 360).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=360) (m:=12) slice104_30 t31
  have t29 : (topBook104.toList.drop 348).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=348) (m:=12) slice104_29 t30
  have t28 : (topBook104.toList.drop 336).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=336) (m:=12) slice104_28 t29
  have t27 : (topBook104.toList.drop 324).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=324) (m:=12) slice104_27 t28
  have t26 : (topBook104.toList.drop 312).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=312) (m:=12) slice104_26 t27
  have t25 : (topBook104.toList.drop 300).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=300) (m:=12) slice104_25 t26
  have t24 : (topBook104.toList.drop 288).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=288) (m:=12) slice104_24 t25
  have t23 : (topBook104.toList.drop 276).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=276) (m:=12) slice104_23 t24
  have t22 : (topBook104.toList.drop 264).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=264) (m:=12) slice104_22 t23
  have t21 : (topBook104.toList.drop 252).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=252) (m:=12) slice104_21 t22
  have t20 : (topBook104.toList.drop 240).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=240) (m:=12) slice104_20 t21
  have t19 : (topBook104.toList.drop 228).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=228) (m:=12) slice104_19 t20
  have t18 : (topBook104.toList.drop 216).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=216) (m:=12) slice104_18 t19
  have t17 : (topBook104.toList.drop 204).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=204) (m:=12) slice104_17 t18
  have t16 : (topBook104.toList.drop 192).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=192) (m:=12) slice104_16 t17
  have t15 : (topBook104.toList.drop 180).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=180) (m:=12) slice104_15 t16
  have t14 : (topBook104.toList.drop 168).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=168) (m:=12) slice104_14 t15
  have t13 : (topBook104.toList.drop 156).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=156) (m:=12) slice104_13 t14
  have t12 : (topBook104.toList.drop 144).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=144) (m:=12) slice104_12 t13
  have t11 : (topBook104.toList.drop 132).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=132) (m:=12) slice104_11 t12
  have t10 : (topBook104.toList.drop 120).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=120) (m:=12) slice104_10 t11
  have t9 : (topBook104.toList.drop 108).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=108) (m:=12) slice104_9 t10
  have t8 : (topBook104.toList.drop 96).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=96) (m:=12) slice104_8 t9
  have t7 : (topBook104.toList.drop 84).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=84) (m:=12) slice104_7 t8
  have t6 : (topBook104.toList.drop 72).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=72) (m:=12) slice104_6 t7
  have t5 : (topBook104.toList.drop 60).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=60) (m:=12) slice104_5 t6
  have t4 : (topBook104.toList.drop 48).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=48) (m:=12) slice104_4 t5
  have t3 : (topBook104.toList.drop 36).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=36) (m:=12) slice104_3 t4
  have t2 : (topBook104.toList.drop 24).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=24) (m:=12) slice104_2 t3
  have t1 : (topBook104.toList.drop 12).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=12) (m:=12) slice104_1 t2
  have t0 : (topBook104.toList.drop 0).all (verifyRow96 4 14 topBook104 topFoot104)=true :=
    chunkJoin95 (i:=0) (m:=12) slice104_0 t1
  simpa only [List.drop_zero] using t0

theorem topWin104 {n k : ℕ} {a : Route96} {z : P45}
    (size : 14≤(n:ℤ)) (id : a∈topBook104.toList) (high : 4<z.2)
    (room : room96 n z a) (pay : 2*z.2+a.g.p≤(k:ℤ)) (north : (k:ℤ)+16≤2*(n:ℤ)) :
    Win n k (add45 z a.g.w) (add45 z a.g.q) z :=
  winRoute96 (by decide) size verifyTop104 topLanding104 id high room pay north


/-- Third black reply to Q→(s+5,s−1). All subsequent choices are
on the real board and charged to the original 2s−1 white moves. -/
theorem closeThirdAlt104 {n : ℕ} {s : ℤ} (big : 15≤s ∧ 2*s+3≤n) :
    Win n (2*s-1).toNat (s,s+2) (s+5,s-1) (s+4,s-3) := by
  have entry : lane104_0∈topBook104.toList := by decide
  have room : room96 n (s+4,s-3) lane104_0 := by simp [room96,lane104_0];omega
  have pay : 2*(s-3)+lane104_0.g.p≤((2*s-1).toNat:ℤ) := by simp [lane104_0];omega
  have proof := topWin104 (z:=(s+4,s-3)) (k:=(2*s-1).toNat)
    (by omega) entry (by dsimp;omega) room pay (by omega)
  convert proof using 1 <;> simp [lane104_0,add45,Prod.ext_iff] <;> omega

#print axioms verifyTop104
#print axioms topWin104
#print axioms closeThirdAlt104

end OMA.S_oeis_a225551.SolUpper104
