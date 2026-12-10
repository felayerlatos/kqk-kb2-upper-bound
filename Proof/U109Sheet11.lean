import U109Certificate
import U109Sheet12
namespace OMA.S_oeis_a225551.SolUpper109
open KnightRun Shared SolLower45 SolUpper98
set_option maxHeartbeats 13000000
set_option maxRecDepth 7500

theorem routeNode109_165 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-3,-1),(-5,-5)⟩ :=
  oneStep109 big (u:=(some (-3,-4))) (F:=[(-6,-5),(-4,-6),(-6,-6)]) (by decide)
    ⟨routeNode109_22 big, routeNode109_23 big, routeNode109_21 big, True.intro⟩

theorem routeNode109_166 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-3,-1),(-5,-4)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_167 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-3,-1),(-5,-2)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_168 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-3,-1),(-4,-5)⟩ :=
  oneStep109 big (u:=(some (-3,-3))) (F:=[(-4,-6),(-5,-4),(-5,-6)]) (by decide)
    ⟨routeNode109_28 big, routeNode109_27 big, routeNode109_26 big, True.intro⟩

theorem routeNode109_169 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-3,-1),(-4,-4)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_170 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-3,-1),(-4,-3)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_171 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-3,0),(-5,-4)⟩ :=
  oneStep109 big (u:=(some (-3,-3))) (F:=[(-6,-4),(-4,-5),(-6,-5)]) (by decide)
    ⟨routeNode109_25 big, routeNode109_29 big, routeNode109_24 big, True.intro⟩

theorem routeNode109_172 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-3,0),(-5,-3)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_173 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-3,0),(-5,-1)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_174 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-3,0),(-4,-4)⟩ :=
  oneStep109 big (u:=(some (-3,-2))) (F:=[(-4,-5),(-5,-3),(-5,-5)]) (by decide)
    ⟨routeNode109_34 big, routeNode109_33 big, routeNode109_32 big, True.intro⟩

theorem routeNode109_175 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-3,0),(-4,-3)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_176 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-3,0),(-4,-2)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_177 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-2,-1),(-5,-5)⟩ :=
  oneStep109 big (u:=(some (-4,-3))) (F:=[(-5,-6),(-6,-4),(-6,-6)]) (by decide)
    ⟨routeNode109_5 big, routeNode109_4 big, routeNode109_3 big, True.intro⟩

theorem routeNode109_178 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-2,-1),(-5,-3)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_179 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-2,-1),(-5,-2)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_180 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-2,-1),(-4,-5)⟩ :=
  oneStep109 big (u:=(some (-2,-4))) (F:=[(-5,-5),(-3,-6),(-5,-6)]) (by decide)
    ⟨routeNode109_55 big, routeNode109_59 big, routeNode109_54 big, True.intro⟩

theorem routeNode109_181 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-2,-1),(-4,-4)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_182 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-2,-1),(-4,-2)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_183 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-2,-1),(-3,-5)⟩ :=
  oneStep109 big (u:=(some (-2,-3))) (F:=[(-3,-6),(-4,-4),(-4,-6)]) (by decide)
    ⟨routeNode109_64 big, routeNode109_63 big, routeNode109_62 big, True.intro⟩

theorem routeNode109_184 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-2,-1),(-3,-4)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_185 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-2,-1),(-3,-3)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_186 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-2,0),(-5,-4)⟩ :=
  oneStep109 big (u:=(some (-4,-2))) (F:=[(-5,-5),(-6,-3),(-6,-5)]) (by decide)
    ⟨routeNode109_8 big, routeNode109_7 big, routeNode109_6 big, True.intro⟩

theorem routeNode109_187 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-2,0),(-5,-2)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_188 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-2,0),(-5,-1)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_189 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-2,0),(-4,-4)⟩ :=
  oneStep109 big (u:=(some (-2,-3))) (F:=[(-5,-4),(-3,-5),(-5,-5)]) (by decide)
    ⟨routeNode109_61 big, routeNode109_65 big, routeNode109_60 big, True.intro⟩

theorem routeNode109_190 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-2,0),(-4,-3)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_191 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-2,0),(-4,-1)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_192 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-2,0),(-3,-4)⟩ :=
  oneStep109 big (u:=(some (-2,-2))) (F:=[(-3,-5),(-4,-3),(-4,-5)]) (by decide)
    ⟨routeNode109_70 big, routeNode109_69 big, routeNode109_68 big, True.intro⟩

theorem routeNode109_193 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-2,0),(-3,-3)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_194 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-2,0),(-3,-2)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_195 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-4),(-5,-7)⟩ :=
  oneStep109 big (u:=(some (-3,-6))) (F:=[(-6,-7),(-4,-8),(-6,-8)]) (by decide)
    ⟨routeNode109_16 big, routeNode109_17 big, routeNode109_15 big, True.intro⟩

theorem routeNode109_196 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-4),(-5,-6)⟩ :=
  oneStep109 big (u:=(some (-4,-4))) (F:=[(-5,-7),(-6,-5),(-6,-7)]) (by decide)
    ⟨routeNode109_2 big, routeNode109_1 big, routeNode109_0 big, True.intro⟩

theorem routeNode109_197 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-4),(-5,-5)⟩ :=
  oneStep109 big (u:=(some (-3,-4))) (F:=[(-6,-5),(-4,-6),(-6,-6)]) (by decide)
    ⟨routeNode109_22 big, routeNode109_23 big, routeNode109_21 big, True.intro⟩

theorem routeNode109_198 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-4),(-4,-6)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_199 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-4),(-4,-5)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_200 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-4),(-3,-7)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_201 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-4),(-3,-5)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_202 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-4),(-2,-7)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_203 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-4),(-2,-6)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_204 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-3),(-5,-5)⟩ :=
  oneStep109 big (u:=(some (-4,-3))) (F:=[(-5,-6),(-6,-4),(-6,-6)]) (by decide)
    ⟨routeNode109_5 big, routeNode109_4 big, routeNode109_3 big, True.intro⟩

theorem routeNode109_205 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-3),(-5,-4)⟩ :=
  oneStep109 big (u:=(some (-3,-3))) (F:=[(-6,-4),(-4,-5),(-6,-5)]) (by decide)
    ⟨routeNode109_25 big, routeNode109_29 big, routeNode109_24 big, True.intro⟩

theorem routeNode109_206 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-3),(-4,-7)⟩ :=
  oneStep109 big (u:=(some (-3,-5))) (F:=[(-4,-8),(-5,-6),(-5,-8)]) (by decide)
    ⟨routeNode109_20 big, routeNode109_19 big, routeNode109_18 big, True.intro⟩

theorem routeNode109_207 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-3),(-4,-5)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_208 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-3),(-4,-4)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_209 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-3),(-3,-7)⟩ :=
  oneStep109 big (u:=(some (-1,-6))) (F:=[(-4,-7),(-2,-8),(-4,-8)]) (by decide)
    ⟨routeNode109_82 big, routeNode109_83 big, routeNode109_81 big, True.intro⟩

theorem routeNode109_210 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-3),(-3,-6)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_211 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-3),(-3,-4)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_212 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-3),(-2,-7)⟩ :=
  oneStep109 big (u:=(some (-1,-5))) (F:=[(-2,-8),(-3,-6),(-3,-8)]) (by decide)
    ⟨routeNode109_86 big, routeNode109_85 big, routeNode109_84 big, True.intro⟩

theorem routeNode109_213 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-3),(-2,-6)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_214 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-3),(-2,-5)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_215 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-1),(-5,-4)⟩ :=
  oneStep109 big (u:=(some (-3,-3))) (F:=[(-6,-4),(-4,-5),(-6,-5)]) (by decide)
    ⟨routeNode109_25 big, routeNode109_29 big, routeNode109_24 big, True.intro⟩

theorem routeNode109_216 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-1),(-5,-3)⟩ :=
  oneStep109 big (u:=(some (-4,-1))) (F:=[(-5,-4),(-6,-2),(-6,-4)]) (by decide)
    ⟨routeNode109_11 big, routeNode109_10 big, routeNode109_9 big, True.intro⟩

theorem routeNode109_217 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-1),(-5,-2)⟩ :=
  oneStep109 big (u:=(some (-3,-1))) (F:=[(-6,-2),(-4,-3),(-6,-3)]) (by decide)
    ⟨routeNode109_37 big, routeNode109_41 big, routeNode109_36 big, True.intro⟩

theorem routeNode109_218 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-1),(-4,-5)⟩ :=
  oneStep109 big (u:=(some (-3,-3))) (F:=[(-4,-6),(-5,-4),(-5,-6)]) (by decide)
    ⟨routeNode109_28 big, routeNode109_27 big, routeNode109_26 big, True.intro⟩

theorem routeNode109_219 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-1),(-4,-3)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_220 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-1),(-4,-2)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_221 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-1),(-3,-5)⟩ :=
  oneStep109 big (u:=(some (-1,-4))) (F:=[(-4,-5),(-2,-6),(-4,-6)]) (by decide)
    ⟨routeNode109_88 big, routeNode109_92 big, routeNode109_87 big, True.intro⟩

theorem routeNode109_222 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-1),(-3,-4)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_223 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-1),(-3,-2)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_224 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-1),(-2,-5)⟩ :=
  oneStep109 big (u:=(some (-1,-3))) (F:=[(-2,-6),(-3,-4),(-3,-6)]) (by decide)
    ⟨routeNode109_97 big, routeNode109_96 big, routeNode109_95 big, True.intro⟩

theorem routeNode109_225 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-1),(-2,-4)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_226 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,-1),(-2,-3)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_227 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,0),(-5,-3)⟩ :=
  oneStep109 big (u:=(some (-3,-2))) (F:=[(-6,-3),(-4,-4),(-6,-4)]) (by decide)
    ⟨routeNode109_31 big, routeNode109_35 big, routeNode109_30 big, True.intro⟩

theorem routeNode109_228 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,0),(-5,-2)⟩ :=
  oneStep109 big (u:=(some (-4,0))) (F:=[(-5,-3),(-6,-1),(-6,-3)]) (by decide)
    ⟨routeNode109_14 big, routeNode109_13 big, routeNode109_12 big, True.intro⟩

theorem routeNode109_229 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,0),(-5,-1)⟩ :=
  oneStep109 big (u:=(some (-3,0))) (F:=[(-6,-1),(-4,-2),(-6,-2)]) (by decide)
    ⟨routeNode109_43 big, routeNode109_47 big, routeNode109_42 big, True.intro⟩

theorem routeNode109_230 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,0),(-4,-4)⟩ :=
  oneStep109 big (u:=(some (-3,-2))) (F:=[(-4,-5),(-5,-3),(-5,-5)]) (by decide)
    ⟨routeNode109_34 big, routeNode109_33 big, routeNode109_32 big, True.intro⟩

theorem routeNode109_231 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,0),(-4,-2)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_232 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,0),(-4,-1)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_233 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,0),(-3,-4)⟩ :=
  oneStep109 big (u:=(some (-1,-3))) (F:=[(-4,-4),(-2,-5),(-4,-5)]) (by decide)
    ⟨routeNode109_94 big, routeNode109_98 big, routeNode109_93 big, True.intro⟩

theorem routeNode109_234 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,0),(-3,-3)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_235 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,0),(-3,-1)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_236 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,0),(-2,-4)⟩ :=
  oneStep109 big (u:=(some (-1,-2))) (F:=[(-2,-5),(-3,-3),(-3,-5)]) (by decide)
    ⟨routeNode109_103 big, routeNode109_102 big, routeNode109_101 big, True.intro⟩

theorem routeNode109_237 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,0),(-2,-3)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_238 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(-1,0),(-2,-2)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_239 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-3),(-4,-6)⟩ :=
  oneStep109 big (u:=(some (-2,-5))) (F:=[(-5,-6),(-3,-7),(-5,-7)]) (by decide)
    ⟨routeNode109_49 big, routeNode109_53 big, routeNode109_48 big, True.intro⟩

theorem routeNode109_240 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-3),(-4,-5)⟩ :=
  oneStep109 big (u:=(some (-3,-3))) (F:=[(-4,-6),(-5,-4),(-5,-6)]) (by decide)
    ⟨routeNode109_28 big, routeNode109_27 big, routeNode109_26 big, True.intro⟩

theorem routeNode109_241 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-3),(-4,-4)⟩ :=
  oneStep109 big (u:=(some (-2,-3))) (F:=[(-5,-4),(-3,-5),(-5,-5)]) (by decide)
    ⟨routeNode109_61 big, routeNode109_65 big, routeNode109_60 big, True.intro⟩

theorem routeNode109_242 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-3),(-3,-7)⟩ :=
  oneStep109 big (u:=(some (-2,-5))) (F:=[(-3,-8),(-4,-6),(-4,-8)]) (by decide)
    ⟨routeNode109_52 big, routeNode109_51 big, routeNode109_50 big, True.intro⟩

theorem routeNode109_243 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-3),(-3,-5)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_244 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-3),(-3,-4)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_245 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-3),(-2,-7)⟩ :=
  oneStep109 big (u:=(some (0,-6))) (F:=[(-3,-7),(-1,-8),(-3,-8)]) (by decide)
    ⟨routeNode109_109 big, routeNode109_110 big, routeNode109_108 big, True.intro⟩

theorem routeNode109_246 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-3),(-2,-6)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_247 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-3),(-2,-4)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_248 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-3),(-1,-7)⟩ :=
  oneStep109 big (u:=(some (0,-5))) (F:=[(-1,-8),(-2,-6),(-2,-8)]) (by decide)
    ⟨routeNode109_115 big, routeNode109_114 big, routeNode109_113 big, True.intro⟩

theorem routeNode109_249 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-3),(-1,-6)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_250 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-3),(-1,-5)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_251 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-2),(-4,-5)⟩ :=
  oneStep109 big (u:=(some (-2,-4))) (F:=[(-5,-5),(-3,-6),(-5,-6)]) (by decide)
    ⟨routeNode109_55 big, routeNode109_59 big, routeNode109_54 big, True.intro⟩

theorem routeNode109_252 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-2),(-4,-4)⟩ :=
  oneStep109 big (u:=(some (-3,-2))) (F:=[(-4,-5),(-5,-3),(-5,-5)]) (by decide)
    ⟨routeNode109_34 big, routeNode109_33 big, routeNode109_32 big, True.intro⟩

theorem routeNode109_253 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-2),(-4,-3)⟩ :=
  oneStep109 big (u:=(some (-2,-2))) (F:=[(-5,-3),(-3,-4),(-5,-4)]) (by decide)
    ⟨routeNode109_67 big, routeNode109_71 big, routeNode109_66 big, True.intro⟩

theorem routeNode109_254 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-2),(-3,-6)⟩ :=
  oneStep109 big (u:=(some (-2,-4))) (F:=[(-3,-7),(-4,-5),(-4,-7)]) (by decide)
    ⟨routeNode109_58 big, routeNode109_57 big, routeNode109_56 big, True.intro⟩

theorem routeNode109_255 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-2),(-3,-4)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_256 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-2),(-3,-3)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_257 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-2),(-2,-6)⟩ :=
  oneStep109 big (u:=(some (0,-5))) (F:=[(-3,-6),(-1,-7),(-3,-7)]) (by decide)
    ⟨routeNode109_112 big, routeNode109_116 big, routeNode109_111 big, True.intro⟩

theorem routeNode109_258 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-2),(-2,-5)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_259 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-2),(-2,-3)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_260 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-2),(-1,-6)⟩ :=
  oneStep109 big (u:=(some (0,-4))) (F:=[(-1,-7),(-2,-5),(-2,-7)]) (by decide)
    ⟨routeNode109_121 big, routeNode109_120 big, routeNode109_119 big, True.intro⟩

theorem routeNode109_261 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-2),(-1,-5)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_262 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-2),(-1,-4)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_263 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-1),(-4,-4)⟩ :=
  oneStep109 big (u:=(some (-2,-3))) (F:=[(-5,-4),(-3,-5),(-5,-5)]) (by decide)
    ⟨routeNode109_61 big, routeNode109_65 big, routeNode109_60 big, True.intro⟩

theorem routeNode109_264 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-1),(-4,-3)⟩ :=
  oneStep109 big (u:=(some (-3,-1))) (F:=[(-4,-4),(-5,-2),(-5,-4)]) (by decide)
    ⟨routeNode109_40 big, routeNode109_39 big, routeNode109_38 big, True.intro⟩

theorem routeNode109_265 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-1),(-4,-2)⟩ :=
  oneStep109 big (u:=(some (-2,-1))) (F:=[(-5,-2),(-3,-3),(-5,-3)]) (by decide)
    ⟨routeNode109_73 big, routeNode109_77 big, routeNode109_72 big, True.intro⟩

theorem routeNode109_266 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-1),(-3,-3)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_267 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-1),(-3,-2)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_268 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-1),(-2,-4)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_269 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-1),(-2,-2)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_270 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,-1),(-1,-4)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_271 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,0),(-4,-3)⟩ :=
  oneStep109 big (u:=(some (-2,-2))) (F:=[(-5,-3),(-3,-4),(-5,-4)]) (by decide)
    ⟨routeNode109_67 big, routeNode109_71 big, routeNode109_66 big, True.intro⟩

theorem routeNode109_272 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,0),(-4,-2)⟩ :=
  oneStep109 big (u:=(some (-3,0))) (F:=[(-4,-3),(-5,-1),(-5,-3)]) (by decide)
    ⟨routeNode109_46 big, routeNode109_45 big, routeNode109_44 big, True.intro⟩

theorem routeNode109_273 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,0),(-4,-1)⟩ :=
  oneStep109 big (u:=(some (-2,0))) (F:=[(-5,-1),(-3,-2),(-5,-2)]) (by decide)
    ⟨routeNode109_79 big, routeNode109_80 big, routeNode109_78 big, True.intro⟩

theorem routeNode109_274 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,0),(-3,-2)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_275 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,0),(-3,-1)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_276 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,0),(-2,-3)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_277 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,0),(-2,-1)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_278 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,0),(-1,-3)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_279 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(0,0),(-1,-2)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_280 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(1,-2),(-3,-5)⟩ :=
  oneStep109 big (u:=(some (-1,-4))) (F:=[(-4,-5),(-2,-6),(-4,-6)]) (by decide)
    ⟨routeNode109_88 big, routeNode109_92 big, routeNode109_87 big, True.intro⟩

theorem routeNode109_281 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(1,-2),(-3,-4)⟩ :=
  oneStep109 big (u:=(some (-2,-2))) (F:=[(-3,-5),(-4,-3),(-4,-5)]) (by decide)
    ⟨routeNode109_70 big, routeNode109_69 big, routeNode109_68 big, True.intro⟩

theorem routeNode109_282 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(1,-2),(-3,-3)⟩ :=
  oneStep109 big (u:=(some (-1,-2))) (F:=[(-4,-3),(-2,-4),(-4,-4)]) (by decide)
    ⟨routeNode109_100 big, routeNode109_104 big, routeNode109_99 big, True.intro⟩

theorem routeNode109_283 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(1,-2),(-2,-6)⟩ :=
  oneStep109 big (u:=(some (-1,-4))) (F:=[(-2,-7),(-3,-5),(-3,-7)]) (by decide)
    ⟨routeNode109_91 big, routeNode109_90 big, routeNode109_89 big, True.intro⟩

theorem routeNode109_284 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(1,-2),(-2,-4)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_285 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(1,-2),(-2,-3)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_286 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(1,-2),(-1,-6)⟩ :=
  oneStep109 big (u:=(some (1,-5))) (F:=[(-2,-6),(0,-7),(-2,-7)]) (by decide)
    ⟨routeNode109_127 big, routeNode109_128 big, routeNode109_126 big, True.intro⟩

theorem routeNode109_287 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(1,-2),(-1,-5)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_288 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(1,-2),(-1,-3)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_289 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(1,-2),(0,-6)⟩ :=
  oneStep109 big (u:=(some (1,-4))) (F:=[(0,-7),(-1,-5),(-1,-7)]) (by decide)
    ⟨routeNode109_133 big, routeNode109_132 big, routeNode109_131 big, True.intro⟩

theorem routeNode109_290 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(1,-2),(0,-5)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_291 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(1,-2),(0,-4)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_292 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(1,-1),(-3,-4)⟩ :=
  oneStep109 big (u:=(some (-1,-3))) (F:=[(-4,-4),(-2,-5),(-4,-5)]) (by decide)
    ⟨routeNode109_94 big, routeNode109_98 big, routeNode109_93 big, True.intro⟩

theorem routeNode109_293 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(1,-1),(-3,-3)⟩ :=
  oneStep109 big (u:=(some (-2,-1))) (F:=[(-3,-4),(-4,-2),(-4,-4)]) (by decide)
    ⟨routeNode109_76 big, routeNode109_75 big, routeNode109_74 big, True.intro⟩

theorem routeNode109_294 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(1,-1),(-3,-2)⟩ :=
  oneStep109 big (u:=(some (-1,-1))) (F:=[(-4,-2),(-2,-3),(-4,-3)]) (by decide)
    ⟨routeNode109_106 big, routeNode109_107 big, routeNode109_105 big, True.intro⟩

theorem routeNode109_295 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(1,-1),(-2,-5)⟩ :=
  oneStep109 big (u:=(some (-1,-3))) (F:=[(-2,-6),(-3,-4),(-3,-6)]) (by decide)
    ⟨routeNode109_97 big, routeNode109_96 big, routeNode109_95 big, True.intro⟩

theorem routeNode109_296 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(1,-1),(-2,-3)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_297 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(1,-1),(-2,-2)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_298 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(1,-1),(-1,-5)⟩ :=
  oneStep109 big (u:=(some (1,-4))) (F:=[(-2,-5),(0,-6),(-2,-6)]) (by decide)
    ⟨routeNode109_130 big, routeNode109_134 big, routeNode109_129 big, True.intro⟩

theorem routeNode109_299 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(1,-1),(-1,-4)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_300 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(1,-1),(-1,-2)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_301 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(1,-1),(0,-5)⟩ :=
  oneStep109 big (u:=(some (1,-3))) (F:=[(0,-6),(-1,-4),(-1,-6)]) (by decide)
    ⟨routeNode109_137 big, routeNode109_136 big, routeNode109_135 big, True.intro⟩

theorem routeNode109_302 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(1,-1),(0,-4)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_303 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(1,-1),(0,-3)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_304 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-5),(-2,-7)⟩ :=
  oneStep109 big (u:=(some (-1,-5))) (F:=[(-2,-8),(-3,-6),(-3,-8)]) (by decide)
    ⟨routeNode109_86 big, routeNode109_85 big, routeNode109_84 big, True.intro⟩

theorem routeNode109_305 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-5),(-2,-6)⟩ :=
  oneStep109 big (u:=(some (0,-5))) (F:=[(-3,-6),(-1,-7),(-3,-7)]) (by decide)
    ⟨routeNode109_112 big, routeNode109_116 big, routeNode109_111 big, True.intro⟩

theorem routeNode109_306 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-5),(-1,-7)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_307 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-5),(-1,-6)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_308 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-5),(0,-6)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_309 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-5),(1,-7)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_310 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-4),(-2,-7)⟩ :=
  oneStep109 big (u:=(some (0,-6))) (F:=[(-3,-7),(-1,-8),(-3,-8)]) (by decide)
    ⟨routeNode109_109 big, routeNode109_110 big, routeNode109_108 big, True.intro⟩

theorem routeNode109_311 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-4),(-2,-6)⟩ :=
  oneStep109 big (u:=(some (-1,-4))) (F:=[(-2,-7),(-3,-5),(-3,-7)]) (by decide)
    ⟨routeNode109_91 big, routeNode109_90 big, routeNode109_89 big, True.intro⟩

theorem routeNode109_312 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-4),(-2,-5)⟩ :=
  oneStep109 big (u:=(some (0,-4))) (F:=[(-3,-5),(-1,-6),(-3,-6)]) (by decide)
    ⟨routeNode109_118 big, routeNode109_122 big, routeNode109_117 big, True.intro⟩

theorem routeNode109_313 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-4),(-1,-6)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_314 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-4),(-1,-5)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_315 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-4),(0,-7)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_316 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-4),(0,-5)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_317 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-4),(1,-7)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_318 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-4),(1,-6)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_319 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-3),(-2,-6)⟩ :=
  oneStep109 big (u:=(some (0,-5))) (F:=[(-3,-6),(-1,-7),(-3,-7)]) (by decide)
    ⟨routeNode109_112 big, routeNode109_116 big, routeNode109_111 big, True.intro⟩

theorem routeNode109_320 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-3),(-2,-5)⟩ :=
  oneStep109 big (u:=(some (-1,-3))) (F:=[(-2,-6),(-3,-4),(-3,-6)]) (by decide)
    ⟨routeNode109_97 big, routeNode109_96 big, routeNode109_95 big, True.intro⟩

theorem routeNode109_321 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-3),(-2,-4)⟩ :=
  oneStep109 big (u:=(some (0,-3))) (F:=[(-3,-4),(-1,-5),(-3,-5)]) (by decide)
    ⟨routeNode109_124 big, routeNode109_125 big, routeNode109_123 big, True.intro⟩

theorem routeNode109_322 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-3),(-1,-7)⟩ :=
  oneStep109 big (u:=(some (0,-5))) (F:=[(-1,-8),(-2,-6),(-2,-8)]) (by decide)
    ⟨routeNode109_115 big, routeNode109_114 big, routeNode109_113 big, True.intro⟩

theorem routeNode109_323 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-3),(-1,-5)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_324 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-3),(-1,-4)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_325 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-3),(0,-7)⟩ :=
  oneStep109 big (u:=(some (2,-6))) (F:=[(-1,-7),(1,-8),(-1,-8)]) (by decide)
    ⟨routeNode109_142 big, routeNode109_143 big, routeNode109_141 big, True.intro⟩

theorem routeNode109_326 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-3),(0,-6)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_327 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-3),(0,-4)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_328 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-3),(1,-7)⟩ :=
  oneStep109 big (u:=(some (2,-5))) (F:=[(1,-8),(0,-6),(0,-8)]) (by decide)
    ⟨routeNode109_146 big, routeNode109_145 big, routeNode109_144 big, True.intro⟩

theorem routeNode109_329 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-3),(1,-6)⟩ :=
  dockWin109 big (m:=true) (by decide)

theorem routeNode109_330 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-3),(1,-5)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_331 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-2),(-1,-4)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_332 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-2),(-1,-3)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_333 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(2,-2),(1,-4)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_334 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(4,-3),(0,-5)⟩ :=
  oneStep109 big (u:=(some (1,-3))) (F:=[(0,-6),(-1,-4),(-1,-6)]) (by decide)
    ⟨routeNode109_137 big, routeNode109_136 big, routeNode109_135 big, True.intro⟩

theorem routeNode109_335 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(4,-3),(0,-4)⟩ :=
  oneStep109 big (u:=(some (2,-3))) (F:=[(-1,-4),(1,-5),(-1,-5)]) (by decide)
    ⟨routeNode109_151 big, routeNode109_152 big, routeNode109_150 big, True.intro⟩

theorem routeNode109_336 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(4,-3),(1,-5)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_337 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(4,-3),(2,-4)⟩ :=
  oneStep109 big (u:=none) (F:=[(1,-4),(3,-5),(1,-5)]) (by decide)
    ⟨routeNode109_160 big, routeNode109_161 big, routeNode109_159 big, True.intro⟩

theorem routeNode109_338 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(4,-2),(0,-5)⟩ :=
  oneStep109 big (u:=(some (2,-4))) (F:=[(-1,-5),(1,-6),(-1,-6)]) (by decide)
    ⟨routeNode109_148 big, routeNode109_149 big, routeNode109_147 big, True.intro⟩

theorem routeNode109_339 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(4,-2),(0,-4)⟩ :=
  oneStep109 big (u:=(some (1,-2))) (F:=[(0,-5),(-1,-3),(-1,-5)]) (by decide)
    ⟨routeNode109_140 big, routeNode109_139 big, routeNode109_138 big, True.intro⟩

theorem routeNode109_340 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(4,-2),(0,-3)⟩ :=
  oneStep109 big (u:=(some (2,-2))) (F:=[(-1,-3),(1,-4),(-1,-4)]) (by decide)
    ⟨routeNode109_154 big, routeNode109_155 big, routeNode109_153 big, True.intro⟩

theorem routeNode109_341 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(4,-2),(1,-4)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_342 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(4,-2),(1,-3)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_343 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(4,-2),(2,-5)⟩ :=
  oneStep109 big (u:=(some (4,-4))) (F:=[(1,-5),(3,-6),(1,-6)]) (by decide)
    ⟨routeNode109_157 big, routeNode109_158 big, routeNode109_156 big, True.intro⟩

theorem routeNode109_344 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,11,(4,-2),(2,-3)⟩ :=
  oneStep109 big (u:=none) (F:=[(1,-3),(3,-4),(1,-4)]) (by decide)
    ⟨routeNode109_163 big, routeNode109_164 big, routeNode109_162 big, True.intro⟩

theorem routeNode109_345 {t : ℕ} (big : 16≤t) : Goal109 t ⟨5,11,(2,-1),(-1,-3)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_346 {t : ℕ} (big : 16≤t) : Goal109 t ⟨5,11,(2,-1),(-1,-2)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_347 {t : ℕ} (big : 16≤t) : Goal109 t ⟨5,11,(2,-1),(1,-3)⟩ :=
  dockWin109 big (m:=false) (by decide)

#print axioms routeNode109_347
end OMA.S_oeis_a225551.SolUpper109
