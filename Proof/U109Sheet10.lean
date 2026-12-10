import U109Certificate
import U109Sheet11
namespace OMA.S_oeis_a225551.SolUpper109
open KnightRun Shared SolLower45 SolUpper98
set_option maxHeartbeats 13000000
set_option maxRecDepth 7500

theorem routeNode109_348 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(-2,-1),(-4,-4)⟩ :=
  oneStep109 big (u:=none) (F:=[(-3,-4),(-4,-5),(-3,-3),(-3,-5),(-5,-3),(-5,-5)]) (by decide)
    ⟨routeNode109_184 big, routeNode109_180 big, routeNode109_185 big, routeNode109_183 big, routeNode109_178 big, routeNode109_177 big, True.intro⟩

theorem routeNode109_349 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(-2,-1),(-4,-2)⟩ :=
  oneStep109 big (u:=none) (F:=[(-5,-2),(-3,-3),(-5,-3)]) (by decide)
    ⟨routeNode109_179 big, routeNode109_185 big, routeNode109_178 big, True.intro⟩

theorem routeNode109_350 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(-2,-1),(-3,-4)⟩ :=
  oneStep109 big (u:=none) (F:=[(-4,-4),(-3,-3),(-3,-5),(-4,-5)]) (by decide)
    ⟨routeNode109_181 big, routeNode109_185 big, routeNode109_183 big, routeNode109_180 big, True.intro⟩

theorem routeNode109_351 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(-2,0),(-4,-3)⟩ :=
  oneStep109 big (u:=none) (F:=[(-3,-3),(-4,-4),(-3,-2),(-3,-4),(-5,-2),(-5,-4)]) (by decide)
    ⟨routeNode109_193 big, routeNode109_189 big, routeNode109_194 big, routeNode109_192 big, routeNode109_187 big, routeNode109_186 big, True.intro⟩

theorem routeNode109_352 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(-2,0),(-4,-1)⟩ :=
  oneStep109 big (u:=none) (F:=[(-5,-1),(-3,-2),(-5,-2)]) (by decide)
    ⟨routeNode109_188 big, routeNode109_194 big, routeNode109_187 big, True.intro⟩

theorem routeNode109_353 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(-2,0),(-3,-3)⟩ :=
  oneStep109 big (u:=none) (F:=[(-4,-3),(-3,-2),(-3,-4),(-4,-4)]) (by decide)
    ⟨routeNode109_190 big, routeNode109_194 big, routeNode109_192 big, routeNode109_189 big, True.intro⟩

theorem routeNode109_354 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(-1,-4),(-4,-6)⟩ :=
  oneStep109 big (u:=none) (F:=[(-5,-6),(-4,-5),(-3,-5),(-3,-7),(-5,-5),(-5,-7)]) (by decide)
    ⟨routeNode109_196 big, routeNode109_199 big, routeNode109_201 big, routeNode109_200 big, routeNode109_197 big, routeNode109_195 big, True.intro⟩

theorem routeNode109_355 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(-1,-4),(-4,-5)⟩ :=
  oneStep109 big (u:=none) (F:=[(-3,-5),(-5,-5),(-4,-6),(-5,-6)]) (by decide)
    ⟨routeNode109_201 big, routeNode109_197 big, routeNode109_198 big, routeNode109_196 big, True.intro⟩

theorem routeNode109_356 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(-1,-4),(-2,-6)⟩ :=
  oneStep109 big (u:=none) (F:=[(-2,-7),(-3,-5),(-3,-7)]) (by decide)
    ⟨routeNode109_202 big, routeNode109_201 big, routeNode109_200 big, True.intro⟩

theorem routeNode109_357 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(-1,-3),(-3,-6)⟩ :=
  oneStep109 big (u:=none) (F:=[(-2,-6),(-3,-7),(-2,-5),(-2,-7),(-4,-5),(-4,-7)]) (by decide)
    ⟨routeNode109_213 big, routeNode109_209 big, routeNode109_214 big, routeNode109_212 big, routeNode109_207 big, routeNode109_206 big, True.intro⟩

theorem routeNode109_358 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(-1,-3),(-3,-4)⟩ :=
  oneStep109 big (u:=none) (F:=[(-4,-4),(-2,-5),(-4,-5)]) (by decide)
    ⟨routeNode109_208 big, routeNode109_214 big, routeNode109_207 big, True.intro⟩

theorem routeNode109_359 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(-1,-3),(-2,-6)⟩ :=
  oneStep109 big (u:=none) (F:=[(-3,-6),(-2,-5),(-2,-7),(-3,-7)]) (by decide)
    ⟨routeNode109_210 big, routeNode109_214 big, routeNode109_212 big, routeNode109_209 big, True.intro⟩

theorem routeNode109_360 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(-1,-1),(-4,-3)⟩ :=
  oneStep109 big (u:=none) (F:=[(-5,-3),(-4,-2),(-3,-2),(-3,-4),(-5,-2),(-5,-4)]) (by decide)
    ⟨routeNode109_216 big, routeNode109_220 big, routeNode109_223 big, routeNode109_222 big, routeNode109_217 big, routeNode109_215 big, True.intro⟩

theorem routeNode109_361 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(-1,-1),(-4,-2)⟩ :=
  oneStep109 big (u:=none) (F:=[(-3,-2),(-5,-2),(-4,-3),(-5,-3)]) (by decide)
    ⟨routeNode109_223 big, routeNode109_217 big, routeNode109_219 big, routeNode109_216 big, True.intro⟩

theorem routeNode109_362 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(-1,-1),(-3,-4)⟩ :=
  oneStep109 big (u:=none) (F:=[(-2,-4),(-3,-5),(-2,-3),(-2,-5),(-4,-3),(-4,-5)]) (by decide)
    ⟨routeNode109_225 big, routeNode109_221 big, routeNode109_226 big, routeNode109_224 big, routeNode109_219 big, routeNode109_218 big, True.intro⟩

theorem routeNode109_363 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(-1,-1),(-3,-2)⟩ :=
  oneStep109 big (u:=none) (F:=[(-4,-2),(-2,-3),(-4,-3)]) (by decide)
    ⟨routeNode109_220 big, routeNode109_226 big, routeNode109_219 big, True.intro⟩

theorem routeNode109_364 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(-1,-1),(-2,-4)⟩ :=
  oneStep109 big (u:=none) (F:=[(-3,-4),(-2,-3),(-2,-5),(-3,-5)]) (by decide)
    ⟨routeNode109_222 big, routeNode109_226 big, routeNode109_224 big, routeNode109_221 big, True.intro⟩

theorem routeNode109_365 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(-1,-1),(-2,-3)⟩ :=
  oneStep109 big (u:=none) (F:=[(-2,-4),(-3,-2),(-3,-4)]) (by decide)
    ⟨routeNode109_225 big, routeNode109_223 big, routeNode109_222 big, True.intro⟩

theorem routeNode109_366 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(-1,0),(-4,-2)⟩ :=
  oneStep109 big (u:=none) (F:=[(-5,-2),(-4,-1),(-3,-1),(-3,-3),(-5,-1),(-5,-3)]) (by decide)
    ⟨routeNode109_228 big, routeNode109_232 big, routeNode109_235 big, routeNode109_234 big, routeNode109_229 big, routeNode109_227 big, True.intro⟩

theorem routeNode109_367 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(-1,0),(-4,-1)⟩ :=
  oneStep109 big (u:=none) (F:=[(-3,-1),(-5,-1),(-4,-2),(-5,-2)]) (by decide)
    ⟨routeNode109_235 big, routeNode109_229 big, routeNode109_231 big, routeNode109_228 big, True.intro⟩

theorem routeNode109_368 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(-1,0),(-3,-3)⟩ :=
  oneStep109 big (u:=none) (F:=[(-2,-3),(-3,-4),(-2,-2),(-2,-4),(-4,-2),(-4,-4)]) (by decide)
    ⟨routeNode109_237 big, routeNode109_233 big, routeNode109_238 big, routeNode109_236 big, routeNode109_231 big, routeNode109_230 big, True.intro⟩

theorem routeNode109_369 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(-1,0),(-3,-1)⟩ :=
  oneStep109 big (u:=none) (F:=[(-4,-1),(-2,-2),(-4,-2)]) (by decide)
    ⟨routeNode109_232 big, routeNode109_238 big, routeNode109_231 big, True.intro⟩

theorem routeNode109_370 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(-1,0),(-2,-3)⟩ :=
  oneStep109 big (u:=none) (F:=[(-3,-3),(-2,-2),(-2,-4),(-3,-4)]) (by decide)
    ⟨routeNode109_234 big, routeNode109_238 big, routeNode109_236 big, routeNode109_233 big, True.intro⟩

theorem routeNode109_371 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(-1,0),(-2,-2)⟩ :=
  oneStep109 big (u:=none) (F:=[(-2,-3),(-3,-1),(-3,-3)]) (by decide)
    ⟨routeNode109_237 big, routeNode109_235 big, routeNode109_234 big, True.intro⟩

theorem routeNode109_372 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(0,-3),(-3,-5)⟩ :=
  oneStep109 big (u:=none) (F:=[(-4,-5),(-3,-4),(-2,-4),(-2,-6),(-4,-4),(-4,-6)]) (by decide)
    ⟨routeNode109_240 big, routeNode109_244 big, routeNode109_247 big, routeNode109_246 big, routeNode109_241 big, routeNode109_239 big, True.intro⟩

theorem routeNode109_373 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(0,-3),(-3,-4)⟩ :=
  oneStep109 big (u:=none) (F:=[(-2,-4),(-4,-4),(-3,-5),(-4,-5)]) (by decide)
    ⟨routeNode109_247 big, routeNode109_241 big, routeNode109_243 big, routeNode109_240 big, True.intro⟩

theorem routeNode109_374 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(0,-3),(-2,-6)⟩ :=
  oneStep109 big (u:=none) (F:=[(-1,-6),(-2,-7),(-1,-5),(-1,-7),(-3,-5),(-3,-7)]) (by decide)
    ⟨routeNode109_249 big, routeNode109_245 big, routeNode109_250 big, routeNode109_248 big, routeNode109_243 big, routeNode109_242 big, True.intro⟩

theorem routeNode109_375 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(0,-3),(-2,-4)⟩ :=
  oneStep109 big (u:=none) (F:=[(-3,-4),(-1,-5),(-3,-5)]) (by decide)
    ⟨routeNode109_244 big, routeNode109_250 big, routeNode109_243 big, True.intro⟩

theorem routeNode109_376 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(0,-3),(-1,-6)⟩ :=
  oneStep109 big (u:=none) (F:=[(-2,-6),(-1,-5),(-1,-7),(-2,-7)]) (by decide)
    ⟨routeNode109_246 big, routeNode109_250 big, routeNode109_248 big, routeNode109_245 big, True.intro⟩

theorem routeNode109_377 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(0,-3),(-1,-5)⟩ :=
  oneStep109 big (u:=none) (F:=[(-1,-6),(-2,-4),(-2,-6)]) (by decide)
    ⟨routeNode109_249 big, routeNode109_247 big, routeNode109_246 big, True.intro⟩

theorem routeNode109_378 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(0,-2),(-3,-4)⟩ :=
  oneStep109 big (u:=none) (F:=[(-4,-4),(-3,-3),(-2,-3),(-2,-5),(-4,-3),(-4,-5)]) (by decide)
    ⟨routeNode109_252 big, routeNode109_256 big, routeNode109_259 big, routeNode109_258 big, routeNode109_253 big, routeNode109_251 big, True.intro⟩

theorem routeNode109_379 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(0,-2),(-3,-3)⟩ :=
  oneStep109 big (u:=none) (F:=[(-2,-3),(-4,-3),(-3,-4),(-4,-4)]) (by decide)
    ⟨routeNode109_259 big, routeNode109_253 big, routeNode109_255 big, routeNode109_252 big, True.intro⟩

theorem routeNode109_380 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(0,-2),(-2,-5)⟩ :=
  oneStep109 big (u:=none) (F:=[(-1,-5),(-2,-6),(-1,-4),(-1,-6),(-3,-4),(-3,-6)]) (by decide)
    ⟨routeNode109_261 big, routeNode109_257 big, routeNode109_262 big, routeNode109_260 big, routeNode109_255 big, routeNode109_254 big, True.intro⟩

theorem routeNode109_381 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(0,-2),(-2,-3)⟩ :=
  oneStep109 big (u:=none) (F:=[(-3,-3),(-1,-4),(-3,-4)]) (by decide)
    ⟨routeNode109_256 big, routeNode109_262 big, routeNode109_255 big, True.intro⟩

theorem routeNode109_382 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(0,-2),(-1,-5)⟩ :=
  oneStep109 big (u:=none) (F:=[(-2,-5),(-1,-4),(-1,-6),(-2,-6)]) (by decide)
    ⟨routeNode109_258 big, routeNode109_262 big, routeNode109_260 big, routeNode109_257 big, True.intro⟩

theorem routeNode109_383 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(0,-2),(-1,-4)⟩ :=
  oneStep109 big (u:=none) (F:=[(-1,-5),(-2,-3),(-2,-5)]) (by decide)
    ⟨routeNode109_261 big, routeNode109_259 big, routeNode109_258 big, True.intro⟩

theorem routeNode109_384 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(0,-1),(-3,-3)⟩ :=
  oneStep109 big (u:=none) (F:=[(-4,-3),(-3,-2),(-2,-2),(-2,-4),(-4,-2),(-4,-4)]) (by decide)
    ⟨routeNode109_264 big, routeNode109_267 big, routeNode109_269 big, routeNode109_268 big, routeNode109_265 big, routeNode109_263 big, True.intro⟩

theorem routeNode109_385 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(0,-1),(-3,-2)⟩ :=
  oneStep109 big (u:=none) (F:=[(-2,-2),(-4,-2),(-3,-3),(-4,-3)]) (by decide)
    ⟨routeNode109_269 big, routeNode109_265 big, routeNode109_266 big, routeNode109_264 big, True.intro⟩

theorem routeNode109_386 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(0,-1),(-1,-3)⟩ :=
  oneStep109 big (u:=none) (F:=[(-1,-4),(-2,-2),(-2,-4)]) (by decide)
    ⟨routeNode109_270 big, routeNode109_269 big, routeNode109_268 big, True.intro⟩

theorem routeNode109_387 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(0,0),(-3,-2)⟩ :=
  oneStep109 big (u:=none) (F:=[(-4,-2),(-3,-1),(-2,-1),(-2,-3),(-4,-1),(-4,-3)]) (by decide)
    ⟨routeNode109_272 big, routeNode109_275 big, routeNode109_277 big, routeNode109_276 big, routeNode109_273 big, routeNode109_271 big, True.intro⟩

theorem routeNode109_388 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(0,0),(-3,-1)⟩ :=
  oneStep109 big (u:=none) (F:=[(-2,-1),(-4,-1),(-3,-2),(-4,-2)]) (by decide)
    ⟨routeNode109_277 big, routeNode109_273 big, routeNode109_274 big, routeNode109_272 big, True.intro⟩

theorem routeNode109_389 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(0,0),(-1,-2)⟩ :=
  oneStep109 big (u:=none) (F:=[(-1,-3),(-2,-1),(-2,-3)]) (by decide)
    ⟨routeNode109_278 big, routeNode109_277 big, routeNode109_276 big, True.intro⟩

theorem routeNode109_390 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(1,-2),(-2,-4)⟩ :=
  oneStep109 big (u:=none) (F:=[(-3,-4),(-2,-3),(-1,-3),(-1,-5),(-3,-3),(-3,-5)]) (by decide)
    ⟨routeNode109_281 big, routeNode109_285 big, routeNode109_288 big, routeNode109_287 big, routeNode109_282 big, routeNode109_280 big, True.intro⟩

theorem routeNode109_391 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(1,-2),(-2,-3)⟩ :=
  oneStep109 big (u:=none) (F:=[(-1,-3),(-3,-3),(-2,-4),(-3,-4)]) (by decide)
    ⟨routeNode109_288 big, routeNode109_282 big, routeNode109_284 big, routeNode109_281 big, True.intro⟩

theorem routeNode109_392 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(1,-2),(-1,-5)⟩ :=
  oneStep109 big (u:=none) (F:=[(0,-5),(-1,-6),(0,-4),(0,-6),(-2,-4),(-2,-6)]) (by decide)
    ⟨routeNode109_290 big, routeNode109_286 big, routeNode109_291 big, routeNode109_289 big, routeNode109_284 big, routeNode109_283 big, True.intro⟩

theorem routeNode109_393 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(1,-2),(-1,-3)⟩ :=
  oneStep109 big (u:=none) (F:=[(-2,-3),(0,-4),(-2,-4)]) (by decide)
    ⟨routeNode109_285 big, routeNode109_291 big, routeNode109_284 big, True.intro⟩

theorem routeNode109_394 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(1,-2),(0,-5)⟩ :=
  oneStep109 big (u:=none) (F:=[(-1,-5),(0,-4),(0,-6),(-1,-6)]) (by decide)
    ⟨routeNode109_287 big, routeNode109_291 big, routeNode109_289 big, routeNode109_286 big, True.intro⟩

theorem routeNode109_395 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(1,-2),(0,-4)⟩ :=
  oneStep109 big (u:=none) (F:=[(0,-5),(-1,-3),(-1,-5)]) (by decide)
    ⟨routeNode109_290 big, routeNode109_288 big, routeNode109_287 big, True.intro⟩

theorem routeNode109_396 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(1,-1),(-2,-3)⟩ :=
  oneStep109 big (u:=none) (F:=[(-3,-3),(-2,-2),(-1,-2),(-1,-4),(-3,-2),(-3,-4)]) (by decide)
    ⟨routeNode109_293 big, routeNode109_297 big, routeNode109_300 big, routeNode109_299 big, routeNode109_294 big, routeNode109_292 big, True.intro⟩

theorem routeNode109_397 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(1,-1),(-2,-2)⟩ :=
  oneStep109 big (u:=none) (F:=[(-1,-2),(-3,-2),(-2,-3),(-3,-3)]) (by decide)
    ⟨routeNode109_300 big, routeNode109_294 big, routeNode109_296 big, routeNode109_293 big, True.intro⟩

theorem routeNode109_398 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(1,-1),(-1,-4)⟩ :=
  oneStep109 big (u:=none) (F:=[(0,-4),(-1,-5),(0,-3),(0,-5),(-2,-3),(-2,-5)]) (by decide)
    ⟨routeNode109_302 big, routeNode109_298 big, routeNode109_303 big, routeNode109_301 big, routeNode109_296 big, routeNode109_295 big, True.intro⟩

theorem routeNode109_399 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(1,-1),(-1,-2)⟩ :=
  oneStep109 big (u:=none) (F:=[(-2,-2),(0,-3),(-2,-3)]) (by decide)
    ⟨routeNode109_297 big, routeNode109_303 big, routeNode109_296 big, True.intro⟩

theorem routeNode109_400 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(1,-1),(0,-4)⟩ :=
  oneStep109 big (u:=none) (F:=[(-1,-4),(0,-3),(0,-5),(-1,-5)]) (by decide)
    ⟨routeNode109_299 big, routeNode109_303 big, routeNode109_301 big, routeNode109_298 big, True.intro⟩

theorem routeNode109_401 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(1,-1),(0,-3)⟩ :=
  oneStep109 big (u:=none) (F:=[(0,-4),(-1,-2),(-1,-4)]) (by decide)
    ⟨routeNode109_302 big, routeNode109_300 big, routeNode109_299 big, True.intro⟩

theorem routeNode109_402 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(2,-4),(-1,-6)⟩ :=
  oneStep109 big (u:=none) (F:=[(-2,-6),(-1,-5),(0,-5),(0,-7),(-2,-5),(-2,-7)]) (by decide)
    ⟨routeNode109_311 big, routeNode109_314 big, routeNode109_316 big, routeNode109_315 big, routeNode109_312 big, routeNode109_310 big, True.intro⟩

theorem routeNode109_403 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(2,-4),(-1,-5)⟩ :=
  oneStep109 big (u:=none) (F:=[(0,-5),(-2,-5),(-1,-6),(-2,-6)]) (by decide)
    ⟨routeNode109_316 big, routeNode109_312 big, routeNode109_313 big, routeNode109_311 big, True.intro⟩

theorem routeNode109_404 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(2,-4),(1,-6)⟩ :=
  oneStep109 big (u:=none) (F:=[(1,-7),(0,-5),(0,-7)]) (by decide)
    ⟨routeNode109_317 big, routeNode109_316 big, routeNode109_315 big, True.intro⟩

theorem routeNode109_405 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(2,-3),(-1,-5)⟩ :=
  oneStep109 big (u:=none) (F:=[(-2,-5),(-1,-4),(0,-4),(0,-6),(-2,-4),(-2,-6)]) (by decide)
    ⟨routeNode109_320 big, routeNode109_324 big, routeNode109_327 big, routeNode109_326 big, routeNode109_321 big, routeNode109_319 big, True.intro⟩

theorem routeNode109_406 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(2,-3),(-1,-4)⟩ :=
  oneStep109 big (u:=none) (F:=[(0,-4),(-2,-4),(-1,-5),(-2,-5)]) (by decide)
    ⟨routeNode109_327 big, routeNode109_321 big, routeNode109_323 big, routeNode109_320 big, True.intro⟩

theorem routeNode109_407 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(2,-3),(0,-6)⟩ :=
  oneStep109 big (u:=none) (F:=[(1,-6),(0,-7),(1,-5),(1,-7),(-1,-5),(-1,-7)]) (by decide)
    ⟨routeNode109_329 big, routeNode109_325 big, routeNode109_330 big, routeNode109_328 big, routeNode109_323 big, routeNode109_322 big, True.intro⟩

theorem routeNode109_408 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(2,-3),(0,-4)⟩ :=
  oneStep109 big (u:=none) (F:=[(-1,-4),(1,-5),(-1,-5)]) (by decide)
    ⟨routeNode109_324 big, routeNode109_330 big, routeNode109_323 big, True.intro⟩

theorem routeNode109_409 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(2,-3),(1,-6)⟩ :=
  oneStep109 big (u:=none) (F:=[(0,-6),(1,-5),(1,-7),(0,-7)]) (by decide)
    ⟨routeNode109_326 big, routeNode109_330 big, routeNode109_328 big, routeNode109_325 big, True.intro⟩

theorem routeNode109_410 {t : ℕ} (big : 16≤t) : Goal109 t ⟨3,10,(2,-3),(1,-5)⟩ :=
  oneStep109 big (u:=none) (F:=[(1,-6),(0,-4),(0,-6)]) (by decide)
    ⟨routeNode109_329 big, routeNode109_327 big, routeNode109_326 big, True.intro⟩

theorem routeNode109_411 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,-1),(-4,-5)⟩ :=
  oneStep109 big (u:=(some (-1,-4))) (F:=[(-3,-5),(-5,-5),(-4,-6),(-5,-6)]) (by decide)
    ⟨routeNode109_201 big, routeNode109_197 big, routeNode109_198 big, routeNode109_196 big, True.intro⟩

theorem routeNode109_412 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,-1),(-4,-4)⟩ :=
  oneStep109 big (u:=(some (-3,-1))) (F:=[(-5,-4),(-4,-3),(-4,-5),(-5,-5)]) (by decide)
    ⟨routeNode109_166 big, routeNode109_170 big, routeNode109_168 big, routeNode109_165 big, True.intro⟩

theorem routeNode109_413 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,-1),(-4,-3)⟩ :=
  oneStep109 big (u:=(some (-3,-1))) (F:=[(-4,-4),(-5,-2),(-5,-4)]) (by decide)
    ⟨routeNode109_169 big, routeNode109_167 big, routeNode109_166 big, True.intro⟩

theorem routeNode109_414 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,-1),(-3,-5)⟩ :=
  oneStep109 big (u:=(some (-1,-4))) (F:=[(-4,-5),(-2,-6),(-4,-6)]) (by decide)
    ⟨routeNode109_199 big, routeNode109_203 big, routeNode109_198 big, True.intro⟩

theorem routeNode109_415 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,-1),(-3,-3)⟩ :=
  oneStep109 big (u:=(some (-2,-1))) (F:=[(-3,-4),(-4,-2),(-4,-4)]) (by decide)
    ⟨routeNode109_184 big, routeNode109_182 big, routeNode109_181 big, True.intro⟩

theorem routeNode109_416 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,-1),(-2,-4)⟩ :=
  oneStep109 big (u:=(some (0,-3))) (F:=[(-3,-4),(-1,-5),(-3,-5)]) (by decide)
    ⟨routeNode109_244 big, routeNode109_250 big, routeNode109_243 big, True.intro⟩

theorem routeNode109_417 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,-1),(-2,-3)⟩ :=
  oneStep109 big (u:=(some (-1,-1))) (F:=[(-2,-4),(-3,-2),(-3,-4)]) (by decide)
    ⟨routeNode109_225 big, routeNode109_223 big, routeNode109_222 big, True.intro⟩

theorem routeNode109_418 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,-1),(-1,-3)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_419 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,-1),(-1,-2)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_420 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,-1),(0,-5)⟩ :=
  oneStep109 big (u:=(some (2,-4))) (F:=[(-1,-5),(1,-6),(-1,-6)]) (by decide)
    ⟨routeNode109_314 big, routeNode109_318 big, routeNode109_313 big, True.intro⟩

theorem routeNode109_421 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,-1),(0,-4)⟩ :=
  oneStep109 big (u:=(some (2,-3))) (F:=[(-1,-4),(1,-5),(-1,-5)]) (by decide)
    ⟨routeNode109_324 big, routeNode109_330 big, routeNode109_323 big, True.intro⟩

theorem routeNode109_422 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,-1),(0,-2)⟩ :=
  oneStep109 big (u:=none) (F:=[(-1,-2),(1,-3),(-1,-3)]) (by decide)
    ⟨routeNode109_346 big, routeNode109_347 big, routeNode109_345 big, True.intro⟩

theorem routeNode109_423 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,-1),(1,-5)⟩ :=
  oneStep109 big (u:=(some (2,-3))) (F:=[(1,-6),(0,-4),(0,-6)]) (by decide)
    ⟨routeNode109_329 big, routeNode109_327 big, routeNode109_326 big, True.intro⟩

theorem routeNode109_424 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,-1),(1,-4)⟩ :=
  oneStep109 big (u:=(some (4,-3))) (F:=[(2,-4),(0,-4),(1,-5),(0,-5)]) (by decide)
    ⟨routeNode109_337 big, routeNode109_335 big, routeNode109_336 big, routeNode109_334 big, True.intro⟩

theorem routeNode109_425 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,-1),(1,-3)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_426 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,0),(-4,-4)⟩ :=
  oneStep109 big (u:=(some (-1,-3))) (F:=[(-3,-4),(-5,-4),(-4,-5),(-5,-5)]) (by decide)
    ⟨routeNode109_211 big, routeNode109_205 big, routeNode109_207 big, routeNode109_204 big, True.intro⟩

theorem routeNode109_427 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,0),(-4,-3)⟩ :=
  oneStep109 big (u:=(some (-3,0))) (F:=[(-5,-3),(-4,-2),(-4,-4),(-5,-4)]) (by decide)
    ⟨routeNode109_172 big, routeNode109_176 big, routeNode109_174 big, routeNode109_171 big, True.intro⟩

theorem routeNode109_428 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,0),(-4,-2)⟩ :=
  oneStep109 big (u:=(some (-3,0))) (F:=[(-4,-3),(-5,-1),(-5,-3)]) (by decide)
    ⟨routeNode109_175 big, routeNode109_173 big, routeNode109_172 big, True.intro⟩

theorem routeNode109_429 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,0),(-3,-4)⟩ :=
  oneStep109 big (u:=(some (-1,-3))) (F:=[(-4,-4),(-2,-5),(-4,-5)]) (by decide)
    ⟨routeNode109_208 big, routeNode109_214 big, routeNode109_207 big, True.intro⟩

theorem routeNode109_430 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,0),(-3,-2)⟩ :=
  oneStep109 big (u:=(some (-2,0))) (F:=[(-3,-3),(-4,-1),(-4,-3)]) (by decide)
    ⟨routeNode109_193 big, routeNode109_191 big, routeNode109_190 big, True.intro⟩

theorem routeNode109_431 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,0),(-2,-6)⟩ :=
  oneStep109 big (u:=(some (-1,-3))) (F:=[(-3,-6),(-2,-5),(-2,-7),(-3,-7)]) (by decide)
    ⟨routeNode109_210 big, routeNode109_214 big, routeNode109_212 big, routeNode109_209 big, True.intro⟩

theorem routeNode109_432 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,0),(-2,-5)⟩ :=
  oneStep109 big (u:=(some (-1,-3))) (F:=[(-2,-6),(-3,-4),(-3,-6)]) (by decide)
    ⟨routeNode109_213 big, routeNode109_211 big, routeNode109_210 big, True.intro⟩

theorem routeNode109_433 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,0),(-2,-3)⟩ :=
  oneStep109 big (u:=(some (0,-2))) (F:=[(-3,-3),(-1,-4),(-3,-4)]) (by decide)
    ⟨routeNode109_256 big, routeNode109_262 big, routeNode109_255 big, True.intro⟩

theorem routeNode109_434 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,0),(-2,-2)⟩ :=
  oneStep109 big (u:=(some (-1,0))) (F:=[(-2,-3),(-3,-1),(-3,-3)]) (by decide)
    ⟨routeNode109_237 big, routeNode109_235 big, routeNode109_234 big, True.intro⟩

theorem routeNode109_435 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,0),(-2,-1)⟩ :=
  oneStep109 big (u:=(some (0,0))) (F:=[(-3,-1),(-1,-2),(-3,-2)]) (by decide)
    ⟨routeNode109_275 big, routeNode109_279 big, routeNode109_274 big, True.intro⟩

theorem routeNode109_436 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,0),(-1,-6)⟩ :=
  oneStep109 big (u:=(some (2,-5))) (F:=[(0,-6),(-2,-6),(-1,-7),(-2,-7)]) (by decide)
    ⟨routeNode109_308 big, routeNode109_305 big, routeNode109_306 big, routeNode109_304 big, True.intro⟩

theorem routeNode109_437 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,0),(-1,-4)⟩ :=
  oneStep109 big (u:=(some (0,-2))) (F:=[(-1,-5),(-2,-3),(-2,-5)]) (by decide)
    ⟨routeNode109_261 big, routeNode109_259 big, routeNode109_258 big, True.intro⟩

theorem routeNode109_438 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,0),(-1,-2)⟩ :=
  dockWin109 big (m:=false) (by decide)

theorem routeNode109_439 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,0),(-1,-1)⟩ :=
  knownLow109 big false (by decide)

theorem routeNode109_440 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,0),(0,-6)⟩ :=
  oneStep109 big (u:=(some (2,-5))) (F:=[(-1,-6),(1,-7),(-1,-7)]) (by decide)
    ⟨routeNode109_307 big, routeNode109_309 big, routeNode109_306 big, True.intro⟩

theorem routeNode109_441 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,0),(0,-5)⟩ :=
  oneStep109 big (u:=(some (2,-4))) (F:=[(-1,-5),(1,-6),(-1,-6)]) (by decide)
    ⟨routeNode109_314 big, routeNode109_318 big, routeNode109_313 big, True.intro⟩

theorem routeNode109_442 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,0),(0,-4)⟩ :=
  oneStep109 big (u:=(some (2,-3))) (F:=[(-1,-4),(1,-5),(-1,-5)]) (by decide)
    ⟨routeNode109_324 big, routeNode109_330 big, routeNode109_323 big, True.intro⟩

theorem routeNode109_443 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,0),(0,-3)⟩ :=
  oneStep109 big (u:=(some (2,-2))) (F:=[(-1,-3),(1,-4),(-1,-4)]) (by decide)
    ⟨routeNode109_332 big, routeNode109_333 big, routeNode109_331 big, True.intro⟩

theorem routeNode109_444 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,0),(0,-1)⟩ :=
  knownLow109 big true (by decide)

theorem routeNode109_445 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,0),(1,-5)⟩ :=
  oneStep109 big (u:=(some (2,-3))) (F:=[(1,-6),(0,-4),(0,-6)]) (by decide)
    ⟨routeNode109_329 big, routeNode109_327 big, routeNode109_326 big, True.intro⟩

theorem routeNode109_446 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,0),(1,-4)⟩ :=
  oneStep109 big (u:=(some (4,-2))) (F:=[(0,-4),(1,-3),(2,-3),(2,-5),(0,-3),(0,-5)]) (by decide)
    ⟨routeNode109_339 big, routeNode109_342 big, routeNode109_344 big, routeNode109_343 big, routeNode109_340 big, routeNode109_338 big, True.intro⟩

theorem routeNode109_447 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,0),(1,-3)⟩ :=
  oneStep109 big (u:=(some (4,-2))) (F:=[(2,-3),(0,-3),(1,-4),(0,-4)]) (by decide)
    ⟨routeNode109_344 big, routeNode109_340 big, routeNode109_341 big, routeNode109_339 big, True.intro⟩

theorem routeNode109_448 {t : ℕ} (big : 16≤t) : Goal109 t ⟨4,10,(2,0),(1,-2)⟩ :=
  dockWin109 big (m:=false) (by decide)

#print axioms routeNode109_448
end OMA.S_oeis_a225551.SolUpper109
