import SolRing
import U100CornerPart00
import U100Track

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolHandoff.RingCert
set_option maxHeartbeats 3000000
set_option linter.unnecessarySeqFocus false

theorem cornerNode100_241 {n : ℕ} (big : 17<n) : Win n 5 (2,5) (3,3) (2,1) := by
  exact checkMove (k:=4) big (2,5) (3,3) (2,1) (1,4) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_38 big),⟨(liftBudget (cornerNode100_39 big) (by decide : 3≤4)),⟨(cornerNode100_45 big),True.intro⟩⟩⟩
theorem cornerNode100_242 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (3,3) (2,0) := by
  exact checkMove (k:=5) big (3,6) (3,3) (2,0) (2,5) (3,3) [(1,0),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_129 big),⟨(cornerNode100_241 big),True.intro⟩⟩
theorem cornerNode100_243 {n : ℕ} (big : 17<n) : Win n 7 (3,6) (1,5) (2,1) := by
  exact checkMove (k:=6) big (3,6) (1,5) (2,1) (3,6) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_232 big),⟨(cornerNode100_240 big),⟨(cornerNode100_242 big),True.intro⟩⟩⟩
theorem cornerNode100_244 {n : ℕ} (big : 17<n) : Win n 7 (3,6) (1,5) (2,2) := by
  exact checkMove (k:=6) big (3,6) (1,5) (2,2) (2,5) (1,5) [(2,1),(2,3),(3,1),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_139 big),⟨(liftBudget (cornerNode100_140 big) (by decide : 4≤6)),⟨(cornerNode100_206 big),⟨(cornerNode100_214 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_245 {n : ℕ} (big : 17<n) : Win n 2 (2,5) (4,2) (0,3) := by
  exact checkMove (k:=1) big (2,5) (4,2) (0,3) (2,4) (4,2) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_96 big),True.intro⟩
theorem cornerNode100_246 {n : ℕ} (big : 17<n) : Win n 1 (2,5) (4,2) (0,4) := by
  exact checkMove (k:=0) big (2,5) (4,2) (0,4) (2,5) (0,2) []
    (by decide) (by decide) True.intro
theorem cornerNode100_247 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (4,2) (2,3) := by
  exact checkMove (k:=3) big (2,5) (4,2) (2,3) (2,5) (3,1) [(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_22 big),True.intro⟩
theorem cornerNode100_248 {n : ℕ} (big : 17<n) : Win n 5 (3,6) (4,2) (1,3) := by
  exact checkMove (k:=4) big (3,6) (4,2) (1,3) (2,5) (4,2) [(0,3),(0,4),(2,3)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_245 big) (by decide : 2≤4)),⟨(liftBudget (cornerNode100_246 big) (by decide : 1≤4)),⟨(cornerNode100_247 big),True.intro⟩⟩⟩
theorem cornerNode100_249 {n : ℕ} (big : 17<n) : Win n 2 (3,6) (3,3) (0,4) := by
  exact checkMove (k:=1) big (3,6) (3,3) (0,4) (2,5) (3,3) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_100 big),True.intro⟩
theorem cornerNode100_250 {n : ℕ} (big : 17<n) : Win n 1 (2,5) (4,3) (0,5) := by
  exact checkMove (k:=0) big (2,5) (4,3) (0,5) (2,5) (0,3) []
    (by decide) (by decide) True.intro
theorem cornerNode100_251 {n : ℕ} (big : 17<n) : Win n 2 (2,5) (3,3) (0,4) := by
  exact checkMove (k:=1) big (2,5) (3,3) (0,4) (2,5) (4,3) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_250 big),True.intro⟩
theorem cornerNode100_252 {n : ℕ} (big : 17<n) : Win n 3 (3,6) (3,3) (0,5) := by
  exact checkMove (k:=2) big (3,6) (3,3) (0,5) (2,5) (3,3) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_251 big),True.intro⟩
theorem cornerNode100_253 {n : ℕ} (big : 17<n) : Win n 4 (3,6) (4,2) (1,4) := by
  exact checkMove (k:=3) big (3,6) (4,2) (1,4) (3,6) (3,3) [(0,4),(0,5)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_249 big) (by decide : 2≤3)),⟨(cornerNode100_252 big),True.intro⟩⟩
theorem cornerNode100_254 {n : ℕ} (big : 17<n) : Win n 5 (3,6) (4,2) (3,4) := by
  exact checkMove (k:=4) big (3,6) (4,2) (3,4) (2,6) (4,2) [(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_106 big),True.intro⟩
theorem cornerNode100_255 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (1,5) (2,3) := by
  exact checkMove (k:=5) big (3,6) (1,5) (2,3) (3,6) (4,2) [(1,3),(1,4),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_248 big),⟨(liftBudget (cornerNode100_253 big) (by decide : 4≤5)),⟨(cornerNode100_254 big),True.intro⟩⟩⟩
theorem cornerNode100_256 {n : ℕ} (big : 17<n) : Win n 3 (2,4) (5,1) (1,0) := by
  exact checkMove (k:=2) big (2,4) (5,1) (1,0) (1,3) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1 big),⟨(cornerNode100_4 big),True.intro⟩⟩
theorem cornerNode100_257 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (5,1) (0,0) := by
  exact checkMove (k:=3) big (3,5) (5,1) (0,0) (2,4) (5,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_256 big),True.intro⟩
theorem cornerNode100_258 {n : ℕ} (big : 17<n) : Win n 3 (2,4) (5,1) (3,0) := by
  exact checkMove (k:=2) big (2,4) (5,1) (3,0) (1,3) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_4 big),True.intro⟩
theorem cornerNode100_259 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (5,1) (2,0) := by
  exact checkMove (k:=3) big (3,5) (5,1) (2,0) (2,4) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_256 big),⟨(cornerNode100_258 big),True.intro⟩⟩
theorem cornerNode100_260 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (5,1) (1,0) := by
  exact checkMove (k:=4) big (4,6) (5,1) (1,0) (3,5) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_257 big),⟨(cornerNode100_259 big),True.intro⟩⟩
theorem cornerNode100_261 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (5,1) (3,0) := by
  exact checkMove (k:=4) big (4,6) (5,1) (3,0) (3,5) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_259 big),True.intro⟩
theorem cornerNode100_262 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (1,5) (2,0) := by
  exact checkMove (k:=5) big (4,6) (1,5) (2,0) (4,6) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_260 big),⟨(cornerNode100_261 big),True.intro⟩⟩
theorem cornerNode100_263 {n : ℕ} (big : 17<n) : Win n 2 (1,3) (3,1) (1,0) := by
  exact checkMove (k:=1) big (1,3) (3,1) (1,0) (0,2) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_12 big),True.intro⟩
theorem cornerNode100_264 {n : ℕ} (big : 17<n) : Win n 3 (2,4) (3,1) (0,0) := by
  exact checkMove (k:=2) big (2,4) (3,1) (0,0) (1,3) (3,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_263 big),True.intro⟩
theorem cornerNode100_265 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (3,1) (1,0) := by
  exact checkMove (k:=3) big (3,5) (3,1) (1,0) (2,4) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_264 big),True.intro⟩
theorem cornerNode100_266 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (3,1) (0,0) := by
  exact checkMove (k:=4) big (4,6) (3,1) (0,0) (3,5) (3,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_265 big),True.intro⟩
theorem cornerNode100_267 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (3,3) (1,0) := by
  exact checkMove (k:=5) big (4,6) (3,3) (1,0) (4,6) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_266 big),True.intro⟩
theorem cornerNode100_268 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (1,3) (0,0) := by
  exact checkMove (k:=1) big (2,3) (1,3) (0,0) (1,2) (1,3) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_131 big),True.intro⟩
theorem cornerNode100_269 {n : ℕ} (big : 17<n) : Win n 3 (2,4) (1,3) (0,1) := by
  exact checkMove (k:=2) big (2,4) (1,3) (0,1) (2,3) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_268 big),True.intro⟩
theorem cornerNode100_270 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (1,3) (0,0) := by
  exact checkMove (k:=3) big (3,5) (1,3) (0,0) (2,4) (1,3) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_269 big),True.intro⟩
theorem cornerNode100_271 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (3,3) (0,1) := by
  exact checkMove (k:=4) big (3,5) (3,3) (0,1) (3,5) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_270 big),True.intro⟩
theorem cornerNode100_274 {n : ℕ} (big : 17<n) : Win n 2 (3,5) (1,1) (0,4) := by
  simpa [Prod.swap] using (p1344 big)
theorem cornerNode100_275 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (3,1) (0,3) := by
  exact checkMove (k:=3) big (3,5) (3,1) (0,3) (3,5) (1,1) [(0,4)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_274 big) (by decide : 2≤3)),True.intro⟩
theorem cornerNode100_276 {n : ℕ} (big : 17<n) : Win n 3 (3,5) (3,1) (1,2) := by
  exact checkMove (k:=2) big (3,5) (3,1) (1,2) (2,4) (3,1) [(0,2),(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_79 big),⟨(liftBudget (cornerNode100_80 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_277 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (3,3) (0,2) := by
  exact checkMove (k:=4) big (3,5) (3,3) (0,2) (3,5) (3,1) [(0,3),(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_275 big),⟨(liftBudget (cornerNode100_276 big) (by decide : 3≤4)),True.intro⟩⟩
theorem cornerNode100_278 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (3,3) (1,0) := by
  exact checkMove (k:=3) big (2,4) (3,3) (1,0) (2,4) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_264 big),True.intro⟩
theorem cornerNode100_279 {n : ℕ} (big : 17<n) : Win n 3 (2,4) (3,3) (1,2) := by
  exact checkMove (k:=2) big (2,4) (3,3) (1,2) (2,4) (3,1) [(0,2),(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_79 big),⟨(liftBudget (cornerNode100_80 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_280 {n : ℕ} (big : 17<n) : Win n 3 (1,3) (3,3) (1,0) := by
  exact checkMove (k:=2) big (1,3) (3,3) (1,0) (1,2) (3,3) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_170 big),True.intro⟩
theorem cornerNode100_281 {n : ℕ} (big : 17<n) : Win n 3 (1,3) (3,3) (2,1) := by
  exact checkMove (k:=2) big (1,3) (3,3) (2,1) (0,2) (3,3) [(1,0),(2,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_41 big) (by decide : 1≤2)),⟨(cornerNode100_43 big),True.intro⟩⟩
theorem cornerNode100_282 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (3,3) (2,0) := by
  exact checkMove (k:=3) big (2,4) (3,3) (2,0) (1,3) (3,3) [(1,0),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_280 big),⟨(cornerNode100_281 big),True.intro⟩⟩
theorem cornerNode100_283 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (3,3) (2,1) := by
  exact checkMove (k:=4) big (3,5) (3,3) (2,1) (2,4) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_278 big),⟨(liftBudget (cornerNode100_279 big) (by decide : 3≤4)),⟨(cornerNode100_282 big),True.intro⟩⟩⟩
theorem cornerNode100_284 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (3,3) (1,2) := by
  exact checkMove (k:=5) big (4,6) (3,3) (1,2) (3,5) (3,3) [(0,1),(0,2),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_271 big),⟨(cornerNode100_277 big),⟨(cornerNode100_283 big),True.intro⟩⟩⟩
theorem cornerNode100_285 {n : ℕ} (big : 17<n) : Win n 3 (2,4) (3,1) (1,0) := by
  exact checkMove (k:=2) big (2,4) (3,1) (1,0) (1,3) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_84 big),True.intro⟩
theorem cornerNode100_286 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (3,1) (0,0) := by
  exact checkMove (k:=3) big (3,5) (3,1) (0,0) (2,4) (3,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_285 big),True.intro⟩
theorem cornerNode100_287 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (3,3) (1,0) := by
  exact checkMove (k:=4) big (3,5) (3,3) (1,0) (3,5) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_286 big),True.intro⟩
theorem cornerNode100_288 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (3,3) (2,0) := by
  exact checkMove (k:=5) big (4,6) (3,3) (2,0) (3,5) (3,3) [(1,0),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_287 big),⟨(cornerNode100_283 big),True.intro⟩⟩
theorem cornerNode100_289 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (1,5) (2,1) := by
  exact checkMove (k:=6) big (4,6) (1,5) (2,1) (4,6) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_267 big),⟨(cornerNode100_284 big),⟨(cornerNode100_288 big),True.intro⟩⟩⟩
theorem cornerNode100_290 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (3,3) (0,1) := by
  exact checkMove (k:=3) big (2,4) (3,3) (0,1) (1,3) (3,3) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_280 big),True.intro⟩
theorem cornerNode100_291 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (3,3) (0,2) := by
  exact checkMove (k:=3) big (2,4) (3,3) (0,2) (2,4) (1,3) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_269 big),True.intro⟩
theorem cornerNode100_292 {n : ℕ} (big : 17<n) : Win n 2 (1,3) (3,3) (2,0) := by
  exact checkMove (k:=1) big (1,3) (3,3) (2,0) (1,2) (3,3) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_42 big),True.intro⟩
theorem cornerNode100_293 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (3,3) (2,1) := by
  exact checkMove (k:=3) big (2,4) (3,3) (2,1) (1,3) (3,3) [(1,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_280 big),⟨(liftBudget (cornerNode100_292 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_294 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (3,3) (1,2) := by
  exact checkMove (k:=4) big (3,5) (3,3) (1,2) (2,4) (3,3) [(0,1),(0,2),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_290 big),⟨(cornerNode100_291 big),⟨(cornerNode100_293 big),True.intro⟩⟩⟩
theorem cornerNode100_295 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (3,3) (2,0) := by
  exact checkMove (k:=4) big (3,5) (3,3) (2,0) (2,4) (3,3) [(1,0),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_278 big),⟨(cornerNode100_293 big),True.intro⟩⟩
theorem cornerNode100_296 {n : ℕ} (big : 17<n) : Win n 6 (3,5) (1,5) (2,1) := by
  exact checkMove (k:=5) big (3,5) (1,5) (2,1) (3,5) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_287 big),⟨(cornerNode100_294 big),⟨(cornerNode100_295 big),True.intro⟩⟩⟩
theorem cornerNode100_297 {n : ℕ} (big : 17<n) : Win n 2 (3,5) (3,2) (0,3) := by
  exact checkMove (k:=1) big (3,5) (3,2) (0,3) (2,4) (3,2) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_52 big),True.intro⟩
theorem cornerNode100_298 {n : ℕ} (big : 17<n) : Win n 2 (2,4) (3,2) (0,3) := by
  exact checkMove (k:=1) big (2,4) (3,2) (0,3) (2,4) (4,2) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_96 big),True.intro⟩
theorem cornerNode100_299 {n : ℕ} (big : 17<n) : Win n 3 (3,5) (3,2) (0,4) := by
  exact checkMove (k:=2) big (3,5) (3,2) (0,4) (2,4) (3,2) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_298 big),True.intro⟩
theorem cornerNode100_300 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (4,2) (1,3) := by
  exact checkMove (k:=3) big (3,5) (4,2) (1,3) (3,5) (3,2) [(0,3),(0,4)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_297 big) (by decide : 2≤3)),⟨(cornerNode100_299 big),True.intro⟩⟩
theorem cornerNode100_302 {n : ℕ} (big : 17<n) : Win n 2 (3,5) (1,2) (0,4) := by
  simpa [Prod.swap] using (p1249 big)
theorem cornerNode100_303 {n : ℕ} (big : 17<n) : Win n 2 (3,5) (1,2) (0,5) := by
  exact checkMove (k:=1) big (3,5) (1,2) (0,5) (2,5) (1,2) [(0,4),(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_234 big),⟨(cornerNode100_235 big),True.intro⟩⟩
theorem cornerNode100_304 {n : ℕ} (big : 17<n) : Win n 3 (3,5) (4,2) (1,4) := by
  exact checkMove (k:=2) big (3,5) (4,2) (1,4) (3,5) (1,2) [(0,4),(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_302 big),⟨(cornerNode100_303 big),True.intro⟩⟩
theorem cornerNode100_305 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (1,5) (2,3) := by
  exact checkMove (k:=4) big (3,5) (1,5) (2,3) (3,5) (4,2) [(1,3),(1,4)]
    (by decide) (by decide) ⟨(cornerNode100_300 big),⟨(liftBudget (cornerNode100_304 big) (by decide : 3≤4)),True.intro⟩⟩
theorem cornerNode100_306 {n : ℕ} (big : 17<n) : Win n 6 (3,5) (1,5) (3,1) := by
  exact checkMove (k:=5) big (3,5) (1,5) (3,1) (3,4) (1,5) [(2,0),(2,1),(2,2),(3,0),(3,2),(4,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_155 big),⟨(cornerNode100_163 big),⟨(cornerNode100_174 big),⟨(cornerNode100_181 big),⟨(cornerNode100_188 big),⟨(cornerNode100_195 big),⟨(cornerNode100_205 big),True.intro⟩⟩⟩⟩⟩⟩⟩
theorem cornerNode100_307 {n : ℕ} (big : 17<n) : Win n 6 (3,5) (1,5) (3,2) := by
  exact checkMove (k:=5) big (3,5) (1,5) (3,2) (3,4) (1,5) [(2,1),(2,2),(3,1),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_163 big),⟨(cornerNode100_174 big),⟨(cornerNode100_213 big),⟨(cornerNode100_205 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_308 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (1,5) (2,2) := by
  exact checkMove (k:=6) big (4,6) (1,5) (2,2) (3,5) (1,5) [(2,1),(2,3),(3,1),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_296 big),⟨(liftBudget (cornerNode100_305 big) (by decide : 5≤6)),⟨(cornerNode100_306 big),⟨(cornerNode100_307 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_309 {n : ℕ} (big : 17<n) : Win n 2 (3,5) (4,2) (0,3) := by
  exact checkMove (k:=1) big (3,5) (4,2) (0,3) (2,4) (4,2) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_96 big),True.intro⟩
theorem cornerNode100_310 {n : ℕ} (big : 17<n) : Win n 3 (3,5) (4,2) (0,4) := by
  exact checkMove (k:=2) big (3,5) (4,2) (0,4) (3,5) (1,2) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_303 big),True.intro⟩
theorem cornerNode100_311 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (4,2) (2,3) := by
  exact checkMove (k:=3) big (3,5) (4,2) (2,3) (2,5) (4,2) [(1,3)]
    (by decide) (by decide) ⟨(cornerNode100_105 big),True.intro⟩
theorem cornerNode100_312 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (4,2) (1,3) := by
  exact checkMove (k:=4) big (4,6) (4,2) (1,3) (3,5) (4,2) [(0,3),(0,4),(1,4),(2,3)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_309 big) (by decide : 2≤4)),⟨(liftBudget (cornerNode100_310 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_304 big) (by decide : 3≤4)),⟨(cornerNode100_311 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_313 {n : ℕ} (big : 17<n) : Win n 2 (3,5) (4,2) (0,5) := by
  exact checkMove (k:=1) big (3,5) (4,2) (0,5) (2,5) (4,2) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_246 big),True.intro⟩
theorem cornerNode100_314 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (4,2) (1,4) := by
  exact checkMove (k:=4) big (4,6) (4,2) (1,4) (3,5) (4,2) [(0,3),(0,4),(0,5),(1,3),(2,3)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_309 big) (by decide : 2≤4)),⟨(liftBudget (cornerNode100_310 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_313 big) (by decide : 2≤4)),⟨(cornerNode100_300 big),⟨(cornerNode100_311 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_315 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (4,2) (3,4) := by
  exact checkMove (k:=4) big (4,6) (4,2) (3,4) (3,6) (4,2) [(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_220 big),True.intro⟩
theorem cornerNode100_316 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (1,5) (2,3) := by
  exact checkMove (k:=5) big (4,6) (1,5) (2,3) (4,6) (4,2) [(1,3),(1,4),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_312 big),⟨(cornerNode100_314 big),⟨(cornerNode100_315 big),True.intro⟩⟩⟩
theorem cornerNode100_317 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (5,1) (1,0) := by
  exact checkMove (k:=0) big (1,2) (5,1) (1,0) (1,2) (1,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_318 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (5,1) (0,0) := by
  exact checkMove (k:=1) big (2,3) (5,1) (0,0) (1,2) (5,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_317 big),True.intro⟩
theorem cornerNode100_319 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (5,1) (1,0) := by
  exact checkMove (k:=2) big (3,4) (5,1) (1,0) (2,3) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_318 big),⟨(cornerNode100_158 big),True.intro⟩⟩
theorem cornerNode100_320 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (5,1) (0,0) := by
  exact checkMove (k:=3) big (4,5) (5,1) (0,0) (3,4) (5,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_319 big),True.intro⟩
theorem cornerNode100_321 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (5,1) (3,0) := by
  exact checkMove (k:=2) big (3,4) (5,1) (3,0) (2,3) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_158 big),True.intro⟩
theorem cornerNode100_322 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (5,1) (2,0) := by
  exact checkMove (k:=3) big (4,5) (5,1) (2,0) (3,4) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_319 big),⟨(cornerNode100_321 big),True.intro⟩⟩
theorem cornerNode100_323 {n : ℕ} (big : 17<n) : Win n 5 (5,6) (5,1) (1,0) := by
  exact checkMove (k:=4) big (5,6) (5,1) (1,0) (4,5) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_320 big),⟨(cornerNode100_322 big),True.intro⟩⟩
theorem cornerNode100_324 {n : ℕ} (big : 17<n) : Win n 5 (5,6) (5,1) (3,0) := by
  exact checkMove (k:=4) big (5,6) (5,1) (3,0) (4,5) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_322 big),True.intro⟩
theorem cornerNode100_325 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (1,5) (2,0) := by
  exact checkMove (k:=5) big (5,6) (1,5) (2,0) (5,6) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_323 big),⟨(cornerNode100_324 big),True.intro⟩⟩
theorem cornerNode100_326 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (3,1) (0,0) := by
  exact checkMove (k:=0) big (1,2) (3,1) (0,0) (1,2) (0,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_327 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (3,1) (1,0) := by
  exact checkMove (k:=1) big (2,3) (3,1) (1,0) (1,2) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_326 big),True.intro⟩
theorem cornerNode100_328 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (3,1) (0,0) := by
  exact checkMove (k:=2) big (3,4) (3,1) (0,0) (2,3) (3,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_327 big),True.intro⟩
theorem cornerNode100_329 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (3,1) (1,0) := by
  exact checkMove (k:=3) big (4,5) (3,1) (1,0) (3,4) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_328 big),True.intro⟩
theorem cornerNode100_330 {n : ℕ} (big : 17<n) : Win n 5 (5,6) (3,1) (0,0) := by
  exact checkMove (k:=4) big (5,6) (3,1) (0,0) (4,5) (3,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_329 big),True.intro⟩
theorem cornerNode100_331 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (3,3) (1,0) := by
  exact checkMove (k:=5) big (5,6) (3,3) (1,0) (5,6) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_330 big),True.intro⟩
theorem cornerNode100_332 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (1,3) (0,1) := by
  exact checkMove (k:=2) big (3,4) (1,3) (0,1) (2,3) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_268 big),True.intro⟩
theorem cornerNode100_333 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (1,3) (0,0) := by
  exact checkMove (k:=3) big (4,5) (1,3) (0,0) (3,4) (1,3) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_332 big),True.intro⟩
theorem cornerNode100_334 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (3,3) (0,1) := by
  exact checkMove (k:=4) big (4,5) (3,3) (0,1) (4,5) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_333 big),True.intro⟩
theorem cornerNode100_335 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (1,3) (0,0) := by
  exact checkMove (k:=0) big (2,2) (1,3) (0,0) (2,2) (1,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_336 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (1,3) (0,1) := by
  exact checkMove (k:=1) big (2,3) (1,3) (0,1) (2,2) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_335 big),True.intro⟩
theorem cornerNode100_337 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (1,3) (0,0) := by
  exact checkMove (k:=2) big (3,4) (1,3) (0,0) (2,3) (1,3) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_336 big),True.intro⟩
theorem cornerNode100_338 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (3,3) (0,1) := by
  exact checkMove (k:=3) big (3,4) (3,3) (0,1) (3,4) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_337 big),True.intro⟩
theorem cornerNode100_339 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (3,3) (0,2) := by
  exact checkMove (k:=4) big (4,5) (3,3) (0,2) (3,4) (3,3) [(0,1),(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_338 big),⟨(cornerNode100_168 big),True.intro⟩⟩
theorem cornerNode100_340 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (3,3) (1,0) := by
  exact checkMove (k:=3) big (3,4) (3,3) (1,0) (3,4) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_328 big),True.intro⟩
theorem cornerNode100_341 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (3,3) (2,1) := by
  exact checkMove (k:=4) big (4,5) (3,3) (2,1) (3,4) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_340 big),⟨(cornerNode100_168 big),⟨(cornerNode100_210 big),True.intro⟩⟩⟩
theorem cornerNode100_342 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (3,3) (1,2) := by
  exact checkMove (k:=5) big (5,6) (3,3) (1,2) (4,5) (3,3) [(0,1),(0,2),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_334 big),⟨(cornerNode100_339 big),⟨(cornerNode100_341 big),True.intro⟩⟩⟩
theorem cornerNode100_343 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (3,1) (1,0) := by
  exact checkMove (k:=0) big (1,2) (3,1) (1,0) (1,2) (1,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_344 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (3,1) (0,0) := by
  exact checkMove (k:=1) big (2,3) (3,1) (0,0) (1,2) (3,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_343 big),True.intro⟩
theorem cornerNode100_345 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (3,1) (1,0) := by
  exact checkMove (k:=2) big (3,4) (3,1) (1,0) (2,3) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_344 big),True.intro⟩
theorem cornerNode100_346 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (3,1) (0,0) := by
  exact checkMove (k:=3) big (4,5) (3,1) (0,0) (3,4) (3,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_345 big),True.intro⟩
theorem cornerNode100_347 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (3,3) (1,0) := by
  exact checkMove (k:=4) big (4,5) (3,3) (1,0) (4,5) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_346 big),True.intro⟩
theorem cornerNode100_348 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (3,3) (2,0) := by
  exact checkMove (k:=5) big (5,6) (3,3) (2,0) (4,5) (3,3) [(1,0),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_347 big),⟨(cornerNode100_341 big),True.intro⟩⟩
theorem cornerNode100_349 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (1,5) (2,1) := by
  exact checkMove (k:=6) big (5,6) (1,5) (2,1) (5,6) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_331 big),⟨(cornerNode100_342 big),⟨(cornerNode100_348 big),True.intro⟩⟩⟩
theorem cornerNode100_350 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (1,5) (1,0) := by
  exact checkMove (k:=0) big (1,2) (1,5) (1,0) (1,2) (6,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_351 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (1,5) (0,0) := by
  exact checkMove (k:=1) big (2,3) (1,5) (0,0) (1,2) (1,5) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_350 big),True.intro⟩
theorem cornerNode100_352 {n : ℕ} (big : 17<n) : Win n 1 (2,3) (1,5) (0,2) := by
  exact checkMove (k:=0) big (2,3) (1,5) (0,2) (2,3) (1,2) []
    (by decide) (by decide) True.intro
theorem cornerNode100_353 {n : ℕ} (big : 17<n) : Win n 3 (2,3) (3,3) (0,1) := by
  exact checkMove (k:=2) big (2,3) (3,3) (0,1) (2,3) (1,5) [(0,0),(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_351 big),⟨(liftBudget (cornerNode100_352 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_354 {n : ℕ} (big : 17<n) : Win n 1 (2,3) (3,3) (0,3) := by
  exact checkMove (k:=0) big (2,3) (3,3) (0,3) (2,3) (0,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_355 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (3,3) (0,2) := by
  exact checkMove (k:=3) big (3,4) (3,3) (0,2) (2,3) (3,3) [(0,1),(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_353 big),⟨(liftBudget (cornerNode100_354 big) (by decide : 1≤3)),True.intro⟩⟩
theorem cornerNode100_356 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (3,3) (1,2) := by
  exact checkMove (k:=4) big (4,5) (3,3) (1,2) (3,4) (3,3) [(0,1),(0,2),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_338 big),⟨(cornerNode100_355 big),⟨(cornerNode100_173 big),True.intro⟩⟩⟩
theorem cornerNode100_357 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (3,3) (2,0) := by
  exact checkMove (k:=4) big (4,5) (3,3) (2,0) (3,4) (3,3) [(1,0),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_340 big),⟨(cornerNode100_173 big),True.intro⟩⟩
theorem cornerNode100_358 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (1,5) (2,1) := by
  exact checkMove (k:=5) big (4,5) (1,5) (2,1) (4,5) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_347 big),⟨(cornerNode100_356 big),⟨(cornerNode100_357 big),True.intro⟩⟩⟩
theorem cornerNode100_359 {n : ℕ} (big : 17<n) : Win n 1 (2,3) (4,2) (0,4) := by
  exact checkMove (k:=0) big (2,3) (4,2) (0,4) (2,3) (0,6) []
    (by decide) (by decide) True.intro
theorem cornerNode100_360 {n : ℕ} (big : 17<n) : Win n 2 (3,4) (4,2) (0,3) := by
  exact checkMove (k:=1) big (3,4) (4,2) (0,3) (2,3) (4,2) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_359 big),True.intro⟩
theorem cornerNode100_361 {n : ℕ} (big : 17<n) : Win n 2 (3,4) (1,2) (0,5) := by
  simpa [Prod.swap] using (p1288 big)
theorem cornerNode100_362 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (4,2) (0,4) := by
  exact checkMove (k:=3) big (3,4) (4,2) (0,4) (3,4) (1,2) [(0,5)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_361 big) (by decide : 2≤3)),True.intro⟩
theorem cornerNode100_363 {n : ℕ} (big : 17<n) : Win n 2 (3,4) (1,2) (0,4) := by
  simpa [Prod.swap] using (p1285 big)
theorem cornerNode100_364 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (4,2) (1,4) := by
  exact checkMove (k:=3) big (3,4) (4,2) (1,4) (3,4) (1,2) [(0,4),(0,5)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_363 big) (by decide : 2≤3)),⟨(liftBudget (cornerNode100_361 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_365 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (4,2) (1,3) := by
  exact checkMove (k:=4) big (4,5) (4,2) (1,3) (3,4) (4,2) [(0,3),(0,4),(1,4)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_360 big) (by decide : 2≤4)),⟨(cornerNode100_362 big),⟨(cornerNode100_364 big),True.intro⟩⟩⟩
theorem cornerNode100_366 {n : ℕ} (big : 17<n) : Win n 2 (3,4) (4,2) (0,5) := by
  exact checkMove (k:=1) big (3,4) (4,2) (0,5) (2,5) (4,2) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_246 big),True.intro⟩
theorem cornerNode100_367 {n : ℕ} (big : 17<n) : Win n 2 (3,4) (3,2) (0,3) := by
  exact checkMove (k:=1) big (3,4) (3,2) (0,3) (2,4) (3,2) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_52 big),True.intro⟩
theorem cornerNode100_368 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (3,2) (0,4) := by
  exact checkMove (k:=2) big (3,4) (3,2) (0,4) (2,4) (3,2) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_298 big),True.intro⟩
theorem cornerNode100_369 {n : ℕ} (big : 17<n) : Win n 4 (3,4) (4,2) (1,3) := by
  exact checkMove (k:=3) big (3,4) (4,2) (1,3) (3,4) (3,2) [(0,3),(0,4)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_367 big) (by decide : 2≤3)),⟨(cornerNode100_368 big),True.intro⟩⟩
theorem cornerNode100_370 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (4,2) (1,4) := by
  exact checkMove (k:=4) big (4,5) (4,2) (1,4) (3,4) (4,2) [(0,3),(0,4),(0,5),(1,3)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_360 big) (by decide : 2≤4)),⟨(cornerNode100_362 big),⟨(liftBudget (cornerNode100_366 big) (by decide : 2≤4)),⟨(cornerNode100_369 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_371 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (1,5) (2,3) := by
  exact checkMove (k:=5) big (4,5) (1,5) (2,3) (4,5) (4,2) [(1,3),(1,4)]
    (by decide) (by decide) ⟨(cornerNode100_365 big),⟨(cornerNode100_370 big),True.intro⟩⟩
theorem cornerNode100_372 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (1,5) (3,1) := by
  exact checkMove (k:=5) big (4,5) (1,5) (3,1) (3,4) (1,5) [(2,0),(2,1),(2,2),(3,0),(3,2),(4,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_155 big),⟨(cornerNode100_163 big),⟨(cornerNode100_174 big),⟨(cornerNode100_181 big),⟨(cornerNode100_188 big),⟨(cornerNode100_195 big),⟨(cornerNode100_205 big),True.intro⟩⟩⟩⟩⟩⟩⟩
theorem cornerNode100_373 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (1,5) (3,2) := by
  exact checkMove (k:=5) big (4,5) (1,5) (3,2) (3,4) (1,5) [(2,1),(2,2),(3,1),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_163 big),⟨(cornerNode100_174 big),⟨(cornerNode100_213 big),⟨(cornerNode100_205 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_374 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (1,5) (2,2) := by
  exact checkMove (k:=6) big (5,6) (1,5) (2,2) (4,5) (1,5) [(2,1),(2,3),(3,1),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_358 big),⟨(cornerNode100_371 big),⟨(cornerNode100_372 big),⟨(cornerNode100_373 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_375 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (1,5) (2,2) := by
  exact checkMove (k:=5) big (4,5) (1,5) (2,2) (3,4) (1,5) [(2,1),(3,1),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_163 big),⟨(cornerNode100_213 big),⟨(cornerNode100_188 big),True.intro⟩⟩⟩
theorem cornerNode100_376 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (1,5) (2,3) := by
  exact checkMove (k:=6) big (5,6) (1,5) (2,3) (4,5) (1,5) [(2,2),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_375 big),⟨(cornerNode100_373 big),True.intro⟩⟩
theorem cornerNode100_377 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (5,1) (0,0) := by
  exact checkMove (k:=1) big (3,3) (5,1) (0,0) (2,2) (5,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_2 big),True.intro⟩
theorem cornerNode100_378 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (5,1) (2,0) := by
  exact checkMove (k:=1) big (3,3) (5,1) (2,0) (2,2) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_2 big),⟨(cornerNode100_3 big),True.intro⟩⟩
theorem cornerNode100_379 {n : ℕ} (big : 17<n) : Win n 3 (4,4) (5,1) (1,0) := by
  exact checkMove (k:=2) big (4,4) (5,1) (1,0) (3,3) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_377 big),⟨(cornerNode100_378 big),True.intro⟩⟩
theorem cornerNode100_380 {n : ℕ} (big : 17<n) : Win n 4 (5,5) (5,1) (0,0) := by
  exact checkMove (k:=3) big (5,5) (5,1) (0,0) (4,4) (5,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_379 big),True.intro⟩
theorem cornerNode100_381 {n : ℕ} (big : 17<n) : Win n 3 (4,4) (5,1) (3,0) := by
  exact checkMove (k:=2) big (4,4) (5,1) (3,0) (3,3) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_378 big),True.intro⟩
theorem cornerNode100_382 {n : ℕ} (big : 17<n) : Win n 4 (5,5) (5,1) (2,0) := by
  exact checkMove (k:=3) big (5,5) (5,1) (2,0) (4,4) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_379 big),⟨(cornerNode100_381 big),True.intro⟩⟩
theorem cornerNode100_383 {n : ℕ} (big : 17<n) : Win n 5 (6,6) (5,1) (1,0) := by
  exact checkMove (k:=4) big (6,6) (5,1) (1,0) (5,5) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_380 big),⟨(cornerNode100_382 big),True.intro⟩⟩
theorem cornerNode100_384 {n : ℕ} (big : 17<n) : Win n 5 (6,6) (5,1) (3,0) := by
  exact checkMove (k:=4) big (6,6) (5,1) (3,0) (5,5) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_382 big),True.intro⟩
theorem cornerNode100_385 {n : ℕ} (big : 17<n) : Win n 6 (6,6) (1,5) (2,0) := by
  exact checkMove (k:=5) big (6,6) (1,5) (2,0) (6,6) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_383 big),⟨(cornerNode100_384 big),True.intro⟩⟩
theorem cornerNode100_386 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (1,2) (3,1) := by
  exact checkMove (k:=3) big (4,4) (1,2) (3,1) (4,3) (1,2) [(2,0),(4,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_144 big),⟨(cornerNode100_147 big),⟨(cornerNode100_153 big),True.intro⟩⟩⟩
theorem cornerNode100_387 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (1,3) (2,0) := by
  exact checkMove (k:=4) big (4,4) (1,3) (2,0) (4,4) (1,2) [(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_386 big),True.intro⟩
theorem cornerNode100_388 {n : ℕ} (big : 17<n) : Win n 3 (4,4) (1,1) (4,0) := by
  exact checkMove (k:=2) big (4,4) (1,1) (4,0) (4,3) (1,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_176 big),⟨(cornerNode100_179 big),True.intro⟩⟩
theorem cornerNode100_389 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (1,3) (3,0) := by
  exact checkMove (k:=4) big (4,4) (1,3) (3,0) (4,4) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_388 big) (by decide : 3≤4)),True.intro⟩
theorem cornerNode100_390 {n : ℕ} (big : 17<n) : Win n 1 (3,2) (1,3) (3,0) := by
  simpa [Prod.swap] using (p912 big)
theorem cornerNode100_391 {n : ℕ} (big : 17<n) : Win n 2 (4,2) (1,3) (2,0) := by
  exact checkMove (k:=1) big (4,2) (1,3) (2,0) (3,2) (1,3) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_390 big),True.intro⟩
theorem cornerNode100_392 {n : ℕ} (big : 17<n) : Win n 1 (4,2) (1,3) (3,0) := by
  exact checkMove (k:=0) big (4,2) (1,3) (3,0) (4,2) (1,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_393 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (1,3) (2,1) := by
  exact checkMove (k:=2) big (5,3) (1,3) (2,1) (4,2) (1,3) [(2,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_391 big),⟨(liftBudget (cornerNode100_392 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_394 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (3,3) (4,0) := by
  exact checkMove (k:=1) big (5,3) (3,3) (4,0) (5,2) (3,3) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_182 big),True.intro⟩
theorem cornerNode100_395 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (3,3) (5,0) := by
  exact checkMove (k:=2) big (5,3) (3,3) (5,0) (5,2) (3,3) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_185 big),True.intro⟩
theorem cornerNode100_396 {n : ℕ} (big : 17<n) : Win n 4 (5,3) (1,3) (4,1) := by
  exact checkMove (k:=3) big (5,3) (1,3) (4,1) (5,3) (3,3) [(4,0),(5,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_394 big) (by decide : 2≤3)),⟨(cornerNode100_395 big),True.intro⟩⟩
theorem cornerNode100_397 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (1,3) (3,2) := by
  exact checkMove (k:=4) big (4,4) (1,3) (3,2) (5,3) (1,3) [(2,1),(4,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_393 big) (by decide : 3≤4)),⟨(cornerNode100_396 big),True.intro⟩⟩
theorem cornerNode100_398 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (1,3) (2,1) := by
  exact checkMove (k:=5) big (5,5) (1,3) (2,1) (4,4) (1,3) [(2,0),(3,0),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_387 big),⟨(cornerNode100_389 big),⟨(cornerNode100_397 big),True.intro⟩⟩⟩
theorem cornerNode100_399 {n : ℕ} (big : 17<n) : Win n 3 (4,4) (1,1) (3,0) := by
  exact checkMove (k:=2) big (4,4) (1,1) (3,0) (3,3) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_191 big),True.intro⟩
theorem cornerNode100_400 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (1,1) (4,0) := by
  simpa [Prod.swap] using (p960 big)
theorem cornerNode100_401 {n : ℕ} (big : 17<n) : Win n 1 (6,2) (1,1) (5,0) := by
  exact checkMove (k:=0) big (6,2) (1,1) (5,0) (6,2) (5,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_402 {n : ℕ} (big : 17<n) : Win n 1 (6,2) (1,1) (7,0) := by
  exact checkMove (k:=0) big (6,2) (1,1) (7,0) (6,2) (7,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_403 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (1,1) (6,0) := by
  exact checkMove (k:=1) big (5,3) (1,1) (6,0) (6,2) (1,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_401 big),⟨(cornerNode100_402 big),True.intro⟩⟩
theorem cornerNode100_404 {n : ℕ} (big : 17<n) : Win n 3 (4,4) (1,1) (5,0) := by
  exact checkMove (k:=2) big (4,4) (1,1) (5,0) (5,3) (1,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_400 big),⟨(cornerNode100_403 big),True.intro⟩⟩
theorem cornerNode100_405 {n : ℕ} (big : 17<n) : Win n 4 (5,5) (1,1) (4,0) := by
  exact checkMove (k:=3) big (5,5) (1,1) (4,0) (4,4) (1,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_399 big),⟨(cornerNode100_404 big),True.intro⟩⟩
theorem cornerNode100_406 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (1,3) (3,0) := by
  exact checkMove (k:=5) big (5,5) (1,3) (3,0) (5,5) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_405 big) (by decide : 4≤5)),True.intro⟩
theorem cornerNode100_407 {n : ℕ} (big : 17<n) : Win n 7 (6,6) (1,3) (2,0) := by
  exact checkMove (k:=6) big (6,6) (1,3) (2,0) (5,5) (1,3) [(2,1),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_398 big),⟨(cornerNode100_406 big),True.intro⟩⟩
theorem cornerNode100_408 {n : ℕ} (big : 17<n) : Win n 4 (5,5) (1,1) (3,0) := by
  exact checkMove (k:=3) big (5,5) (1,1) (3,0) (4,4) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_388 big),True.intro⟩
theorem cornerNode100_409 {n : ℕ} (big : 17<n) : Win n 3 (5,4) (1,1) (4,0) := by
  exact checkMove (k:=2) big (5,4) (1,1) (4,0) (4,3) (1,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_176 big),⟨(cornerNode100_179 big),True.intro⟩⟩
theorem cornerNode100_410 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (1,1) (5,0) := by
  exact checkMove (k:=1) big (6,3) (1,1) (5,0) (5,2) (1,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_177 big),⟨(cornerNode100_178 big),True.intro⟩⟩
theorem cornerNode100_411 {n : ℕ} (big : 17<n) : Win n 1 (7,2) (1,1) (6,0) := by
  exact checkMove (k:=0) big (7,2) (1,1) (6,0) (7,2) (6,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_412 {n : ℕ} (big : 17<n) : Win n 1 (7,2) (1,1) (8,0) := by
  exact checkMove (k:=0) big (7,2) (1,1) (8,0) (7,2) (8,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_413 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (1,1) (7,0) := by
  exact checkMove (k:=1) big (6,3) (1,1) (7,0) (7,2) (1,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_411 big),⟨(cornerNode100_412 big),True.intro⟩⟩
theorem cornerNode100_414 {n : ℕ} (big : 17<n) : Win n 3 (5,4) (1,1) (6,0) := by
  exact checkMove (k:=2) big (5,4) (1,1) (6,0) (6,3) (1,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_410 big),⟨(cornerNode100_413 big),True.intro⟩⟩
theorem cornerNode100_415 {n : ℕ} (big : 17<n) : Win n 4 (5,5) (1,1) (5,0) := by
  exact checkMove (k:=3) big (5,5) (1,1) (5,0) (5,4) (1,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_409 big),⟨(cornerNode100_414 big),True.intro⟩⟩
theorem cornerNode100_416 {n : ℕ} (big : 17<n) : Win n 5 (6,6) (1,1) (4,0) := by
  exact checkMove (k:=4) big (6,6) (1,1) (4,0) (5,5) (1,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_408 big),⟨(cornerNode100_415 big),True.intro⟩⟩
theorem cornerNode100_417 {n : ℕ} (big : 17<n) : Win n 7 (6,6) (1,3) (3,0) := by
  exact checkMove (k:=6) big (6,6) (1,3) (3,0) (6,6) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_416 big) (by decide : 5≤6)),True.intro⟩
theorem cornerNode100_418 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (1,3) (3,0) := by
  exact checkMove (k:=4) big (5,4) (1,3) (3,0) (5,4) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_409 big) (by decide : 3≤4)),True.intro⟩
theorem cornerNode100_419 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (1,3) (3,2) := by
  exact checkMove (k:=4) big (5,4) (1,3) (3,2) (5,3) (1,3) [(2,1),(4,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_393 big) (by decide : 3≤4)),⟨(cornerNode100_396 big),True.intro⟩⟩
theorem cornerNode100_420 {n : ℕ} (big : 17<n) : Win n 2 (4,1) (1,3) (2,0) := by
  exact checkMove (k:=1) big (4,1) (1,3) (2,0) (3,2) (1,3) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_390 big),True.intro⟩
theorem cornerNode100_421 {n : ℕ} (big : 17<n) : Win n 3 (5,2) (1,3) (2,1) := by
  exact checkMove (k:=2) big (5,2) (1,3) (2,1) (4,1) (1,3) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_420 big),True.intro⟩
theorem cornerNode100_422 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (1,3) (3,2) := by
  exact checkMove (k:=3) big (6,3) (1,3) (3,2) (5,2) (1,3) [(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_421 big),True.intro⟩
theorem cornerNode100_423 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (3,3) (4,0) := by
  exact checkMove (k:=1) big (6,3) (3,3) (4,0) (5,2) (3,3) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_182 big),True.intro⟩
theorem cornerNode100_424 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (3,3) (5,0) := by
  exact checkMove (k:=2) big (6,3) (3,3) (5,0) (5,2) (3,3) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_185 big),True.intro⟩
theorem cornerNode100_425 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (1,3) (4,1) := by
  exact checkMove (k:=3) big (6,3) (1,3) (4,1) (6,3) (3,3) [(4,0),(5,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_423 big) (by decide : 2≤3)),⟨(cornerNode100_424 big),True.intro⟩⟩
theorem cornerNode100_427 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (3,1) (5,0) := by
  simpa [Prod.swap] using (p1118 big)
theorem cornerNode100_428 {n : ℕ} (big : 17<n) : Win n 1 (7,2) (4,1) (6,0) := by
  simpa [Prod.swap] using (p1085 big)
theorem cornerNode100_429 {n : ℕ} (big : 17<n) : Win n 1 (7,2) (4,1) (8,0) := by
  simpa [Prod.swap] using (p1086 big)
theorem cornerNode100_430 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (4,1) (7,0) := by
  simpa [Prod.swap] using (p1087 big)
theorem cornerNode100_431 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (3,1) (6,0) := by
  simpa [Prod.swap] using (liftBudget (p244 big) (by decide : 2≤3))
theorem cornerNode100_432 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (1,3) (5,1) := by
  exact checkMove (k:=3) big (6,3) (1,3) (5,1) (6,3) (3,1) [(5,0),(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_427 big) (by decide : 2≤3)),⟨(cornerNode100_431 big),True.intro⟩⟩
theorem cornerNode100_433 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (1,3) (4,2) := by
  exact checkMove (k:=4) big (5,4) (1,3) (4,2) (6,3) (1,3) [(3,2),(4,1),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_422 big),⟨(cornerNode100_425 big),⟨(cornerNode100_432 big),True.intro⟩⟩⟩
theorem cornerNode100_434 {n : ℕ} (big : 17<n) : Win n 1 (7,2) (3,1) (6,0) := by
  simpa [Prod.swap] using (p1119 big)
theorem cornerNode100_435 {n : ℕ} (big : 17<n) : Win n 1 (7,2) (3,1) (8,0) := by
  simpa [Prod.swap] using (p1120 big)
theorem cornerNode100_436 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (3,1) (7,0) := by
  simpa [Prod.swap] using (p1121 big)
theorem cornerNode100_437 {n : ℕ} (big : 17<n) : Win n 3 (5,4) (3,1) (6,0) := by
  exact checkMove (k:=2) big (5,4) (3,1) (6,0) (6,3) (3,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_427 big),⟨(cornerNode100_436 big),True.intro⟩⟩
theorem cornerNode100_438 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (1,3) (5,0) := by
  exact checkMove (k:=4) big (5,4) (1,3) (5,0) (5,4) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_437 big) (by decide : 3≤4)),True.intro⟩
theorem cornerNode100_439 {n : ℕ} (big : 17<n) : Win n 1 (5,2) (7,3) (5,0) := by
  simpa [Prod.swap] using (p65 big)
theorem cornerNode100_440 {n : ℕ} (big : 17<n) : Win n 2 (5,2) (1,3) (6,0) := by
  exact checkMove (k:=1) big (5,2) (1,3) (6,0) (5,2) (7,3) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_439 big),True.intro⟩
theorem cornerNode100_441 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (1,3) (5,0) := by
  exact checkMove (k:=2) big (5,3) (1,3) (5,0) (5,2) (1,3) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_440 big),True.intro⟩
theorem cornerNode100_442 {n : ℕ} (big : 17<n) : Win n 1 (6,2) (3,1) (6,0) := by
  exact checkMove (k:=0) big (6,2) (3,1) (6,0) (6,2) (2,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_443 {n : ℕ} (big : 17<n) : Win n 2 (6,2) (1,3) (5,0) := by
  exact checkMove (k:=1) big (6,2) (1,3) (5,0) (6,2) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_442 big),True.intro⟩
theorem cornerNode100_444 {n : ℕ} (big : 17<n) : Win n 1 (6,2) (8,3) (6,0) := by
  simpa [Prod.swap] using (p24 big)
theorem cornerNode100_445 {n : ℕ} (big : 17<n) : Win n 2 (6,2) (1,3) (7,0) := by
  exact checkMove (k:=1) big (6,2) (1,3) (7,0) (6,2) (8,3) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_444 big),True.intro⟩
theorem cornerNode100_446 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (1,3) (6,0) := by
  exact checkMove (k:=2) big (5,3) (1,3) (6,0) (6,2) (1,3) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_443 big),⟨(cornerNode100_445 big),True.intro⟩⟩
theorem cornerNode100_447 {n : ℕ} (big : 17<n) : Win n 1 (4,2) (7,1) (3,0) := by
  simpa [Prod.swap] using (p189 big)
theorem cornerNode100_448 {n : ℕ} (big : 17<n) : Win n 1 (4,2) (7,1) (5,0) := by
  simpa [Prod.swap] using (p190 big)
theorem cornerNode100_449 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (7,1) (4,0) := by
  simpa [Prod.swap] using (p191 big)
theorem cornerNode100_450 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (7,9) (5,0) := by
  exact checkMove (k:=2) big (5,3) (7,9) (5,0) (5,3) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_449 big),True.intro⟩
theorem cornerNode100_452 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (7,1) (5,0) := by
  simpa [Prod.swap] using (p335 big)
theorem cornerNode100_453 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (7,9) (5,1) := by
  exact checkMove (k:=2) big (5,3) (7,9) (5,1) (5,3) (7,1) [(4,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_449 big),⟨(cornerNode100_452 big),True.intro⟩⟩
theorem cornerNode100_454 {n : ℕ} (big : 17<n) : Win n 1 (5,2) (7,9) (5,0) := by
  exact checkMove (k:=0) big (5,2) (7,9) (5,0) (5,2) (7,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_455 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (7,9) (6,0) := by
  exact checkMove (k:=1) big (5,3) (7,9) (6,0) (5,2) (7,9) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_454 big),True.intro⟩
theorem cornerNode100_456 {n : ℕ} (big : 17<n) : Win n 4 (5,3) (1,3) (6,1) := by
  exact checkMove (k:=3) big (5,3) (1,3) (6,1) (5,3) (7,9) [(5,0),(5,1),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_450 big),⟨(cornerNode100_453 big),⟨(liftBudget (cornerNode100_455 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_457 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (1,3) (5,1) := by
  exact checkMove (k:=4) big (5,4) (1,3) (5,1) (5,3) (1,3) [(4,1),(5,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_396 big),⟨(liftBudget (cornerNode100_441 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_446 big) (by decide : 3≤4)),⟨(cornerNode100_456 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_458 {n : ℕ} (big : 17<n) : Win n 1 (3,2) (5,4) (3,0) := by
  simpa [Prod.swap] using (p128 big)
theorem cornerNode100_459 {n : ℕ} (big : 17<n) : Win n 2 (3,2) (5,3) (4,0) := by
  simpa [Prod.swap] using (p129 big)
theorem cornerNode100_460 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (5,3) (3,0) := by
  simpa [Prod.swap] using (p130 big)
theorem cornerNode100_461 {n : ℕ} (big : 17<n) : Win n 1 (3,2) (5,3) (3,0) := by
  simpa [Prod.swap] using (p131 big)
theorem cornerNode100_463 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (5,3) (4,1) := by
  simpa [Prod.swap] using (swapWin (p1567 big))
theorem cornerNode100_464 {n : ℕ} (big : 17<n) : Win n 1 (7,2) (5,3) (7,0) := by
  exact checkMove (k:=0) big (7,2) (5,3) (7,0) (7,2) (2,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_467 {n : ℕ} (big : 17<n) : Win n 2 (7,2) (5,3) (6,0) := by
  simpa [Prod.swap] using (swapWin (p1571 big))
theorem cornerNode100_468 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (5,3) (7,0) := by
  simpa [Prod.swap] using (swapWin (p1572 big))
theorem cornerNode100_469 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (5,3) (6,1) := by
  simpa [Prod.swap] using (swapWin (p1573 big))
theorem cornerNode100_470 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (1,3) (5,2) := by
  exact checkMove (k:=4) big (5,4) (1,3) (5,2) (5,4) (5,3) [(4,1),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_463 big),⟨(cornerNode100_469 big),True.intro⟩⟩
theorem cornerNode100_471 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (1,3) (4,1) := by
  exact checkMove (k:=5) big (5,5) (1,3) (4,1) (5,4) (1,3) [(3,0),(3,2),(4,2),(5,0),(5,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_418 big),⟨(cornerNode100_419 big),⟨(cornerNode100_433 big),⟨(cornerNode100_438 big),⟨(cornerNode100_457 big),⟨(cornerNode100_470 big),True.intro⟩⟩⟩⟩⟩⟩
theorem cornerNode100_472 {n : ℕ} (big : 17<n) : Win n 1 (3,2) (1,4) (3,0) := by
  exact checkMove (k:=0) big (3,2) (1,4) (3,0) (3,2) (1,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_473 {n : ℕ} (big : 17<n) : Win n 2 (3,2) (1,3) (2,0) := by
  exact checkMove (k:=1) big (3,2) (1,3) (2,0) (3,2) (1,4) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_472 big),True.intro⟩
theorem cornerNode100_474 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (1,3) (3,0) := by
  exact checkMove (k:=2) big (4,3) (1,3) (3,0) (3,2) (1,3) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_473 big),True.intro⟩
theorem cornerNode100_475 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (1,3) (5,0) := by
  exact checkMove (k:=2) big (4,3) (1,3) (5,0) (5,2) (1,3) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_440 big),True.intro⟩
theorem cornerNode100_476 {n : ℕ} (big : 17<n) : Win n 1 (3,2) (6,1) (2,0) := by
  simpa [Prod.swap] using (p122 big)
theorem cornerNode100_477 {n : ℕ} (big : 17<n) : Win n 1 (3,2) (6,1) (4,0) := by
  simpa [Prod.swap] using (p123 big)
theorem cornerNode100_478 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (6,1) (3,0) := by
  simpa [Prod.swap] using (p124 big)
theorem cornerNode100_479 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (6,8) (4,0) := by
  exact checkMove (k:=2) big (4,3) (6,8) (4,0) (4,3) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_478 big),True.intro⟩
theorem cornerNode100_480 {n : ℕ} (big : 17<n) : Win n 1 (3,2) (6,1) (3,0) := by
  exact checkMove (k:=0) big (3,2) (6,1) (3,0) (3,2) (3,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_481 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (6,1) (4,0) := by
  exact checkMove (k:=1) big (4,3) (6,1) (4,0) (3,2) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_480 big),True.intro⟩
theorem cornerNode100_482 {n : ℕ} (big : 17<n) : Win n 3 (4,3) (6,8) (4,1) := by
  exact checkMove (k:=2) big (4,3) (6,8) (4,1) (4,3) (6,1) [(3,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_478 big),⟨(cornerNode100_481 big),True.intro⟩⟩
theorem cornerNode100_483 {n : ℕ} (big : 17<n) : Win n 1 (4,2) (6,8) (4,0) := by
  exact checkMove (k:=0) big (4,2) (6,8) (4,0) (4,2) (6,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_484 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (6,8) (5,0) := by
  exact checkMove (k:=1) big (4,3) (6,8) (5,0) (4,2) (6,8) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_483 big),True.intro⟩
theorem cornerNode100_485 {n : ℕ} (big : 17<n) : Win n 4 (4,3) (1,3) (5,1) := by
  exact checkMove (k:=3) big (4,3) (1,3) (5,1) (4,3) (6,8) [(4,0),(4,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_479 big),⟨(cornerNode100_482 big),⟨(liftBudget (cornerNode100_484 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_486 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (1,3) (4,1) := by
  exact checkMove (k:=4) big (5,4) (1,3) (4,1) (4,3) (1,3) [(3,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_474 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_475 big) (by decide : 3≤4)),⟨(cornerNode100_485 big),True.intro⟩⟩⟩
theorem cornerNode100_487 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (1,3) (4,2) := by
  exact checkMove (k:=5) big (5,5) (1,3) (4,2) (5,4) (1,3) [(3,2),(4,1),(5,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_419 big),⟨(cornerNode100_486 big),⟨(cornerNode100_457 big),⟨(cornerNode100_470 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_488 {n : ℕ} (big : 17<n) : Win n 7 (6,6) (1,3) (3,2) := by
  exact checkMove (k:=6) big (6,6) (1,3) (3,2) (5,5) (1,3) [(2,1),(4,1),(4,2)]
    (by decide) (by decide) ⟨(cornerNode100_398 big),⟨(cornerNode100_471 big),⟨(cornerNode100_487 big),True.intro⟩⟩⟩

#print axioms cornerNode100_488
end OMA.S_oeis_a225551.SolUpper100
