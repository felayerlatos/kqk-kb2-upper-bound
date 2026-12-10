import SolRing
import U100CornerPart00
import U100CornerPart01
import U100CornerPart02
import U100CornerPart03
import U100CornerPart04
import U100CornerPart05
import U100CornerPart06
import U100CornerPart07
import U100CornerPart08
import U100Track

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolHandoff.RingCert
set_option maxHeartbeats 3000000
set_option linter.unnecessarySeqFocus false

theorem cornerNode100_2239 {n : ℕ} (big : 17<n) : Win n 9 (5,7) (2,6) (3,3) := by
  exact checkMove (k:=8) big (5,7) (2,6) (3,3) (4,6) (2,6) [(3,2),(3,4),(4,2),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_2202 big),⟨(cornerNode100_2236 big),⟨(cornerNode100_2237 big),⟨(cornerNode100_2238 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2240 {n : ℕ} (big : 17<n) : Win n 1 (2,5) (5,3) (0,5) := by
  exact checkMove (k:=0) big (2,5) (5,3) (0,5) (2,5) (0,3) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2241 {n : ℕ} (big : 17<n) : Win n 2 (3,5) (5,3) (0,4) := by
  exact checkMove (k:=1) big (3,5) (5,3) (0,4) (2,5) (5,3) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_2240 big),True.intro⟩
theorem cornerNode100_2242 {n : ℕ} (big : 17<n) : Win n 3 (3,5) (5,3) (0,5) := by
  exact checkMove (k:=2) big (3,5) (5,3) (0,5) (3,5) (1,3) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_968 big),True.intro⟩
theorem cornerNode100_2243 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (5,3) (1,5) := by
  exact checkMove (k:=4) big (3,5) (5,3) (1,5) (3,5) (0,3) [(1,6)]
    (by decide) (by decide) ⟨(cornerNode100_2209 big),True.intro⟩
theorem cornerNode100_2244 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (5,3) (1,4) := by
  exact checkMove (k:=5) big (4,6) (5,3) (1,4) (3,5) (5,3) [(0,4),(0,5),(1,5)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2241 big) (by decide : 2≤5)),⟨(liftBudget (cornerNode100_2242 big) (by decide : 3≤5)),⟨(cornerNode100_2243 big),True.intro⟩⟩⟩
theorem cornerNode100_2245 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (5,3) (1,5) := by
  exact checkMove (k:=5) big (4,6) (5,3) (1,5) (4,6) (2,3) [(0,4),(0,6),(1,6)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2213 big) (by decide : 4≤5)),⟨(liftBudget (cornerNode100_2218 big) (by decide : 4≤5)),⟨(cornerNode100_2231 big),True.intro⟩⟩⟩
theorem cornerNode100_2246 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (5,3) (3,4) := by
  exact checkMove (k:=5) big (4,6) (5,3) (3,4) (3,6) (5,3) [(2,4)]
    (by decide) (by decide) ⟨(cornerNode100_1844 big),True.intro⟩
theorem cornerNode100_2247 {n : ℕ} (big : 17<n) : Win n 7 (5,7) (5,3) (2,4) := by
  exact checkMove (k:=6) big (5,7) (5,3) (2,4) (4,6) (5,3) [(1,4),(1,5),(2,5),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_2244 big),⟨(cornerNode100_2245 big),⟨(cornerNode100_2235 big),⟨(cornerNode100_2246 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2248 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (3,3) (0,4) := by
  exact checkMove (k:=4) big (4,6) (3,3) (0,4) (4,6) (2,3) [(1,5)]
    (by decide) (by decide) ⟨(cornerNode100_2234 big),True.intro⟩
theorem cornerNode100_2249 {n : ℕ} (big : 17<n) : Win n 4 (4,6) (1,3) (0,6) := by
  simpa [Prod.swap] using (liftBudget (swapWin (p1122 big)) (by decide : 3≤4))
theorem cornerNode100_2250 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (3,3) (0,5) := by
  exact checkMove (k:=4) big (4,6) (3,3) (0,5) (4,6) (1,3) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_2249 big),True.intro⟩
theorem cornerNode100_2251 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (3,3) (2,5) := by
  exact checkMove (k:=4) big (4,6) (3,3) (2,5) (3,7) (3,3) [(1,4),(1,6)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1160 big) (by decide : 3≤4)),⟨(cornerNode100_1148 big),True.intro⟩⟩
theorem cornerNode100_2252 {n : ℕ} (big : 17<n) : Win n 6 (5,7) (3,3) (1,4) := by
  exact checkMove (k:=5) big (5,7) (3,3) (1,4) (4,6) (3,3) [(0,4),(0,5),(2,5)]
    (by decide) (by decide) ⟨(cornerNode100_2248 big),⟨(cornerNode100_2250 big),⟨(cornerNode100_2251 big),True.intro⟩⟩⟩
theorem cornerNode100_2253 {n : ℕ} (big : 17<n) : Win n 6 (5,7) (3,3) (1,6) := by
  exact checkMove (k:=5) big (5,7) (3,3) (1,6) (4,7) (3,3) [(0,5),(0,7),(1,7),(2,5),(2,6),(2,7)]
    (by decide) (by decide) ⟨(cornerNode100_1130 big),⟨(cornerNode100_1137 big),⟨(cornerNode100_1159 big),⟨(cornerNode100_1161 big),⟨(cornerNode100_1174 big),⟨(cornerNode100_1186 big),True.intro⟩⟩⟩⟩⟩⟩
theorem cornerNode100_2254 {n : ℕ} (big : 17<n) : Win n 6 (5,7) (3,3) (2,6) := by
  exact checkMove (k:=5) big (5,7) (3,3) (2,6) (4,7) (3,3) [(1,6),(1,7),(2,5),(2,7)]
    (by decide) (by decide) ⟨(cornerNode100_1197 big),⟨(cornerNode100_1159 big),⟨(cornerNode100_1161 big),⟨(cornerNode100_1186 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2255 {n : ℕ} (big : 17<n) : Win n 7 (5,7) (5,3) (2,5) := by
  exact checkMove (k:=6) big (5,7) (5,3) (2,5) (5,7) (3,3) [(1,4),(1,6),(2,6)]
    (by decide) (by decide) ⟨(cornerNode100_2252 big),⟨(cornerNode100_2253 big),⟨(cornerNode100_2254 big),True.intro⟩⟩⟩
theorem cornerNode100_2256 {n : ℕ} (big : 17<n) : Win n 6 (4,7) (5,3) (3,4) := by
  exact checkMove (k:=5) big (4,7) (5,3) (3,4) (3,6) (5,3) [(2,4)]
    (by decide) (by decide) ⟨(cornerNode100_1844 big),True.intro⟩
theorem cornerNode100_2257 {n : ℕ} (big : 17<n) : Win n 7 (5,7) (5,3) (4,5) := by
  exact checkMove (k:=6) big (5,7) (5,3) (4,5) (4,7) (5,3) [(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_2256 big),True.intro⟩
theorem cornerNode100_2258 {n : ℕ} (big : 17<n) : Win n 8 (5,7) (2,6) (3,4) := by
  exact checkMove (k:=7) big (5,7) (2,6) (3,4) (5,7) (5,3) [(2,4),(2,5),(4,5)]
    (by decide) (by decide) ⟨(cornerNode100_2247 big),⟨(cornerNode100_2255 big),⟨(cornerNode100_2257 big),True.intro⟩⟩⟩
theorem cornerNode100_2259 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (7,1) (1,0) := by
  exact checkMove (k:=0) big (1,2) (7,1) (1,0) (1,2) (1,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2260 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (7,1) (0,0) := by
  exact checkMove (k:=1) big (2,3) (7,1) (0,0) (1,2) (7,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_2259 big),True.intro⟩
theorem cornerNode100_2261 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (7,1) (2,0) := by
  exact checkMove (k:=1) big (2,3) (7,1) (2,0) (2,2) (7,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1535 big),⟨(cornerNode100_1536 big),True.intro⟩⟩
theorem cornerNode100_2262 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (7,1) (1,0) := by
  exact checkMove (k:=2) big (3,4) (7,1) (1,0) (2,3) (7,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_2260 big),⟨(cornerNode100_2261 big),True.intro⟩⟩
theorem cornerNode100_2263 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (7,1) (0,0) := by
  exact checkMove (k:=3) big (4,5) (7,1) (0,0) (3,4) (7,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_2262 big),True.intro⟩
theorem cornerNode100_2264 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (7,1) (3,0) := by
  exact checkMove (k:=2) big (3,4) (7,1) (3,0) (3,3) (7,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1541 big),⟨(cornerNode100_552 big),True.intro⟩⟩
theorem cornerNode100_2265 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (7,1) (2,0) := by
  exact checkMove (k:=3) big (4,5) (7,1) (2,0) (3,4) (7,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_2262 big),⟨(cornerNode100_2264 big),True.intro⟩⟩
theorem cornerNode100_2266 {n : ℕ} (big : 17<n) : Win n 5 (5,6) (7,1) (1,0) := by
  exact checkMove (k:=4) big (5,6) (7,1) (1,0) (4,5) (7,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_2263 big),⟨(cornerNode100_2265 big),True.intro⟩⟩
theorem cornerNode100_2267 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (7,1) (5,0) := by
  exact checkMove (k:=2) big (3,4) (7,1) (5,0) (3,3) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_552 big),True.intro⟩
theorem cornerNode100_2268 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (7,1) (4,0) := by
  exact checkMove (k:=3) big (4,5) (7,1) (4,0) (3,4) (7,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2264 big),⟨(cornerNode100_2267 big),True.intro⟩⟩
theorem cornerNode100_2269 {n : ℕ} (big : 17<n) : Win n 5 (5,6) (7,1) (3,0) := by
  exact checkMove (k:=4) big (5,6) (7,1) (3,0) (4,5) (7,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2265 big),⟨(cornerNode100_2268 big),True.intro⟩⟩
theorem cornerNode100_2270 {n : ℕ} (big : 17<n) : Win n 6 (6,7) (7,1) (2,0) := by
  exact checkMove (k:=5) big (6,7) (7,1) (2,0) (5,6) (7,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_2266 big),⟨(cornerNode100_2269 big),True.intro⟩⟩
theorem cornerNode100_2271 {n : ℕ} (big : 17<n) : Win n 5 (5,6) (7,1) (5,0) := by
  exact checkMove (k:=4) big (5,6) (7,1) (5,0) (4,5) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2268 big),True.intro⟩
theorem cornerNode100_2272 {n : ℕ} (big : 17<n) : Win n 6 (6,7) (7,1) (4,0) := by
  exact checkMove (k:=5) big (6,7) (7,1) (4,0) (5,6) (7,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2269 big),⟨(cornerNode100_2271 big),True.intro⟩⟩
theorem cornerNode100_2273 {n : ℕ} (big : 17<n) : Win n 7 (6,7) (2,6) (3,0) := by
  exact checkMove (k:=6) big (6,7) (2,6) (3,0) (6,7) (7,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2270 big),⟨(cornerNode100_2272 big),True.intro⟩⟩
theorem cornerNode100_2274 {n : ℕ} (big : 17<n) : Win n 5 (5,6) (3,1) (1,0) := by
  exact checkMove (k:=4) big (5,6) (3,1) (1,0) (4,5) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_346 big),True.intro⟩
theorem cornerNode100_2275 {n : ℕ} (big : 17<n) : Win n 6 (6,7) (3,1) (0,0) := by
  exact checkMove (k:=5) big (6,7) (3,1) (0,0) (5,6) (3,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_2274 big),True.intro⟩
theorem cornerNode100_2276 {n : ℕ} (big : 17<n) : Win n 7 (6,7) (4,1) (1,0) := by
  exact checkMove (k:=6) big (6,7) (4,1) (1,0) (6,7) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_2275 big),True.intro⟩
theorem cornerNode100_2277 {n : ℕ} (big : 17<n) : Win n 8 (6,7) (4,4) (2,0) := by
  exact checkMove (k:=7) big (6,7) (4,4) (2,0) (6,7) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_2276 big),True.intro⟩
theorem cornerNode100_2278 {n : ℕ} (big : 17<n) : Win n 7 (6,7) (3,3) (1,0) := by
  exact checkMove (k:=6) big (6,7) (3,3) (1,0) (6,7) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_2275 big),True.intro⟩
theorem cornerNode100_2279 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (1,3) (0,1) := by
  exact checkMove (k:=3) big (4,5) (1,3) (0,1) (3,4) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_337 big),True.intro⟩
theorem cornerNode100_2280 {n : ℕ} (big : 17<n) : Win n 5 (5,6) (1,3) (0,0) := by
  exact checkMove (k:=4) big (5,6) (1,3) (0,0) (4,5) (1,3) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_2279 big),True.intro⟩
theorem cornerNode100_2281 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (3,3) (0,1) := by
  exact checkMove (k:=5) big (5,6) (3,3) (0,1) (5,6) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_2280 big),True.intro⟩
theorem cornerNode100_2282 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (3,3) (0,2) := by
  exact checkMove (k:=5) big (5,6) (3,3) (0,2) (4,5) (3,3) [(0,1),(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_334 big),⟨(cornerNode100_356 big),True.intro⟩⟩
theorem cornerNode100_2283 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (3,3) (2,1) := by
  exact checkMove (k:=5) big (5,6) (3,3) (2,1) (4,5) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_347 big),⟨(cornerNode100_356 big),⟨(cornerNode100_357 big),True.intro⟩⟩⟩
theorem cornerNode100_2284 {n : ℕ} (big : 17<n) : Win n 7 (6,7) (3,3) (1,2) := by
  exact checkMove (k:=6) big (6,7) (3,3) (1,2) (5,6) (3,3) [(0,1),(0,2),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_2281 big),⟨(cornerNode100_2282 big),⟨(cornerNode100_2283 big),True.intro⟩⟩⟩
theorem cornerNode100_2285 {n : ℕ} (big : 17<n) : Win n 7 (6,7) (3,3) (2,0) := by
  exact checkMove (k:=6) big (6,7) (3,3) (2,0) (5,6) (3,3) [(1,0),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_331 big),⟨(cornerNode100_2283 big),True.intro⟩⟩
theorem cornerNode100_2286 {n : ℕ} (big : 17<n) : Win n 8 (6,7) (4,4) (2,1) := by
  exact checkMove (k:=7) big (6,7) (4,4) (2,1) (6,7) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_2278 big),⟨(cornerNode100_2284 big),⟨(cornerNode100_2285 big),True.intro⟩⟩⟩
theorem cornerNode100_2287 {n : ℕ} (big : 17<n) : Win n 6 (6,7) (2,1) (5,0) := by
  exact checkMove (k:=5) big (6,7) (2,1) (5,0) (5,6) (2,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_2111 big),⟨(cornerNode100_2119 big),True.intro⟩⟩
theorem cornerNode100_2288 {n : ℕ} (big : 17<n) : Win n 7 (6,7) (1,1) (4,0) := by
  exact checkMove (k:=6) big (6,7) (1,1) (4,0) (6,7) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2287 big),True.intro⟩
theorem cornerNode100_2289 {n : ℕ} (big : 17<n) : Win n 8 (6,7) (4,4) (3,0) := by
  exact checkMove (k:=7) big (6,7) (4,4) (3,0) (6,7) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2288 big),True.intro⟩
theorem cornerNode100_2290 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (4,4) (2,1) := by
  exact checkMove (k:=6) big (5,6) (4,4) (2,1) (5,6) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_331 big),⟨(cornerNode100_342 big),⟨(cornerNode100_348 big),True.intro⟩⟩⟩
theorem cornerNode100_2291 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (4,4) (1,2) := by
  exact checkMove (k:=5) big (4,5) (4,4) (1,2) (4,5) (3,3) [(0,1),(0,2),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_334 big),⟨(cornerNode100_339 big),⟨(cornerNode100_341 big),True.intro⟩⟩⟩
theorem cornerNode100_2292 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (4,4) (0,2) := by
  exact checkMove (k:=4) big (3,5) (4,4) (0,2) (3,5) (1,4) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_2169 big),True.intro⟩
theorem cornerNode100_2293 {n : ℕ} (big : 17<n) : Win n 3 (3,5) (4,4) (0,3) := by
  exact checkMove (k:=2) big (3,5) (4,4) (0,3) (3,5) (1,1) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_274 big),True.intro⟩
theorem cornerNode100_2294 {n : ℕ} (big : 17<n) : Win n 1 (2,4) (4,1) (0,3) := by
  exact checkMove (k:=0) big (2,4) (4,1) (0,3) (2,4) (0,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2295 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (4,1) (0,2) := by
  exact checkMove (k:=3) big (3,5) (4,1) (0,2) (2,4) (4,1) [(0,3),(1,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2294 big) (by decide : 1≤3)),⟨(cornerNode100_831 big),True.intro⟩⟩
theorem cornerNode100_2296 {n : ℕ} (big : 17<n) : Win n 3 (3,5) (4,1) (0,3) := by
  exact checkMove (k:=2) big (3,5) (4,1) (0,3) (3,5) (1,1) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_274 big),True.intro⟩
theorem cornerNode100_2297 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (4,1) (1,3) := by
  exact checkMove (k:=3) big (3,5) (4,1) (1,3) (3,5) (3,2) [(0,3),(0,4)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_297 big) (by decide : 2≤3)),⟨(cornerNode100_299 big),True.intro⟩⟩
theorem cornerNode100_2298 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (4,4) (1,2) := by
  exact checkMove (k:=4) big (3,5) (4,4) (1,2) (3,5) (4,1) [(0,2),(0,3),(1,3),(2,2)]
    (by decide) (by decide) ⟨(cornerNode100_2295 big),⟨(liftBudget (cornerNode100_2296 big) (by decide : 3≤4)),⟨(cornerNode100_2297 big),⟨(cornerNode100_977 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2299 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (4,4) (1,3) := by
  exact checkMove (k:=5) big (4,5) (4,4) (1,3) (3,5) (4,4) [(0,2),(0,3),(1,2),(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_2292 big),⟨(liftBudget (cornerNode100_2293 big) (by decide : 3≤5)),⟨(cornerNode100_2298 big),⟨(cornerNode100_2186 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2300 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (4,4) (2,3) := by
  exact checkMove (k:=6) big (5,6) (4,4) (2,3) (4,5) (4,4) [(1,2),(1,3),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_2291 big),⟨(cornerNode100_2299 big),⟨(cornerNode100_1900 big),True.intro⟩⟩⟩
theorem cornerNode100_2301 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (4,1) (0,0) := by
  exact checkMove (k:=2) big (3,4) (4,1) (0,0) (2,3) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1872 big),True.intro⟩
theorem cornerNode100_2302 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (4,1) (2,0) := by
  exact checkMove (k:=2) big (3,4) (4,1) (2,0) (2,3) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1872 big),True.intro⟩
theorem cornerNode100_2303 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (4,1) (1,0) := by
  exact checkMove (k:=3) big (4,5) (4,1) (1,0) (3,4) (4,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_2301 big),⟨(cornerNode100_2302 big),True.intro⟩⟩
theorem cornerNode100_2304 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (4,4) (2,0) := by
  exact checkMove (k:=4) big (4,5) (4,4) (2,0) (4,5) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_2303 big),True.intro⟩
theorem cornerNode100_2305 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (4,4) (2,1) := by
  exact checkMove (k:=5) big (4,5) (4,4) (2,1) (4,5) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_347 big),⟨(cornerNode100_356 big),⟨(cornerNode100_357 big),True.intro⟩⟩⟩
theorem cornerNode100_2306 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (1,1) (4,0) := by
  exact checkMove (k:=3) big (4,5) (1,1) (4,0) (4,4) (1,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_399 big),⟨(cornerNode100_404 big),True.intro⟩⟩
theorem cornerNode100_2307 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (4,4) (3,0) := by
  exact checkMove (k:=5) big (4,5) (4,4) (3,0) (4,5) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2306 big) (by decide : 4≤5)),True.intro⟩
theorem cornerNode100_2308 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (4,4) (3,1) := by
  exact checkMove (k:=6) big (5,6) (4,4) (3,1) (4,5) (4,4) [(2,0),(2,1),(3,0),(3,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2304 big) (by decide : 5≤6)),⟨(cornerNode100_2305 big),⟨(cornerNode100_2307 big),⟨(cornerNode100_1900 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2309 {n : ℕ} (big : 17<n) : Win n 8 (6,7) (4,4) (3,2) := by
  exact checkMove (k:=7) big (6,7) (4,4) (3,2) (5,6) (4,4) [(2,1),(2,3),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_2290 big),⟨(cornerNode100_2300 big),⟨(cornerNode100_2308 big),True.intro⟩⟩⟩
theorem cornerNode100_2310 {n : ℕ} (big : 17<n) : Win n 9 (6,7) (2,6) (3,1) := by
  exact checkMove (k:=8) big (6,7) (2,6) (3,1) (6,7) (4,4) [(2,0),(2,1),(3,0),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_2277 big),⟨(cornerNode100_2286 big),⟨(cornerNode100_2289 big),⟨(cornerNode100_2309 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2311 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (2,4) (0,1) := by
  exact checkMove (k:=5) big (5,6) (2,4) (0,1) (5,6) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_2280 big),True.intro⟩
theorem cornerNode100_2312 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (2,4) (1,2) := by
  exact checkMove (k:=4) big (4,5) (2,4) (1,2) (3,4) (2,4) [(0,1),(0,3),(1,1)]
    (by decide) (by decide) ⟨(cornerNode100_2141 big),⟨(cornerNode100_2143 big),⟨(cornerNode100_2152 big),True.intro⟩⟩⟩
theorem cornerNode100_2313 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (2,4) (0,3) := by
  exact checkMove (k:=5) big (5,6) (2,4) (0,3) (4,5) (2,4) [(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_2312 big),True.intro⟩
theorem cornerNode100_2314 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (2,4) (0,0) := by
  exact checkMove (k:=4) big (4,5) (2,4) (0,0) (4,5) (1,3) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_2279 big),True.intro⟩
theorem cornerNode100_2315 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (2,4) (0,1) := by
  exact checkMove (k:=4) big (4,5) (2,4) (0,1) (4,5) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_333 big),True.intro⟩
theorem cornerNode100_2316 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (2,4) (1,0) := by
  exact checkMove (k:=4) big (4,5) (2,4) (1,0) (4,5) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_320 big),⟨(cornerNode100_322 big),True.intro⟩⟩
theorem cornerNode100_2317 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (2,4) (1,1) := by
  exact checkMove (k:=5) big (5,6) (2,4) (1,1) (4,5) (2,4) [(0,0),(0,1),(1,0),(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_2314 big),⟨(cornerNode100_2315 big),⟨(cornerNode100_2316 big),⟨(cornerNode100_2312 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2318 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (4,4) (1,2) := by
  exact checkMove (k:=6) big (5,6) (4,4) (1,2) (5,6) (2,4) [(0,1),(0,3),(1,1)]
    (by decide) (by decide) ⟨(cornerNode100_2311 big),⟨(cornerNode100_2313 big),⟨(cornerNode100_2317 big),True.intro⟩⟩⟩
theorem cornerNode100_2319 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (1,4) (0,1) := by
  exact checkMove (k:=4) big (4,5) (1,4) (0,1) (4,5) (1,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_333 big),True.intro⟩
theorem cornerNode100_2320 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (4,4) (0,2) := by
  exact checkMove (k:=5) big (4,5) (4,4) (0,2) (4,5) (1,4) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_2319 big),True.intro⟩
theorem cornerNode100_2321 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (4,4) (0,3) := by
  exact checkMove (k:=4) big (4,5) (4,4) (0,3) (4,5) (1,1) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_1037 big),True.intro⟩
theorem cornerNode100_2322 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (4,4) (1,3) := by
  exact checkMove (k:=6) big (5,6) (4,4) (1,3) (4,5) (4,4) [(0,2),(0,3),(1,2),(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_2320 big),⟨(liftBudget (cornerNode100_2321 big) (by decide : 5≤6)),⟨(cornerNode100_2291 big),⟨(cornerNode100_1894 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2323 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (4,4) (3,2) := by
  exact checkMove (k:=6) big (5,6) (4,4) (3,2) (4,5) (4,4) [(2,1),(2,3),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_2305 big),⟨(cornerNode100_1894 big),⟨(cornerNode100_1956 big),True.intro⟩⟩⟩
theorem cornerNode100_2324 {n : ℕ} (big : 17<n) : Win n 8 (6,7) (4,4) (2,3) := by
  exact checkMove (k:=7) big (6,7) (4,4) (2,3) (5,6) (4,4) [(1,2),(1,3),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_2318 big),⟨(cornerNode100_2322 big),⟨(cornerNode100_2323 big),True.intro⟩⟩⟩
theorem cornerNode100_2325 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (4,1) (1,0) := by
  exact checkMove (k:=5) big (5,6) (4,1) (1,0) (5,6) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_330 big),True.intro⟩
theorem cornerNode100_2326 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (4,4) (2,0) := by
  exact checkMove (k:=6) big (5,6) (4,4) (2,0) (5,6) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_2325 big),True.intro⟩
theorem cornerNode100_2327 {n : ℕ} (big : 17<n) : Win n 6 (5,6) (4,4) (3,0) := by
  exact checkMove (k:=5) big (5,6) (4,4) (3,0) (5,6) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1020 big),True.intro⟩
theorem cornerNode100_2328 {n : ℕ} (big : 17<n) : Win n 8 (6,7) (4,4) (3,1) := by
  exact checkMove (k:=7) big (6,7) (4,4) (3,1) (5,6) (4,4) [(2,0),(2,1),(3,0),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_2326 big),⟨(cornerNode100_2290 big),⟨(liftBudget (cornerNode100_2327 big) (by decide : 6≤7)),⟨(cornerNode100_2323 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2329 {n : ℕ} (big : 17<n) : Win n 9 (6,7) (2,6) (3,2) := by
  exact checkMove (k:=8) big (6,7) (2,6) (3,2) (6,7) (4,4) [(2,1),(2,3),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_2286 big),⟨(cornerNode100_2324 big),⟨(cornerNode100_2328 big),True.intro⟩⟩⟩
theorem cornerNode100_2330 {n : ℕ} (big : 17<n) : Win n 8 (5,6) (2,6) (3,2) := by
  exact checkMove (k:=7) big (5,6) (2,6) (3,2) (5,6) (4,4) [(2,1),(2,3),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_2290 big),⟨(cornerNode100_2300 big),⟨(cornerNode100_2308 big),True.intro⟩⟩⟩
theorem cornerNode100_2331 {n : ℕ} (big : 17<n) : Win n 2 (3,4) (5,3) (0,4) := by
  exact checkMove (k:=1) big (3,4) (5,3) (0,4) (2,5) (5,3) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_2240 big),True.intro⟩
theorem cornerNode100_2332 {n : ℕ} (big : 17<n) : Win n 2 (3,4) (1,7) (0,4) := by
  simpa [Prod.swap] using (p1234 big)
theorem cornerNode100_2333 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (5,3) (0,5) := by
  exact checkMove (k:=2) big (3,4) (5,3) (0,5) (3,4) (1,7) [(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_2332 big),True.intro⟩
theorem cornerNode100_2335 {n : ℕ} (big : 17<n) : Win n 2 (3,4) (1,7) (0,5) := by
  simpa [Prod.swap] using (p1235 big)
theorem cornerNode100_2336 {n : ℕ} (big : 17<n) : Win n 3 (3,4) (5,3) (1,5) := by
  exact checkMove (k:=2) big (3,4) (5,3) (1,5) (3,4) (1,7) [(0,4),(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_2332 big),⟨(cornerNode100_2335 big),True.intro⟩⟩
theorem cornerNode100_2337 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (5,3) (1,4) := by
  exact checkMove (k:=3) big (4,5) (5,3) (1,4) (3,4) (5,3) [(0,4),(0,5),(1,5)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2331 big) (by decide : 2≤3)),⟨(cornerNode100_2333 big),⟨(cornerNode100_2336 big),True.intro⟩⟩⟩
theorem cornerNode100_2338 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (2,3) (0,4) := by
  exact checkMove (k:=3) big (4,5) (2,3) (0,4) (3,5) (2,3) [(1,5)]
    (by decide) (by decide) ⟨(cornerNode100_2212 big),True.intro⟩
theorem cornerNode100_2343 {n : ℕ} (big : 17<n) : Win n 3 (4,5) (1,9) (0,6) := by
  simpa [Prod.swap] using (p1260 big)
theorem cornerNode100_2344 {n : ℕ} (big : 17<n) : Win n 4 (4,5) (1,4) (0,7) := by
  exact checkMove (k:=3) big (4,5) (1,4) (0,7) (4,5) (1,9) [(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_2343 big),True.intro⟩
theorem cornerNode100_2345 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (2,3) (0,6) := by
  exact checkMove (k:=4) big (4,5) (2,3) (0,6) (4,5) (1,4) [(0,7)]
    (by decide) (by decide) ⟨(cornerNode100_2344 big),True.intro⟩
theorem cornerNode100_2346 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (2,3) (1,6) := by
  exact checkMove (k:=4) big (4,5) (2,3) (1,6) (3,6) (2,3) [(0,6),(0,7),(1,5),(1,7)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1119 big) (by decide : 3≤4)),⟨(cornerNode100_2220 big),⟨(liftBudget (cornerNode100_2221 big) (by decide : 3≤4)),⟨(cornerNode100_2230 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2347 {n : ℕ} (big : 17<n) : Win n 6 (4,5) (5,3) (1,5) := by
  exact checkMove (k:=5) big (4,5) (5,3) (1,5) (4,5) (2,3) [(0,4),(0,6),(1,6)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2338 big) (by decide : 4≤5)),⟨(cornerNode100_2345 big),⟨(cornerNode100_2346 big),True.intro⟩⟩⟩
theorem cornerNode100_2348 {n : ℕ} (big : 17<n) : Win n 5 (4,5) (5,3) (2,5) := by
  exact checkMove (k:=4) big (4,5) (5,3) (2,5) (4,5) (3,5) [(1,4),(1,6)]
    (by decide) (by decide) ⟨(cornerNode100_1095 big),⟨(cornerNode100_1101 big),True.intro⟩⟩
theorem cornerNode100_2349 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (5,3) (2,4) := by
  exact checkMove (k:=6) big (5,6) (5,3) (2,4) (4,5) (5,3) [(1,4),(1,5),(2,5)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2337 big) (by decide : 4≤6)),⟨(cornerNode100_2347 big),⟨(liftBudget (cornerNode100_2348 big) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem cornerNode100_2350 {n : ℕ} (big : 17<n) : Win n 7 (5,6) (5,3) (2,5) := by
  exact checkMove (k:=6) big (5,6) (5,3) (2,5) (5,6) (3,3) [(1,4),(1,6),(2,6)]
    (by decide) (by decide) ⟨(cornerNode100_1125 big),⟨(cornerNode100_1187 big),⟨(cornerNode100_1198 big),True.intro⟩⟩⟩
theorem cornerNode100_2351 {n : ℕ} (big : 17<n) : Win n 8 (5,6) (2,6) (3,4) := by
  exact checkMove (k:=7) big (5,6) (2,6) (3,4) (5,6) (5,3) [(2,4),(2,5)]
    (by decide) (by decide) ⟨(cornerNode100_2349 big),⟨(cornerNode100_2350 big),True.intro⟩⟩
theorem cornerNode100_2352 {n : ℕ} (big : 17<n) : Win n 8 (5,6) (2,6) (4,2) := by
  exact checkMove (k:=7) big (5,6) (2,6) (4,2) (4,5) (2,6) [(3,1),(3,2),(3,3),(4,1),(4,3),(5,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_1856 big),⟨(cornerNode100_1893 big),⟨(cornerNode100_1901 big),⟨(cornerNode100_1919 big),⟨(cornerNode100_1923 big),⟨(cornerNode100_1942 big),⟨(cornerNode100_1950 big),True.intro⟩⟩⟩⟩⟩⟩⟩
theorem cornerNode100_2353 {n : ℕ} (big : 17<n) : Win n 8 (5,6) (2,6) (4,3) := by
  exact checkMove (k:=7) big (5,6) (2,6) (4,3) (4,5) (2,6) [(3,2),(3,3),(4,2),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_1893 big),⟨(cornerNode100_1901 big),⟨(cornerNode100_1961 big),⟨(cornerNode100_1950 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2354 {n : ℕ} (big : 17<n) : Win n 9 (6,7) (2,6) (3,3) := by
  exact checkMove (k:=8) big (6,7) (2,6) (3,3) (5,6) (2,6) [(3,2),(3,4),(4,2),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_2330 big),⟨(cornerNode100_2351 big),⟨(cornerNode100_2352 big),⟨(cornerNode100_2353 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2355 {n : ℕ} (big : 17<n) : Win n 8 (5,6) (2,6) (3,3) := by
  exact checkMove (k:=7) big (5,6) (2,6) (3,3) (4,5) (2,6) [(3,2),(4,2),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_1893 big),⟨(cornerNode100_1961 big),⟨(cornerNode100_1923 big),True.intro⟩⟩⟩
theorem cornerNode100_2356 {n : ℕ} (big : 17<n) : Win n 9 (6,7) (2,6) (3,4) := by
  exact checkMove (k:=8) big (6,7) (2,6) (3,4) (5,6) (2,6) [(3,3),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_2355 big),⟨(cornerNode100_2353 big),True.intro⟩⟩
theorem cornerNode100_2357 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (7,1) (0,0) := by
  exact checkMove (k:=1) big (3,3) (7,1) (0,0) (2,2) (7,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1535 big),True.intro⟩
theorem cornerNode100_2358 {n : ℕ} (big : 17<n) : Win n 3 (4,4) (7,1) (1,0) := by
  exact checkMove (k:=2) big (4,4) (7,1) (1,0) (3,3) (7,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_2357 big),⟨(cornerNode100_1541 big),True.intro⟩⟩
theorem cornerNode100_2359 {n : ℕ} (big : 17<n) : Win n 4 (5,5) (7,1) (0,0) := by
  exact checkMove (k:=3) big (5,5) (7,1) (0,0) (4,4) (7,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_2358 big),True.intro⟩
theorem cornerNode100_2360 {n : ℕ} (big : 17<n) : Win n 3 (4,4) (7,1) (3,0) := by
  exact checkMove (k:=2) big (4,4) (7,1) (3,0) (3,3) (7,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1541 big),⟨(cornerNode100_552 big),True.intro⟩⟩
theorem cornerNode100_2361 {n : ℕ} (big : 17<n) : Win n 4 (5,5) (7,1) (2,0) := by
  exact checkMove (k:=3) big (5,5) (7,1) (2,0) (4,4) (7,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_2358 big),⟨(cornerNode100_2360 big),True.intro⟩⟩
theorem cornerNode100_2362 {n : ℕ} (big : 17<n) : Win n 5 (6,6) (7,1) (1,0) := by
  exact checkMove (k:=4) big (6,6) (7,1) (1,0) (5,5) (7,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_2359 big),⟨(cornerNode100_2361 big),True.intro⟩⟩
theorem cornerNode100_2363 {n : ℕ} (big : 17<n) : Win n 3 (4,4) (7,1) (5,0) := by
  exact checkMove (k:=2) big (4,4) (7,1) (5,0) (3,3) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_552 big),True.intro⟩
theorem cornerNode100_2364 {n : ℕ} (big : 17<n) : Win n 4 (5,5) (7,1) (4,0) := by
  exact checkMove (k:=3) big (5,5) (7,1) (4,0) (4,4) (7,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2360 big),⟨(cornerNode100_2363 big),True.intro⟩⟩
theorem cornerNode100_2365 {n : ℕ} (big : 17<n) : Win n 5 (6,6) (7,1) (3,0) := by
  exact checkMove (k:=4) big (6,6) (7,1) (3,0) (5,5) (7,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2361 big),⟨(cornerNode100_2364 big),True.intro⟩⟩
theorem cornerNode100_2366 {n : ℕ} (big : 17<n) : Win n 6 (7,7) (7,1) (2,0) := by
  exact checkMove (k:=5) big (7,7) (7,1) (2,0) (6,6) (7,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_2362 big),⟨(cornerNode100_2365 big),True.intro⟩⟩
theorem cornerNode100_2367 {n : ℕ} (big : 17<n) : Win n 5 (6,6) (7,1) (5,0) := by
  exact checkMove (k:=4) big (6,6) (7,1) (5,0) (5,5) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2364 big),True.intro⟩
theorem cornerNode100_2368 {n : ℕ} (big : 17<n) : Win n 6 (7,7) (7,1) (4,0) := by
  exact checkMove (k:=5) big (7,7) (7,1) (4,0) (6,6) (7,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2365 big),⟨(cornerNode100_2367 big),True.intro⟩⟩
theorem cornerNode100_2369 {n : ℕ} (big : 17<n) : Win n 7 (7,7) (2,6) (3,0) := by
  exact checkMove (k:=6) big (7,7) (2,6) (3,0) (7,7) (7,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2366 big),⟨(cornerNode100_2368 big),True.intro⟩⟩
theorem cornerNode100_2370 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (1,4) (0,1) := by
  exact checkMove (k:=0) big (2,2) (1,4) (0,1) (2,2) (1,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2371 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (1,4) (0,0) := by
  exact checkMove (k:=1) big (3,3) (1,4) (0,0) (2,2) (1,4) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_2370 big),True.intro⟩
theorem cornerNode100_2372 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (1,4) (0,2) := by
  exact checkMove (k:=1) big (3,3) (1,4) (0,2) (2,2) (1,4) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_2370 big),True.intro⟩
theorem cornerNode100_2373 {n : ℕ} (big : 17<n) : Win n 3 (4,4) (1,4) (0,1) := by
  exact checkMove (k:=2) big (4,4) (1,4) (0,1) (3,3) (1,4) [(0,0),(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_2371 big),⟨(cornerNode100_2372 big),True.intro⟩⟩
theorem cornerNode100_2374 {n : ℕ} (big : 17<n) : Win n 4 (5,5) (1,4) (0,0) := by
  exact checkMove (k:=3) big (5,5) (1,4) (0,0) (4,4) (1,4) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_2373 big),True.intro⟩
theorem cornerNode100_2375 {n : ℕ} (big : 17<n) : Win n 4 (5,5) (1,4) (0,2) := by
  exact checkMove (k:=3) big (5,5) (1,4) (0,2) (4,4) (1,4) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_2373 big),True.intro⟩
theorem cornerNode100_2376 {n : ℕ} (big : 17<n) : Win n 5 (6,6) (1,4) (0,1) := by
  exact checkMove (k:=4) big (6,6) (1,4) (0,1) (5,5) (1,4) [(0,0),(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_2374 big),⟨(cornerNode100_2375 big),True.intro⟩⟩
theorem cornerNode100_2377 {n : ℕ} (big : 17<n) : Win n 6 (6,6) (3,2) (0,0) := by
  exact checkMove (k:=5) big (6,6) (3,2) (0,0) (6,6) (1,4) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_2376 big),True.intro⟩
theorem cornerNode100_2378 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (1,4) (0,1) := by
  exact checkMove (k:=1) big (3,3) (1,4) (0,1) (2,2) (1,4) [(0,0),(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_2164 big),⟨(cornerNode100_2165 big),True.intro⟩⟩
theorem cornerNode100_2379 {n : ℕ} (big : 17<n) : Win n 3 (4,4) (1,4) (0,0) := by
  exact checkMove (k:=2) big (4,4) (1,4) (0,0) (3,3) (1,4) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_2378 big),True.intro⟩
theorem cornerNode100_2380 {n : ℕ} (big : 17<n) : Win n 3 (4,4) (1,4) (0,2) := by
  exact checkMove (k:=2) big (4,4) (1,4) (0,2) (3,3) (1,4) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_2378 big),True.intro⟩
theorem cornerNode100_2381 {n : ℕ} (big : 17<n) : Win n 4 (5,5) (1,4) (0,1) := by
  exact checkMove (k:=3) big (5,5) (1,4) (0,1) (4,4) (1,4) [(0,0),(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_2379 big),⟨(cornerNode100_2380 big),True.intro⟩⟩
theorem cornerNode100_2382 {n : ℕ} (big : 17<n) : Win n 5 (5,5) (3,2) (0,0) := by
  exact checkMove (k:=4) big (5,5) (3,2) (0,0) (5,5) (1,4) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_2381 big),True.intro⟩
theorem cornerNode100_2383 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (3,2) (0,0) := by
  exact checkMove (k:=3) big (4,4) (3,2) (0,0) (4,4) (1,4) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_2373 big),True.intro⟩
theorem cornerNode100_2384 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (3,2) (0,1) := by
  exact checkMove (k:=3) big (4,4) (3,2) (0,1) (4,4) (1,4) [(0,0),(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_2379 big),⟨(cornerNode100_2380 big),True.intro⟩⟩
theorem cornerNode100_2385 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (4,1) (1,0) := by
  exact checkMove (k:=0) big (2,2) (4,1) (1,0) (2,2) (1,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2386 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (4,1) (0,0) := by
  exact checkMove (k:=1) big (3,3) (4,1) (0,0) (2,2) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_2385 big),True.intro⟩
theorem cornerNode100_2387 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (4,1) (2,0) := by
  exact checkMove (k:=1) big (3,3) (4,1) (2,0) (2,2) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_2385 big),True.intro⟩
theorem cornerNode100_2388 {n : ℕ} (big : 17<n) : Win n 3 (4,4) (4,1) (1,0) := by
  exact checkMove (k:=2) big (4,4) (4,1) (1,0) (3,3) (4,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_2386 big),⟨(cornerNode100_2387 big),True.intro⟩⟩
theorem cornerNode100_2389 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (3,2) (2,0) := by
  exact checkMove (k:=3) big (4,4) (3,2) (2,0) (4,4) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_2388 big),True.intro⟩
theorem cornerNode100_2390 {n : ℕ} (big : 17<n) : Win n 5 (5,5) (3,2) (1,1) := by
  exact checkMove (k:=4) big (5,5) (3,2) (1,1) (4,4) (3,2) [(0,0),(0,1),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_2383 big),⟨(cornerNode100_2384 big),⟨(cornerNode100_2389 big),True.intro⟩⟩⟩
theorem cornerNode100_2391 {n : ℕ} (big : 17<n) : Win n 6 (6,6) (3,2) (0,1) := by
  exact checkMove (k:=5) big (6,6) (3,2) (0,1) (5,5) (3,2) [(0,0),(1,1)]
    (by decide) (by decide) ⟨(cornerNode100_2382 big),⟨(cornerNode100_2390 big),True.intro⟩⟩
theorem cornerNode100_2392 {n : ℕ} (big : 17<n) : Win n 6 (6,6) (3,2) (2,0) := by
  exact checkMove (k:=5) big (6,6) (3,2) (2,0) (5,5) (3,2) [(1,1)]
    (by decide) (by decide) ⟨(cornerNode100_2390 big),True.intro⟩
theorem cornerNode100_2393 {n : ℕ} (big : 17<n) : Win n 7 (7,7) (3,2) (1,1) := by
  exact checkMove (k:=6) big (7,7) (3,2) (1,1) (6,6) (3,2) [(0,0),(0,1),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_2377 big),⟨(cornerNode100_2391 big),⟨(cornerNode100_2392 big),True.intro⟩⟩⟩
theorem cornerNode100_2394 {n : ℕ} (big : 17<n) : Win n 8 (7,7) (6,2) (2,0) := by
  exact checkMove (k:=7) big (7,7) (6,2) (2,0) (7,7) (3,2) [(1,1)]
    (by decide) (by decide) ⟨(cornerNode100_2393 big),True.intro⟩
theorem cornerNode100_2395 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (3,1) (1,0) := by
  exact checkMove (k:=0) big (2,2) (3,1) (1,0) (2,2) (1,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2396 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (3,1) (0,0) := by
  exact checkMove (k:=1) big (3,3) (3,1) (0,0) (2,2) (3,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_2395 big),True.intro⟩
theorem cornerNode100_2397 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (2,2) (1,0) := by
  exact checkMove (k:=2) big (3,3) (2,2) (1,0) (3,3) (3,1) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_2396 big),True.intro⟩
theorem cornerNode100_2398 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (2,2) (0,1) := by
  exact checkMove (k:=3) big (4,4) (2,2) (0,1) (3,3) (2,2) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_2397 big),True.intro⟩
theorem cornerNode100_2399 {n : ℕ} (big : 17<n) : Win n 5 (5,5) (2,2) (1,0) := by
  exact checkMove (k:=4) big (5,5) (2,2) (1,0) (4,4) (2,2) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_2398 big),True.intro⟩
theorem cornerNode100_2400 {n : ℕ} (big : 17<n) : Win n 6 (6,6) (2,2) (0,1) := by
  exact checkMove (k:=5) big (6,6) (2,2) (0,1) (5,5) (2,2) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_2399 big),True.intro⟩
theorem cornerNode100_2401 {n : ℕ} (big : 17<n) : Win n 7 (6,6) (6,2) (1,0) := by
  exact checkMove (k:=6) big (6,6) (6,2) (1,0) (6,6) (2,2) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_2400 big),True.intro⟩
theorem cornerNode100_2402 {n : ℕ} (big : 17<n) : Win n 7 (6,6) (6,2) (1,1) := by
  exact checkMove (k:=6) big (6,6) (6,2) (1,1) (6,6) (3,2) [(0,0),(0,1),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_2377 big),⟨(cornerNode100_2391 big),⟨(cornerNode100_2392 big),True.intro⟩⟩⟩
theorem cornerNode100_2403 {n : ℕ} (big : 17<n) : Win n 1 (2,1) (3,2) (0,0) := by
  exact checkMove (k:=0) big (2,1) (3,2) (0,0) (2,1) (0,2) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2404 {n : ℕ} (big : 17<n) : Win n 2 (2,2) (3,2) (0,1) := by
  exact checkMove (k:=1) big (2,2) (3,2) (0,1) (2,1) (3,2) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_2403 big),True.intro⟩
theorem cornerNode100_2405 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (3,2) (0,0) := by
  exact checkMove (k:=2) big (3,3) (3,2) (0,0) (2,2) (3,2) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_2404 big),True.intro⟩
theorem cornerNode100_2406 {n : ℕ} (big : 17<n) : Win n 1 (2,1) (3,2) (0,1) := by
  exact checkMove (k:=0) big (2,1) (3,2) (0,1) (2,1) (0,5) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2407 {n : ℕ} (big : 17<n) : Win n 2 (2,2) (3,2) (0,0) := by
  exact checkMove (k:=1) big (2,2) (3,2) (0,0) (2,1) (3,2) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_2406 big),True.intro⟩
theorem cornerNode100_2408 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (3,2) (0,2) := by
  exact checkMove (k:=0) big (2,2) (3,2) (0,2) (2,2) (0,5) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2409 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (3,2) (0,1) := by
  exact checkMove (k:=2) big (3,3) (3,2) (0,1) (2,2) (3,2) [(0,0),(0,2)]
    (by decide) (by decide) ⟨(cornerNode100_2407 big),⟨(liftBudget (cornerNode100_2408 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_2410 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (4,1) (0,0) := by
  exact checkMove (k:=0) big (2,2) (4,1) (0,0) (2,2) (1,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2411 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (4,1) (2,0) := by
  exact checkMove (k:=0) big (2,2) (4,1) (2,0) (2,2) (2,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_2412 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (4,1) (1,0) := by
  exact checkMove (k:=1) big (3,3) (4,1) (1,0) (2,2) (4,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_2410 big),⟨(cornerNode100_2411 big),True.intro⟩⟩
theorem cornerNode100_2413 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (3,2) (2,0) := by
  exact checkMove (k:=2) big (3,3) (3,2) (2,0) (3,3) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_2412 big),True.intro⟩
theorem cornerNode100_2414 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (3,2) (1,1) := by
  exact checkMove (k:=3) big (4,4) (3,2) (1,1) (3,3) (3,2) [(0,0),(0,1),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_2405 big),⟨(cornerNode100_2409 big),⟨(cornerNode100_2413 big),True.intro⟩⟩⟩
theorem cornerNode100_2415 {n : ℕ} (big : 17<n) : Win n 5 (5,5) (3,2) (0,1) := by
  exact checkMove (k:=4) big (5,5) (3,2) (0,1) (4,4) (3,2) [(0,0),(1,1)]
    (by decide) (by decide) ⟨(cornerNode100_2383 big),⟨(cornerNode100_2414 big),True.intro⟩⟩
theorem cornerNode100_2416 {n : ℕ} (big : 17<n) : Win n 5 (5,5) (3,2) (2,0) := by
  exact checkMove (k:=4) big (5,5) (3,2) (2,0) (4,4) (3,2) [(1,1)]
    (by decide) (by decide) ⟨(cornerNode100_2414 big),True.intro⟩
theorem cornerNode100_2417 {n : ℕ} (big : 17<n) : Win n 6 (6,6) (3,2) (1,1) := by
  exact checkMove (k:=5) big (6,6) (3,2) (1,1) (5,5) (3,2) [(0,0),(0,1),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_2382 big),⟨(cornerNode100_2415 big),⟨(cornerNode100_2416 big),True.intro⟩⟩⟩
theorem cornerNode100_2418 {n : ℕ} (big : 17<n) : Win n 7 (6,6) (6,2) (2,0) := by
  exact checkMove (k:=6) big (6,6) (6,2) (2,0) (6,6) (3,2) [(1,1)]
    (by decide) (by decide) ⟨(cornerNode100_2417 big),True.intro⟩
theorem cornerNode100_2419 {n : ℕ} (big : 17<n) : Win n 6 (6,6) (5,1) (2,0) := by
  exact checkMove (k:=5) big (6,6) (5,1) (2,0) (6,6) (0,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1232 big),True.intro⟩
theorem cornerNode100_2420 {n : ℕ} (big : 17<n) : Win n 7 (6,6) (6,2) (3,0) := by
  exact checkMove (k:=6) big (6,6) (6,2) (3,0) (6,6) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_2419 big),True.intro⟩
theorem cornerNode100_2421 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (6,2) (2,0) := by
  exact checkMove (k:=5) big (5,5) (6,2) (2,0) (5,5) (3,2) [(1,1)]
    (by decide) (by decide) ⟨(cornerNode100_2390 big),True.intro⟩
theorem cornerNode100_2422 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (6,2) (1,0) := by
  exact checkMove (k:=4) big (4,4) (6,2) (1,0) (4,4) (2,2) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_2398 big),True.intro⟩
theorem cornerNode100_2423 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (6,2) (1,1) := by
  exact checkMove (k:=4) big (4,4) (6,2) (1,1) (4,4) (3,2) [(0,0),(0,1),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_2383 big),⟨(cornerNode100_2384 big),⟨(cornerNode100_2389 big),True.intro⟩⟩⟩
theorem cornerNode100_2424 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (6,2) (2,0) := by
  exact checkMove (k:=4) big (4,4) (6,2) (2,0) (4,4) (1,2) [(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_386 big),True.intro⟩
theorem cornerNode100_2425 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (5,1) (2,0) := by
  exact checkMove (k:=3) big (4,4) (5,1) (2,0) (4,4) (0,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1224 big),True.intro⟩
theorem cornerNode100_2426 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (6,2) (3,0) := by
  exact checkMove (k:=4) big (4,4) (6,2) (3,0) (4,4) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_2425 big),True.intro⟩
theorem cornerNode100_2427 {n : ℕ} (big : 17<n) : Win n 4 (3,3) (6,2) (2,0) := by
  exact checkMove (k:=3) big (3,3) (6,2) (2,0) (3,3) (1,2) [(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_588 big),True.intro⟩
theorem cornerNode100_2428 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (2,2) (3,0) := by
  exact checkMove (k:=2) big (3,3) (2,2) (3,0) (3,3) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_191 big),True.intro⟩
theorem cornerNode100_2429 {n : ℕ} (big : 17<n) : Win n 4 (3,3) (6,2) (2,1) := by
  exact checkMove (k:=3) big (3,3) (6,2) (2,1) (3,3) (2,2) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_2397 big),⟨(cornerNode100_2428 big),True.intro⟩⟩
theorem cornerNode100_2430 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (6,1) (3,0) := by
  simpa [Prod.swap] using (p167 big)
theorem cornerNode100_2431 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (6,1) (4,0) := by
  simpa [Prod.swap] using (p168 big)
theorem cornerNode100_2432 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (6,2) (4,1) := by
  exact checkMove (k:=2) big (3,3) (6,2) (4,1) (3,3) (6,1) [(3,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2430 big),⟨(cornerNode100_2431 big),True.intro⟩⟩
theorem cornerNode100_2433 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (6,2) (3,1) := by
  exact checkMove (k:=4) big (4,4) (6,2) (3,1) (3,3) (6,2) [(2,0),(2,1),(3,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_2427 big),⟨(cornerNode100_2429 big),⟨(liftBudget (cornerNode100_548 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_2432 big) (by decide : 3≤4)),True.intro⟩⟩⟩⟩
theorem cornerNode100_2434 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (6,2) (2,1) := by
  exact checkMove (k:=5) big (5,5) (6,2) (2,1) (4,4) (6,2) [(1,0),(1,1),(2,0),(3,0),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_2422 big),⟨(cornerNode100_2423 big),⟨(cornerNode100_2424 big),⟨(cornerNode100_2426 big),⟨(cornerNode100_2433 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_2435 {n : ℕ} (big : 17<n) : Win n 5 (5,5) (6,2) (3,0) := by
  exact checkMove (k:=4) big (5,5) (6,2) (3,0) (5,5) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_382 big),True.intro⟩
theorem cornerNode100_2436 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (6,2) (5,0) := by
  simpa [Prod.swap] using (swapWin (p1769 big))
theorem cornerNode100_2437 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (6,2) (4,1) := by
  exact checkMove (k:=5) big (5,5) (6,2) (4,1) (4,4) (6,2) [(3,0),(3,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2426 big),⟨(cornerNode100_2433 big),⟨(liftBudget (cornerNode100_2436 big) (by decide : 4≤5)),True.intro⟩⟩⟩
theorem cornerNode100_2438 {n : ℕ} (big : 17<n) : Win n 7 (6,6) (6,2) (3,1) := by
  exact checkMove (k:=6) big (6,6) (6,2) (3,1) (5,5) (6,2) [(2,0),(2,1),(3,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_2421 big),⟨(cornerNode100_2434 big),⟨(liftBudget (cornerNode100_2435 big) (by decide : 5≤6)),⟨(cornerNode100_2437 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2439 {n : ℕ} (big : 17<n) : Win n 8 (7,7) (6,2) (2,1) := by
  exact checkMove (k:=7) big (7,7) (6,2) (2,1) (6,6) (6,2) [(1,0),(1,1),(2,0),(3,0),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_2401 big),⟨(cornerNode100_2402 big),⟨(cornerNode100_2418 big),⟨(cornerNode100_2420 big),⟨(cornerNode100_2438 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_2440 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (0,1) (3,0) := by
  exact checkMove (k:=1) big (3,3) (0,1) (3,0) (3,2) (0,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_141 big),⟨(cornerNode100_142 big),True.intro⟩⟩
theorem cornerNode100_2441 {n : ℕ} (big : 17<n) : Win n 3 (4,4) (0,1) (2,0) := by
  exact checkMove (k:=2) big (4,4) (0,1) (2,0) (3,3) (0,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_2440 big),True.intro⟩
theorem cornerNode100_2442 {n : ℕ} (big : 17<n) : Win n 3 (4,4) (0,1) (4,0) := by
  exact checkMove (k:=2) big (4,4) (0,1) (4,0) (4,3) (0,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_143 big),⟨(cornerNode100_604 big),True.intro⟩⟩
theorem cornerNode100_2443 {n : ℕ} (big : 17<n) : Win n 4 (5,5) (0,1) (3,0) := by
  exact checkMove (k:=3) big (5,5) (0,1) (3,0) (4,4) (0,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2441 big),⟨(cornerNode100_2442 big),True.intro⟩⟩
theorem cornerNode100_2444 {n : ℕ} (big : 17<n) : Win n 5 (6,6) (0,1) (2,0) := by
  exact checkMove (k:=4) big (6,6) (0,1) (2,0) (5,5) (0,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_2443 big),True.intro⟩
theorem cornerNode100_2445 {n : ℕ} (big : 17<n) : Win n 4 (5,5) (0,1) (5,0) := by
  exact checkMove (k:=3) big (5,5) (0,1) (5,0) (5,4) (0,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_605 big),⟨(cornerNode100_659 big),True.intro⟩⟩
theorem cornerNode100_2446 {n : ℕ} (big : 17<n) : Win n 5 (6,6) (0,1) (4,0) := by
  exact checkMove (k:=4) big (6,6) (0,1) (4,0) (5,5) (0,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2443 big),⟨(cornerNode100_2445 big),True.intro⟩⟩
theorem cornerNode100_2447 {n : ℕ} (big : 17<n) : Win n 6 (7,7) (0,1) (3,0) := by
  exact checkMove (k:=5) big (7,7) (0,1) (3,0) (6,6) (0,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2444 big),⟨(cornerNode100_2446 big),True.intro⟩⟩
theorem cornerNode100_2448 {n : ℕ} (big : 17<n) : Win n 7 (7,7) (5,1) (2,0) := by
  exact checkMove (k:=6) big (7,7) (5,1) (2,0) (7,7) (0,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_2447 big),True.intro⟩
theorem cornerNode100_2449 {n : ℕ} (big : 17<n) : Win n 8 (7,7) (6,2) (3,0) := by
  exact checkMove (k:=7) big (7,7) (6,2) (3,0) (7,7) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_2448 big),True.intro⟩
theorem cornerNode100_2450 {n : ℕ} (big : 17<n) : Win n 6 (6,6) (7,1) (4,0) := by
  exact checkMove (k:=5) big (6,6) (7,1) (4,0) (6,6) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1234 big),True.intro⟩
theorem cornerNode100_2451 {n : ℕ} (big : 17<n) : Win n 7 (6,6) (6,2) (5,0) := by
  exact checkMove (k:=6) big (6,6) (6,2) (5,0) (6,6) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2450 big),True.intro⟩
theorem cornerNode100_2452 {n : ℕ} (big : 17<n) : Win n 8 (7,7) (6,2) (4,1) := by
  exact checkMove (k:=7) big (7,7) (6,2) (4,1) (6,6) (6,2) [(3,0),(3,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2420 big),⟨(cornerNode100_2438 big),⟨(cornerNode100_2451 big),True.intro⟩⟩⟩
theorem cornerNode100_2453 {n : ℕ} (big : 17<n) : Win n 9 (7,7) (2,6) (3,1) := by
  exact checkMove (k:=8) big (7,7) (2,6) (3,1) (7,7) (6,2) [(2,0),(2,1),(3,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_2394 big),⟨(cornerNode100_2439 big),⟨(cornerNode100_2449 big),⟨(cornerNode100_2452 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2454 {n : ℕ} (big : 17<n) : Win n 7 (6,6) (2,4) (3,0) := by
  exact checkMove (k:=6) big (6,6) (2,4) (3,0) (6,6) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_2419 big),True.intro⟩
theorem cornerNode100_2455 {n : ℕ} (big : 17<n) : Win n 5 (5,5) (2,3) (3,0) := by
  exact checkMove (k:=4) big (5,5) (2,3) (3,0) (4,4) (2,3) [(3,1),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1848 big),⟨(cornerNode100_1849 big),True.intro⟩⟩
theorem cornerNode100_2456 {n : ℕ} (big : 17<n) : Win n 5 (5,5) (2,3) (4,0) := by
  exact checkMove (k:=4) big (5,5) (2,3) (4,0) (5,5) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_538 big),True.intro⟩
theorem cornerNode100_2457 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (2,3) (4,2) := by
  exact checkMove (k:=5) big (5,5) (2,3) (4,2) (5,4) (2,3) [(3,1),(5,1),(5,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1852 big) (by decide : 4≤5)),⟨(cornerNode100_1853 big),⟨(cornerNode100_1854 big),True.intro⟩⟩⟩
theorem cornerNode100_2458 {n : ℕ} (big : 17<n) : Win n 7 (5,5) (2,4) (3,1) := by
  exact checkMove (k:=6) big (5,5) (2,4) (3,1) (5,5) (2,3) [(3,0),(4,0),(4,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2455 big) (by decide : 5≤6)),⟨(liftBudget (cornerNode100_2456 big) (by decide : 5≤6)),⟨(cornerNode100_2457 big),True.intro⟩⟩⟩
theorem cornerNode100_2459 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (2,2) (4,1) := by
  exact checkMove (k:=3) big (4,4) (2,2) (4,1) (5,3) (2,2) [(3,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_704 big),⟨(cornerNode100_707 big),⟨(cornerNode100_712 big),True.intro⟩⟩⟩
theorem cornerNode100_2460 {n : ℕ} (big : 17<n) : Win n 5 (5,5) (2,2) (3,0) := by
  exact checkMove (k:=4) big (5,5) (2,2) (3,0) (4,4) (2,2) [(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_2459 big),True.intro⟩
theorem cornerNode100_2461 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (2,2) (6,0) := by
  exact checkMove (k:=4) big (5,4) (2,2) (6,0) (5,4) (7,2) [(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_669 big),True.intro⟩
theorem cornerNode100_2462 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (2,2) (5,0) := by
  exact checkMove (k:=2) big (6,3) (2,2) (5,0) (5,2) (2,2) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_706 big),True.intro⟩
theorem cornerNode100_2463 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (2,2) (5,1) := by
  exact checkMove (k:=3) big (6,3) (2,2) (5,1) (6,3) (3,1) [(5,0),(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_427 big) (by decide : 2≤3)),⟨(cornerNode100_431 big),True.intro⟩⟩
theorem cornerNode100_2464 {n : ℕ} (big : 17<n) : Win n 2 (6,2) (2,2) (5,0) := by
  exact checkMove (k:=1) big (6,2) (2,2) (5,0) (6,2) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_442 big),True.intro⟩
theorem cornerNode100_2465 {n : ℕ} (big : 17<n) : Win n 2 (6,2) (2,2) (7,0) := by
  exact checkMove (k:=1) big (6,2) (2,2) (7,0) (6,2) (8,8) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1493 big),True.intro⟩
theorem cornerNode100_2466 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (2,2) (6,0) := by
  exact checkMove (k:=2) big (6,3) (2,2) (6,0) (6,2) (2,2) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2464 big),⟨(cornerNode100_2465 big),True.intro⟩⟩
theorem cornerNode100_2467 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (2,2) (7,0) := by
  exact checkMove (k:=3) big (6,3) (2,2) (7,0) (6,3) (8,2) [(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_688 big),True.intro⟩
theorem cornerNode100_2468 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (2,2) (7,1) := by
  exact checkMove (k:=3) big (6,3) (2,2) (7,1) (6,3) (8,8) [(6,0),(6,1),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1491 big),⟨(cornerNode100_1492 big),⟨(liftBudget (cornerNode100_1494 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_2469 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (2,2) (6,1) := by
  exact checkMove (k:=4) big (5,4) (2,2) (6,1) (6,3) (2,2) [(5,0),(5,1),(6,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2462 big) (by decide : 3≤4)),⟨(cornerNode100_2463 big),⟨(liftBudget (cornerNode100_2466 big) (by decide : 3≤4)),⟨(cornerNode100_2467 big),⟨(cornerNode100_2468 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_2470 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (2,2) (5,1) := by
  exact checkMove (k:=5) big (5,5) (2,2) (5,1) (5,4) (2,2) [(4,1),(5,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_713 big) (by decide : 4≤5)),⟨(liftBudget (cornerNode100_1405 big) (by decide : 4≤5)),⟨(cornerNode100_2461 big),⟨(cornerNode100_2469 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2471 {n : ℕ} (big : 17<n) : Win n 7 (5,5) (2,4) (4,1) := by
  exact checkMove (k:=6) big (5,5) (2,4) (4,1) (5,5) (2,2) [(3,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2460 big) (by decide : 5≤6)),⟨(cornerNode100_1275 big),⟨(cornerNode100_2470 big),True.intro⟩⟩⟩
theorem cornerNode100_2472 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (2,3) (5,2) := by
  exact checkMove (k:=5) big (5,5) (2,3) (5,2) (6,4) (2,3) [(4,2),(5,1),(6,1),(6,2)]
    (by decide) (by decide) ⟨(cornerNode100_726 big),⟨(cornerNode100_770 big),⟨(cornerNode100_750 big),⟨(cornerNode100_763 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2473 {n : ℕ} (big : 17<n) : Win n 7 (5,5) (2,4) (4,3) := by
  exact checkMove (k:=6) big (5,5) (2,4) (4,3) (5,5) (2,3) [(4,2),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_2457 big),⟨(cornerNode100_2472 big),True.intro⟩⟩
theorem cornerNode100_2474 {n : ℕ} (big : 17<n) : Win n 8 (6,6) (2,4) (3,2) := by
  exact checkMove (k:=7) big (6,6) (2,4) (3,2) (5,5) (2,4) [(3,1),(4,1),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_2458 big),⟨(cornerNode100_2471 big),⟨(cornerNode100_2473 big),True.intro⟩⟩⟩
theorem cornerNode100_2475 {n : ℕ} (big : 17<n) : Win n 6 (6,6) (2,4) (4,0) := by
  exact checkMove (k:=5) big (6,6) (2,4) (4,0) (6,6) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1234 big),True.intro⟩
theorem cornerNode100_2476 {n : ℕ} (big : 17<n) : Win n 8 (6,6) (2,4) (4,1) := by
  exact checkMove (k:=7) big (6,6) (2,4) (4,1) (6,6) (2,2) [(3,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1246 big) (by decide : 6≤7)),⟨(cornerNode100_1256 big),⟨(cornerNode100_1333 big),True.intro⟩⟩⟩
theorem cornerNode100_2477 {n : ℕ} (big : 17<n) : Win n 9 (7,7) (2,4) (3,1) := by
  exact checkMove (k:=8) big (7,7) (2,4) (3,1) (6,6) (2,4) [(3,0),(3,2),(4,0),(4,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2454 big) (by decide : 7≤8)),⟨(cornerNode100_2474 big),⟨(liftBudget (cornerNode100_2475 big) (by decide : 6≤8)),⟨(cornerNode100_2476 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_2478 {n : ℕ} (big : 17<n) : Win n 5 (6,6) (2,1) (4,0) := by
  exact checkMove (k:=4) big (6,6) (2,1) (4,0) (5,5) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_538 big),True.intro⟩
theorem cornerNode100_2479 {n : ℕ} (big : 17<n) : Win n 5 (6,6) (2,1) (6,0) := by
  exact checkMove (k:=4) big (6,6) (2,1) (6,0) (6,5) (2,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_614 big),⟨(cornerNode100_2118 big),True.intro⟩⟩
theorem cornerNode100_2480 {n : ℕ} (big : 17<n) : Win n 6 (7,7) (2,1) (5,0) := by
  exact checkMove (k:=5) big (7,7) (2,1) (5,0) (6,6) (2,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_2478 big),⟨(cornerNode100_2479 big),True.intro⟩⟩
theorem cornerNode100_2481 {n : ℕ} (big : 17<n) : Win n 7 (7,7) (1,1) (4,0) := by
  exact checkMove (k:=6) big (7,7) (1,1) (4,0) (7,7) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2480 big),True.intro⟩
theorem cornerNode100_2482 {n : ℕ} (big : 17<n) : Win n 8 (7,7) (2,2) (3,0) := by
  exact checkMove (k:=7) big (7,7) (2,2) (3,0) (7,7) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2481 big),True.intro⟩
theorem cornerNode100_2483 {n : ℕ} (big : 17<n) : Win n 5 (7,6) (4,1) (6,0) := by
  exact checkMove (k:=4) big (7,6) (4,1) (6,0) (6,5) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_652 big),True.intro⟩

#print axioms cornerNode100_2483
end OMA.S_oeis_a225551.SolUpper100
