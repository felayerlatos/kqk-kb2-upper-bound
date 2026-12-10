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
import U100CornerPart09
import U100CornerPart10
import U100CornerPart11
import U100CornerPart12
import U100Track

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolHandoff.RingCert
set_option maxHeartbeats 3000000
set_option linter.unnecessarySeqFocus false

theorem cornerNode100_3279 {n : ℕ} (big : 17<n) : Win n 7 (7,5) (2,5) (6,3) := by
  exact checkMove (k:=6) big (7,5) (2,5) (6,3) (7,5) (4,3) [(6,2),(7,2)]
    (by decide) (by decide) ⟨(cornerNode100_3160 big),⟨(cornerNode100_3186 big),True.intro⟩⟩
theorem cornerNode100_3280 {n : ℕ} (big : 17<n) : Win n 9 (7,6) (2,5) (5,4) := by
  exact checkMove (k:=8) big (7,6) (2,5) (5,4) (7,5) (2,5) [(4,4),(5,3),(6,3)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3259 big) (by decide : 7≤8)),⟨(cornerNode100_3278 big),⟨(liftBudget (cornerNode100_3279 big) (by decide : 7≤8)),True.intro⟩⟩⟩
theorem cornerNode100_3281 {n : ℕ} (big : 17<n) : Win n 10 (8,7) (2,5) (4,4) := by
  exact checkMove (k:=9) big (8,7) (2,5) (4,4) (7,6) (2,5) [(3,3),(5,3),(5,4)]
    (by decide) (by decide) ⟨(cornerNode100_3143 big),⟨(cornerNode100_3258 big),⟨(cornerNode100_3280 big),True.intro⟩⟩⟩
theorem cornerNode100_3282 {n : ℕ} (big : 17<n) : Win n 11 (8,7) (2,6) (3,3) := by
  exact checkMove (k:=10) big (8,7) (2,6) (3,3) (8,7) (2,5) [(3,2),(4,2),(4,4)]
    (by decide) (by decide) ⟨(cornerNode100_2911 big),⟨(cornerNode100_3137 big),⟨(cornerNode100_3281 big),True.intro⟩⟩⟩
theorem cornerNode100_3283 {n : ℕ} (big : 17<n) : Win n 8 (6,5) (2,6) (3,2) := by
  exact checkMove (k:=7) big (6,5) (2,6) (3,2) (6,5) (2,4) [(3,1),(4,1),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_2881 big),⟨(cornerNode100_2570 big),⟨(cornerNode100_2571 big),True.intro⟩⟩⟩
theorem cornerNode100_3284 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (2,6) (4,2) := by
  exact checkMove (k:=6) big (6,5) (2,6) (4,2) (6,5) (2,3) [(3,1),(5,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_724 big),⟨(cornerNode100_764 big),⟨(cornerNode100_771 big),True.intro⟩⟩⟩
theorem cornerNode100_3285 {n : ℕ} (big : 17<n) : Win n 8 (6,5) (2,6) (4,3) := by
  exact checkMove (k:=7) big (6,5) (2,6) (4,3) (6,5) (3,5) [(4,2),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_1512 big),⟨(cornerNode100_1513 big),True.intro⟩⟩
theorem cornerNode100_3286 {n : ℕ} (big : 17<n) : Win n 9 (7,6) (2,6) (3,3) := by
  exact checkMove (k:=8) big (7,6) (2,6) (3,3) (6,5) (2,6) [(3,2),(3,4),(4,2),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_3283 big),⟨(cornerNode100_2832 big),⟨(liftBudget (cornerNode100_3284 big) (by decide : 7≤8)),⟨(cornerNode100_3285 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3287 {n : ℕ} (big : 17<n) : Win n 9 (7,6) (2,6) (4,3) := by
  exact checkMove (k:=8) big (7,6) (2,6) (4,3) (7,6) (2,4) [(3,2),(5,2),(5,3)]
    (by decide) (by decide) ⟨(cornerNode100_2882 big),⟨(cornerNode100_2907 big),⟨(cornerNode100_2908 big),True.intro⟩⟩⟩
theorem cornerNode100_3288 {n : ℕ} (big : 17<n) : Win n 9 (7,6) (2,6) (4,5) := by
  exact checkMove (k:=8) big (7,6) (2,6) (4,5) (6,5) (2,6) [(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_2832 big),True.intro⟩
theorem cornerNode100_3289 {n : ℕ} (big : 17<n) : Win n 10 (8,7) (2,6) (3,4) := by
  exact checkMove (k:=9) big (8,7) (2,6) (3,4) (7,6) (2,6) [(3,3),(4,3),(4,5)]
    (by decide) (by decide) ⟨(cornerNode100_3286 big),⟨(cornerNode100_3287 big),⟨(cornerNode100_3288 big),True.intro⟩⟩⟩
theorem cornerNode100_3290 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (7,1) (1,0) := by
  exact checkMove (k:=3) big (1,5) (7,1) (1,0) (1,4) (7,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_67 big),⟨(cornerNode100_72 big),True.intro⟩⟩
theorem cornerNode100_3291 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (7,1) (3,0) := by
  exact checkMove (k:=3) big (1,5) (7,1) (3,0) (1,4) (7,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_72 big),⟨(cornerNode100_75 big),True.intro⟩⟩
theorem cornerNode100_3292 {n : ℕ} (big : 17<n) : Win n 5 (2,6) (7,1) (2,0) := by
  exact checkMove (k:=4) big (2,6) (7,1) (2,0) (1,5) (7,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_3290 big),⟨(cornerNode100_3291 big),True.intro⟩⟩
theorem cornerNode100_3293 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (7,1) (5,0) := by
  exact checkMove (k:=3) big (1,5) (7,1) (5,0) (1,4) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_75 big),True.intro⟩
theorem cornerNode100_3294 {n : ℕ} (big : 17<n) : Win n 5 (2,6) (7,1) (4,0) := by
  exact checkMove (k:=4) big (2,6) (7,1) (4,0) (1,5) (7,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3291 big),⟨(cornerNode100_3293 big),True.intro⟩⟩
theorem cornerNode100_3295 {n : ℕ} (big : 17<n) : Win n 6 (3,7) (7,1) (3,0) := by
  exact checkMove (k:=5) big (3,7) (7,1) (3,0) (2,6) (7,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_3292 big),⟨(cornerNode100_3294 big),True.intro⟩⟩
theorem cornerNode100_3296 {n : ℕ} (big : 17<n) : Win n 6 (3,7) (7,1) (5,0) := by
  exact checkMove (k:=5) big (3,7) (7,1) (5,0) (2,6) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_3294 big),True.intro⟩
theorem cornerNode100_3297 {n : ℕ} (big : 17<n) : Win n 7 (3,7) (2,6) (4,0) := by
  exact checkMove (k:=6) big (3,7) (2,6) (4,0) (3,7) (7,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3295 big),⟨(cornerNode100_3296 big),True.intro⟩⟩
theorem cornerNode100_3298 {n : ℕ} (big : 17<n) : Win n 6 (3,7) (5,1) (2,0) := by
  exact checkMove (k:=5) big (3,7) (5,1) (2,0) (2,6) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_111 big),⟨(cornerNode100_112 big),True.intro⟩⟩
theorem cornerNode100_3299 {n : ℕ} (big : 17<n) : Win n 7 (3,7) (6,2) (3,0) := by
  exact checkMove (k:=6) big (3,7) (6,2) (3,0) (3,7) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_3298 big),True.intro⟩
theorem cornerNode100_3300 {n : ℕ} (big : 17<n) : Win n 6 (2,6) (6,2) (2,0) := by
  exact checkMove (k:=5) big (2,6) (6,2) (2,0) (2,6) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_111 big),⟨(cornerNode100_112 big),True.intro⟩⟩
theorem cornerNode100_3301 {n : ℕ} (big : 17<n) : Win n 5 (1,5) (6,2) (1,0) := by
  exact checkMove (k:=4) big (1,5) (6,2) (1,0) (1,5) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_109 big),⟨(cornerNode100_110 big),True.intro⟩⟩
theorem cornerNode100_3302 {n : ℕ} (big : 17<n) : Win n 4 (1,4) (6,2) (0,0) := by
  exact checkMove (k:=3) big (1,4) (6,2) (0,0) (1,4) (5,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_223 big),True.intro⟩
theorem cornerNode100_3303 {n : ℕ} (big : 17<n) : Win n 1 (1,2) (6,2) (1,0) := by
  exact checkMove (k:=0) big (1,2) (6,2) (1,0) (1,2) (4,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3304 {n : ℕ} (big : 17<n) : Win n 2 (1,3) (6,2) (0,0) := by
  exact checkMove (k:=1) big (1,3) (6,2) (0,0) (1,2) (6,2) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_3303 big),True.intro⟩
theorem cornerNode100_3305 {n : ℕ} (big : 17<n) : Win n 2 (1,3) (6,2) (1,0) := by
  exact checkMove (k:=1) big (1,3) (6,2) (1,0) (1,2) (6,2) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1904 big),⟨(cornerNode100_1905 big),True.intro⟩⟩
theorem cornerNode100_3306 {n : ℕ} (big : 17<n) : Win n 2 (1,3) (5,1) (1,0) := by
  exact checkMove (k:=1) big (1,3) (5,1) (1,0) (1,2) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_207 big),⟨(cornerNode100_160 big),True.intro⟩⟩
theorem cornerNode100_3307 {n : ℕ} (big : 17<n) : Win n 3 (1,3) (6,2) (1,1) := by
  exact checkMove (k:=2) big (1,3) (6,2) (1,1) (1,3) (5,1) [(0,0),(1,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1 big),⟨(cornerNode100_3306 big),⟨(cornerNode100_4 big),True.intro⟩⟩⟩
theorem cornerNode100_3308 {n : ℕ} (big : 17<n) : Win n 4 (1,4) (6,2) (0,1) := by
  exact checkMove (k:=3) big (1,4) (6,2) (0,1) (1,3) (6,2) [(0,0),(1,0),(1,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3304 big) (by decide : 2≤3)),⟨(liftBudget (cornerNode100_3305 big) (by decide : 2≤3)),⟨(cornerNode100_3307 big),True.intro⟩⟩⟩
theorem cornerNode100_3309 {n : ℕ} (big : 17<n) : Win n 3 (1,4) (5,1) (0,0) := by
  exact checkMove (k:=2) big (1,4) (5,1) (0,0) (0,3) (5,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_814 big),True.intro⟩
theorem cornerNode100_3310 {n : ℕ} (big : 17<n) : Win n 3 (1,4) (5,1) (2,0) := by
  exact checkMove (k:=2) big (1,4) (5,1) (2,0) (0,3) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_814 big),⟨(cornerNode100_816 big),True.intro⟩⟩
theorem cornerNode100_3311 {n : ℕ} (big : 17<n) : Win n 4 (1,4) (6,2) (1,0) := by
  exact checkMove (k:=3) big (1,4) (6,2) (1,0) (1,4) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_3309 big),⟨(cornerNode100_3310 big),True.intro⟩⟩
theorem cornerNode100_3312 {n : ℕ} (big : 17<n) : Win n 4 (1,4) (6,2) (2,0) := by
  exact checkMove (k:=3) big (1,4) (6,2) (2,0) (1,4) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_223 big),⟨(cornerNode100_225 big),True.intro⟩⟩
theorem cornerNode100_3313 {n : ℕ} (big : 17<n) : Win n 4 (1,4) (6,2) (2,1) := by
  exact checkMove (k:=3) big (1,4) (6,2) (2,1) (2,3) (6,2) [(1,0),(1,1),(2,0),(3,0),(3,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1906 big) (by decide : 2≤3)),⟨(cornerNode100_1908 big),⟨(cornerNode100_1912 big),⟨(cornerNode100_1913 big),⟨(cornerNode100_1914 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3314 {n : ℕ} (big : 17<n) : Win n 5 (1,5) (6,2) (1,1) := by
  exact checkMove (k:=4) big (1,5) (6,2) (1,1) (1,4) (6,2) [(0,0),(0,1),(1,0),(2,0),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_3302 big),⟨(cornerNode100_3308 big),⟨(cornerNode100_3311 big),⟨(cornerNode100_3312 big),⟨(cornerNode100_3313 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3315 {n : ℕ} (big : 17<n) : Win n 5 (1,5) (6,2) (2,0) := by
  exact checkMove (k:=4) big (1,5) (6,2) (2,0) (1,5) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_818 big),⟨(cornerNode100_819 big),True.intro⟩⟩
theorem cornerNode100_3316 {n : ℕ} (big : 17<n) : Win n 5 (1,5) (6,2) (3,0) := by
  exact checkMove (k:=4) big (1,5) (6,2) (3,0) (1,5) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_110 big),True.intro⟩
theorem cornerNode100_3317 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (6,2) (2,0) := by
  exact checkMove (k:=3) big (2,4) (6,2) (2,0) (2,4) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_256 big),⟨(cornerNode100_258 big),True.intro⟩⟩
theorem cornerNode100_3318 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (6,2) (2,1) := by
  exact checkMove (k:=3) big (2,4) (6,2) (2,1) (2,3) (6,2) [(1,0),(1,1),(2,0),(3,0),(3,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1906 big) (by decide : 2≤3)),⟨(cornerNode100_1908 big),⟨(cornerNode100_1912 big),⟨(cornerNode100_1913 big),⟨(cornerNode100_1914 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3319 {n : ℕ} (big : 17<n) : Win n 2 (1,3) (5,1) (3,0) := by
  exact checkMove (k:=1) big (1,3) (5,1) (3,0) (1,2) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_160 big),True.intro⟩
theorem cornerNode100_3320 {n : ℕ} (big : 17<n) : Win n 3 (2,4) (5,1) (2,0) := by
  exact checkMove (k:=2) big (2,4) (5,1) (2,0) (1,3) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_3306 big),⟨(cornerNode100_3319 big),True.intro⟩⟩
theorem cornerNode100_3321 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (6,2) (3,0) := by
  exact checkMove (k:=3) big (2,4) (6,2) (3,0) (2,4) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_3320 big),True.intro⟩
theorem cornerNode100_3322 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (6,2) (4,1) := by
  exact checkMove (k:=3) big (2,4) (6,2) (4,1) (3,3) (6,2) [(3,0),(3,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_548 big),⟨(cornerNode100_551 big),⟨(cornerNode100_553 big),True.intro⟩⟩⟩
theorem cornerNode100_3323 {n : ℕ} (big : 17<n) : Win n 5 (1,5) (6,2) (3,1) := by
  exact checkMove (k:=4) big (1,5) (6,2) (3,1) (2,4) (6,2) [(2,0),(2,1),(3,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_3317 big),⟨(cornerNode100_3318 big),⟨(cornerNode100_3321 big),⟨(cornerNode100_3322 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3324 {n : ℕ} (big : 17<n) : Win n 6 (2,6) (6,2) (2,1) := by
  exact checkMove (k:=5) big (2,6) (6,2) (2,1) (1,5) (6,2) [(1,0),(1,1),(2,0),(3,0),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_3301 big),⟨(cornerNode100_3314 big),⟨(cornerNode100_3315 big),⟨(cornerNode100_3316 big),⟨(cornerNode100_3323 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3325 {n : ℕ} (big : 17<n) : Win n 6 (2,6) (6,2) (3,0) := by
  exact checkMove (k:=5) big (2,6) (6,2) (3,0) (2,6) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_820 big),True.intro⟩
theorem cornerNode100_3326 {n : ℕ} (big : 17<n) : Win n 5 (1,5) (6,2) (5,0) := by
  exact checkMove (k:=4) big (1,5) (6,2) (5,0) (1,5) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1546 big),True.intro⟩
theorem cornerNode100_3327 {n : ℕ} (big : 17<n) : Win n 6 (2,6) (6,2) (4,1) := by
  exact checkMove (k:=5) big (2,6) (6,2) (4,1) (1,5) (6,2) [(3,0),(3,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3316 big),⟨(cornerNode100_3323 big),⟨(cornerNode100_3326 big),True.intro⟩⟩⟩
theorem cornerNode100_3328 {n : ℕ} (big : 17<n) : Win n 7 (3,7) (6,2) (3,1) := by
  exact checkMove (k:=6) big (3,7) (6,2) (3,1) (2,6) (6,2) [(2,0),(2,1),(3,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_3300 big),⟨(cornerNode100_3324 big),⟨(cornerNode100_3325 big),⟨(cornerNode100_3327 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3329 {n : ℕ} (big : 17<n) : Win n 7 (3,7) (6,2) (5,0) := by
  exact checkMove (k:=6) big (3,7) (6,2) (5,0) (2,6) (6,2) [(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_3327 big),True.intro⟩
theorem cornerNode100_3330 {n : ℕ} (big : 17<n) : Win n 8 (3,7) (2,6) (4,1) := by
  exact checkMove (k:=7) big (3,7) (2,6) (4,1) (3,7) (6,2) [(3,0),(3,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3299 big),⟨(cornerNode100_3328 big),⟨(cornerNode100_3329 big),True.intro⟩⟩⟩
theorem cornerNode100_3331 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (0,1) (3,0) := by
  exact checkMove (k:=4) big (3,5) (0,1) (3,0) (3,5) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2001 big),True.intro⟩
theorem cornerNode100_3332 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (0,1) (2,0) := by
  exact checkMove (k:=5) big (4,6) (0,1) (2,0) (3,5) (0,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_3331 big),True.intro⟩
theorem cornerNode100_3333 {n : ℕ} (big : 17<n) : Win n 6 (4,6) (0,1) (4,0) := by
  exact checkMove (k:=5) big (4,6) (0,1) (4,0) (4,6) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_937 big),True.intro⟩
theorem cornerNode100_3334 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (2,3) (3,0) := by
  exact checkMove (k:=6) big (4,6) (2,3) (3,0) (4,6) (0,1) [(2,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_3332 big),⟨(cornerNode100_3333 big),True.intro⟩⟩
theorem cornerNode100_3335 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (2,3) (4,0) := by
  exact checkMove (k:=6) big (4,6) (2,3) (4,0) (4,6) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_937 big) (by decide : 5≤6)),True.intro⟩
theorem cornerNode100_3336 {n : ℕ} (big : 17<n) : Win n 7 (4,6) (2,3) (4,2) := by
  exact checkMove (k:=6) big (4,6) (2,3) (4,2) (5,5) (2,3) [(3,1),(5,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_2644 big),⟨(cornerNode100_2645 big),⟨(cornerNode100_2472 big),True.intro⟩⟩⟩
theorem cornerNode100_3337 {n : ℕ} (big : 17<n) : Win n 9 (3,7) (2,3) (3,1) := by
  exact checkMove (k:=8) big (3,7) (2,3) (3,1) (4,6) (2,3) [(3,0),(4,0),(4,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3334 big) (by decide : 7≤8)),⟨(liftBudget (cornerNode100_3335 big) (by decide : 7≤8)),⟨(liftBudget (cornerNode100_3336 big) (by decide : 7≤8)),True.intro⟩⟩⟩
theorem cornerNode100_3338 {n : ℕ} (big : 17<n) : Win n 7 (3,7) (6,3) (4,0) := by
  exact checkMove (k:=6) big (3,7) (6,3) (4,0) (3,7) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1779 big),True.intro⟩
theorem cornerNode100_3339 {n : ℕ} (big : 17<n) : Win n 7 (2,6) (6,3) (3,1) := by
  exact checkMove (k:=6) big (2,6) (6,3) (3,1) (2,6) (4,3) [(2,0),(2,2),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1787 big),⟨(cornerNode100_1788 big),⟨(cornerNode100_1792 big),True.intro⟩⟩⟩
theorem cornerNode100_3340 {n : ℕ} (big : 17<n) : Win n 6 (1,5) (6,3) (2,1) := by
  exact checkMove (k:=5) big (1,5) (6,3) (2,1) (1,5) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_124 big),⟨(cornerNode100_1768 big),⟨(cornerNode100_1770 big),True.intro⟩⟩⟩
theorem cornerNode100_3341 {n : ℕ} (big : 17<n) : Win n 3 (0,3) (3,0) (1,1) := by
  exact checkMove (k:=2) big (0,3) (3,0) (1,1) (1,3) (3,0) [(0,1)]
    (by decide) (by decide) ⟨(cornerNode100_87 big),True.intro⟩
theorem cornerNode100_3342 {n : ℕ} (big : 17<n) : Win n 4 (0,4) (3,0) (0,1) := by
  exact checkMove (k:=3) big (0,4) (3,0) (0,1) (0,3) (3,0) [(1,1)]
    (by decide) (by decide) ⟨(cornerNode100_3341 big),True.intro⟩
theorem cornerNode100_3343 {n : ℕ} (big : 17<n) : Win n 4 (0,4) (3,0) (0,2) := by
  exact checkMove (k:=3) big (0,4) (3,0) (0,2) (0,4) (3,1) [(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_50 big),True.intro⟩
theorem cornerNode100_3344 {n : ℕ} (big : 17<n) : Win n 4 (0,4) (3,0) (2,2) := by
  exact checkMove (k:=3) big (0,4) (3,0) (2,2) (1,4) (3,0) [(1,1)]
    (by decide) (by decide) ⟨(cornerNode100_844 big),True.intro⟩
theorem cornerNode100_3345 {n : ℕ} (big : 17<n) : Win n 5 (1,5) (3,0) (1,1) := by
  exact checkMove (k:=4) big (1,5) (3,0) (1,1) (0,4) (3,0) [(0,1),(0,2),(2,2)]
    (by decide) (by decide) ⟨(cornerNode100_3342 big),⟨(cornerNode100_3343 big),⟨(cornerNode100_3344 big),True.intro⟩⟩⟩
theorem cornerNode100_3346 {n : ℕ} (big : 17<n) : Win n 3 (1,5) (3,0) (1,3) := by
  exact checkMove (k:=2) big (1,5) (3,0) (1,3) (1,5) (3,2) [(0,3)]
    (by decide) (by decide) ⟨(cornerNode100_53 big),True.intro⟩
theorem cornerNode100_3347 {n : ℕ} (big : 17<n) : Win n 4 (1,5) (3,0) (2,3) := by
  exact checkMove (k:=3) big (1,5) (3,0) (2,3) (1,5) (3,1) [(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_29 big),True.intro⟩
theorem cornerNode100_3348 {n : ℕ} (big : 17<n) : Win n 6 (1,5) (6,3) (2,2) := by
  exact checkMove (k:=5) big (1,5) (6,3) (2,2) (1,5) (3,0) [(1,1),(1,3),(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_3345 big),⟨(liftBudget (cornerNode100_3346 big) (by decide : 3≤5)),⟨(liftBudget (cornerNode100_3347 big) (by decide : 4≤5)),True.intro⟩⟩⟩
theorem cornerNode100_3349 {n : ℕ} (big : 17<n) : Win n 5 (1,5) (5,2) (2,0) := by
  exact checkMove (k:=4) big (1,5) (5,2) (2,0) (1,5) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1789 big),True.intro⟩
theorem cornerNode100_3350 {n : ℕ} (big : 17<n) : Win n 4 (1,4) (5,2) (1,0) := by
  exact checkMove (k:=3) big (1,4) (5,2) (1,0) (1,4) (4,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1831 big),⟨(cornerNode100_1832 big),True.intro⟩⟩
theorem cornerNode100_3351 {n : ℕ} (big : 17<n) : Win n 1 (0,2) (5,2) (1,0) := by
  exact checkMove (k:=0) big (0,2) (5,2) (1,0) (0,2) (3,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3352 {n : ℕ} (big : 17<n) : Win n 2 (1,3) (5,2) (0,0) := by
  exact checkMove (k:=1) big (1,3) (5,2) (0,0) (0,2) (5,2) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_3351 big),True.intro⟩
theorem cornerNode100_3353 {n : ℕ} (big : 17<n) : Win n 3 (1,3) (5,2) (0,1) := by
  exact checkMove (k:=2) big (1,3) (5,2) (0,1) (1,3) (4,1) [(0,0),(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_2187 big),⟨(cornerNode100_1673 big),True.intro⟩⟩
theorem cornerNode100_3354 {n : ℕ} (big : 17<n) : Win n 3 (1,3) (5,2) (1,0) := by
  exact checkMove (k:=2) big (1,3) (5,2) (1,0) (1,2) (5,2) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1883 big) (by decide : 1≤2)),⟨(cornerNode100_1884 big),True.intro⟩⟩
theorem cornerNode100_3355 {n : ℕ} (big : 17<n) : Win n 3 (1,3) (5,2) (2,0) := by
  exact checkMove (k:=2) big (1,3) (5,2) (2,0) (1,3) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1673 big),True.intro⟩
theorem cornerNode100_3356 {n : ℕ} (big : 17<n) : Win n 3 (1,3) (5,2) (2,1) := by
  exact checkMove (k:=2) big (1,3) (5,2) (2,1) (1,3) (4,1) [(1,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1673 big),⟨(cornerNode100_1674 big),True.intro⟩⟩
theorem cornerNode100_3357 {n : ℕ} (big : 17<n) : Win n 4 (1,4) (5,2) (1,1) := by
  exact checkMove (k:=3) big (1,4) (5,2) (1,1) (1,3) (5,2) [(0,0),(0,1),(1,0),(2,0),(2,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3352 big) (by decide : 2≤3)),⟨(cornerNode100_3353 big),⟨(cornerNode100_3354 big),⟨(cornerNode100_3355 big),⟨(cornerNode100_3356 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3358 {n : ℕ} (big : 17<n) : Win n 4 (1,4) (5,2) (2,0) := by
  exact checkMove (k:=3) big (1,4) (5,2) (2,0) (1,4) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1825 big),True.intro⟩
theorem cornerNode100_3359 {n : ℕ} (big : 17<n) : Win n 4 (1,4) (5,2) (3,1) := by
  exact checkMove (k:=3) big (1,4) (5,2) (3,1) (2,3) (5,2) [(2,0),(2,1),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1871 big),⟨(cornerNode100_1875 big),⟨(cornerNode100_1876 big),True.intro⟩⟩⟩
theorem cornerNode100_3360 {n : ℕ} (big : 17<n) : Win n 5 (1,5) (5,2) (2,1) := by
  exact checkMove (k:=4) big (1,5) (5,2) (2,1) (1,4) (5,2) [(1,0),(1,1),(2,0),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_3350 big),⟨(cornerNode100_3357 big),⟨(cornerNode100_3358 big),⟨(cornerNode100_3359 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3361 {n : ℕ} (big : 17<n) : Win n 5 (1,5) (5,2) (4,0) := by
  exact checkMove (k:=4) big (1,5) (5,2) (4,0) (1,4) (5,2) [(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_3359 big),True.intro⟩
theorem cornerNode100_3362 {n : ℕ} (big : 17<n) : Win n 6 (1,5) (6,3) (3,1) := by
  exact checkMove (k:=5) big (1,5) (6,3) (3,1) (1,5) (5,2) [(2,0),(2,1),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_3349 big),⟨(cornerNode100_3360 big),⟨(cornerNode100_3361 big),True.intro⟩⟩⟩
theorem cornerNode100_3363 {n : ℕ} (big : 17<n) : Win n 5 (0,4) (6,3) (3,1) := by
  exact checkMove (k:=4) big (0,4) (6,3) (3,1) (0,4) (4,3) [(2,0),(2,2),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1615 big),⟨(cornerNode100_1624 big),⟨(cornerNode100_1626 big),True.intro⟩⟩⟩
theorem cornerNode100_3364 {n : ℕ} (big : 17<n) : Win n 3 (1,3) (6,3) (2,1) := by
  exact checkMove (k:=2) big (1,3) (6,3) (2,1) (1,3) (4,1) [(1,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1673 big),⟨(cornerNode100_1674 big),True.intro⟩⟩
theorem cornerNode100_3365 {n : ℕ} (big : 17<n) : Win n 4 (1,3) (6,3) (3,1) := by
  exact checkMove (k:=3) big (1,3) (6,3) (3,1) (1,3) (4,3) [(2,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1676 big),⟨(liftBudget (cornerNode100_1677 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_3366 {n : ℕ} (big : 17<n) : Win n 2 (3,1) (6,3) (5,0) := by
  exact checkMove (k:=1) big (3,1) (6,3) (5,0) (4,2) (6,3) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_754 big),True.intro⟩
theorem cornerNode100_3367 {n : ℕ} (big : 17<n) : Win n 3 (2,2) (6,3) (5,1) := by
  exact checkMove (k:=2) big (2,2) (6,3) (5,1) (3,1) (6,3) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3366 big),True.intro⟩
theorem cornerNode100_3368 {n : ℕ} (big : 17<n) : Win n 4 (1,3) (6,3) (4,2) := by
  exact checkMove (k:=3) big (1,3) (6,3) (4,2) (2,2) (6,3) [(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_3367 big),True.intro⟩
theorem cornerNode100_3369 {n : ℕ} (big : 17<n) : Win n 5 (0,4) (6,3) (3,2) := by
  exact checkMove (k:=4) big (0,4) (6,3) (3,2) (1,3) (6,3) [(2,1),(3,1),(4,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3364 big) (by decide : 3≤4)),⟨(cornerNode100_3365 big),⟨(cornerNode100_3368 big),True.intro⟩⟩⟩
theorem cornerNode100_3370 {n : ℕ} (big : 17<n) : Win n 3 (1,3) (6,1) (3,0) := by
  exact checkMove (k:=2) big (1,3) (6,1) (3,0) (1,3) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_4 big),True.intro⟩
theorem cornerNode100_3371 {n : ℕ} (big : 17<n) : Win n 4 (1,3) (6,3) (4,0) := by
  exact checkMove (k:=3) big (1,3) (6,3) (4,0) (1,3) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_3370 big),True.intro⟩
theorem cornerNode100_3372 {n : ℕ} (big : 17<n) : Win n 2 (2,2) (6,3) (4,0) := by
  exact checkMove (k:=1) big (2,2) (6,3) (4,0) (2,2) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1653 big),True.intro⟩
theorem cornerNode100_3373 {n : ℕ} (big : 17<n) : Win n 4 (1,3) (6,3) (5,0) := by
  exact checkMove (k:=3) big (1,3) (6,3) (5,0) (2,2) (6,3) [(4,0),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3372 big) (by decide : 2≤3)),⟨(cornerNode100_3367 big),True.intro⟩⟩
theorem cornerNode100_3374 {n : ℕ} (big : 17<n) : Win n 5 (0,4) (6,3) (5,1) := by
  exact checkMove (k:=4) big (0,4) (6,3) (5,1) (1,3) (6,3) [(4,0),(4,2),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3371 big),⟨(cornerNode100_3368 big),⟨(cornerNode100_3373 big),True.intro⟩⟩⟩
theorem cornerNode100_3375 {n : ℕ} (big : 17<n) : Win n 6 (1,5) (6,3) (4,2) := by
  exact checkMove (k:=5) big (1,5) (6,3) (4,2) (0,4) (6,3) [(3,1),(3,2),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_3363 big),⟨(cornerNode100_3369 big),⟨(cornerNode100_3374 big),True.intro⟩⟩⟩
theorem cornerNode100_3376 {n : ℕ} (big : 17<n) : Win n 7 (2,6) (6,3) (3,2) := by
  exact checkMove (k:=6) big (2,6) (6,3) (3,2) (1,5) (6,3) [(2,1),(2,2),(3,1),(4,2)]
    (by decide) (by decide) ⟨(cornerNode100_3340 big),⟨(cornerNode100_3348 big),⟨(cornerNode100_3362 big),⟨(cornerNode100_3375 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3377 {n : ℕ} (big : 17<n) : Win n 5 (1,5) (6,3) (4,0) := by
  exact checkMove (k:=4) big (1,5) (6,3) (4,0) (1,5) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1776 big),True.intro⟩
theorem cornerNode100_3378 {n : ℕ} (big : 17<n) : Win n 5 (1,5) (8,1) (4,0) := by
  exact checkMove (k:=4) big (1,5) (8,1) (4,0) (1,5) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1776 big),True.intro⟩
theorem cornerNode100_3379 {n : ℕ} (big : 17<n) : Win n 3 (2,4) (8,1) (5,0) := by
  exact checkMove (k:=2) big (2,4) (8,1) (5,0) (3,3) (8,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1261 big),⟨(cornerNode100_1262 big),True.intro⟩⟩
theorem cornerNode100_3380 {n : ℕ} (big : 17<n) : Win n 5 (1,5) (8,1) (6,0) := by
  exact checkMove (k:=4) big (1,5) (8,1) (6,0) (2,4) (8,1) [(5,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3379 big) (by decide : 3≤4)),True.intro⟩
theorem cornerNode100_3381 {n : ℕ} (big : 17<n) : Win n 6 (1,5) (6,3) (5,0) := by
  exact checkMove (k:=5) big (1,5) (6,3) (5,0) (1,5) (8,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_3378 big),⟨(cornerNode100_3380 big),True.intro⟩⟩
theorem cornerNode100_3382 {n : ℕ} (big : 17<n) : Win n 7 (2,6) (6,3) (5,1) := by
  exact checkMove (k:=6) big (2,6) (6,3) (5,1) (1,5) (6,3) [(4,0),(4,2),(5,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3377 big) (by decide : 5≤6)),⟨(cornerNode100_3375 big),⟨(cornerNode100_3381 big),True.intro⟩⟩⟩
theorem cornerNode100_3383 {n : ℕ} (big : 17<n) : Win n 8 (3,7) (6,3) (4,2) := by
  exact checkMove (k:=7) big (3,7) (6,3) (4,2) (2,6) (6,3) [(3,1),(3,2),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_3339 big),⟨(cornerNode100_3376 big),⟨(cornerNode100_3382 big),True.intro⟩⟩⟩
theorem cornerNode100_3384 {n : ℕ} (big : 17<n) : Win n 7 (3,7) (8,1) (4,0) := by
  exact checkMove (k:=6) big (3,7) (8,1) (4,0) (3,7) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1779 big),True.intro⟩
theorem cornerNode100_3385 {n : ℕ} (big : 17<n) : Win n 6 (2,6) (8,1) (5,0) := by
  exact checkMove (k:=5) big (2,6) (8,1) (5,0) (2,6) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_3294 big),True.intro⟩
theorem cornerNode100_3386 {n : ℕ} (big : 17<n) : Win n 7 (3,7) (8,1) (6,0) := by
  exact checkMove (k:=6) big (3,7) (8,1) (6,0) (2,6) (8,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3385 big),True.intro⟩
theorem cornerNode100_3387 {n : ℕ} (big : 17<n) : Win n 8 (3,7) (6,3) (5,0) := by
  exact checkMove (k:=7) big (3,7) (6,3) (5,0) (3,7) (8,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_3384 big),⟨(cornerNode100_3386 big),True.intro⟩⟩
theorem cornerNode100_3388 {n : ℕ} (big : 17<n) : Win n 9 (3,7) (2,3) (5,1) := by
  exact checkMove (k:=8) big (3,7) (2,3) (5,1) (3,7) (6,3) [(4,0),(4,2),(5,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3338 big) (by decide : 7≤8)),⟨(cornerNode100_3383 big),⟨(cornerNode100_3387 big),True.intro⟩⟩⟩
theorem cornerNode100_3389 {n : ℕ} (big : 17<n) : Win n 8 (3,7) (7,3) (4,1) := by
  exact checkMove (k:=7) big (3,7) (7,3) (4,1) (3,7) (6,2) [(3,0),(3,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3299 big),⟨(cornerNode100_3328 big),⟨(cornerNode100_3329 big),True.intro⟩⟩⟩
theorem cornerNode100_3390 {n : ℕ} (big : 17<n) : Win n 7 (2,6) (7,3) (3,1) := by
  exact checkMove (k:=6) big (2,6) (7,3) (3,1) (2,6) (4,3) [(2,0),(2,2),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1787 big),⟨(cornerNode100_1788 big),⟨(cornerNode100_1792 big),True.intro⟩⟩⟩
theorem cornerNode100_3391 {n : ℕ} (big : 17<n) : Win n 7 (2,6) (7,3) (3,2) := by
  exact checkMove (k:=6) big (2,6) (7,3) (3,2) (2,6) (4,0) [(2,1),(2,3),(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_857 big),⟨(cornerNode100_869 big),⟨(cornerNode100_871 big),True.intro⟩⟩⟩
theorem cornerNode100_3392 {n : ℕ} (big : 17<n) : Win n 5 (1,5) (7,3) (3,0) := by
  exact checkMove (k:=4) big (1,5) (7,3) (3,0) (1,5) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_110 big),True.intro⟩
theorem cornerNode100_3393 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (7,3) (2,0) := by
  exact checkMove (k:=3) big (2,4) (7,3) (2,0) (2,4) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_256 big),⟨(cornerNode100_258 big),True.intro⟩⟩
theorem cornerNode100_3394 {n : ℕ} (big : 17<n) : Win n 5 (2,4) (7,3) (2,1) := by
  exact checkMove (k:=4) big (2,4) (7,3) (2,1) (2,4) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_278 big),⟨(liftBudget (cornerNode100_279 big) (by decide : 3≤4)),⟨(cornerNode100_282 big),True.intro⟩⟩⟩
theorem cornerNode100_3395 {n : ℕ} (big : 17<n) : Win n 2 (1,3) (2,3) (0,0) := by
  exact checkMove (k:=1) big (1,3) (2,3) (0,0) (1,2) (2,3) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1616 big),True.intro⟩
theorem cornerNode100_3396 {n : ℕ} (big : 17<n) : Win n 2 (1,3) (2,3) (1,0) := by
  exact checkMove (k:=1) big (1,3) (2,3) (1,0) (0,2) (2,3) [(0,0)]
    (by decide) (by decide) ⟨(cornerNode100_1618 big),True.intro⟩
theorem cornerNode100_3397 {n : ℕ} (big : 17<n) : Win n 3 (2,4) (2,3) (1,1) := by
  exact checkMove (k:=2) big (2,4) (2,3) (1,1) (1,3) (2,3) [(0,0),(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_3395 big),⟨(cornerNode100_3396 big),True.intro⟩⟩
theorem cornerNode100_3398 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (2,3) (3,1) := by
  exact checkMove (k:=3) big (2,4) (2,3) (3,1) (3,3) (2,3) [(3,0),(4,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1846 big) (by decide : 2≤3)),⟨(cornerNode100_1847 big),True.intro⟩⟩
theorem cornerNode100_3399 {n : ℕ} (big : 17<n) : Win n 5 (2,4) (7,3) (2,2) := by
  exact checkMove (k:=4) big (2,4) (7,3) (2,2) (2,4) (2,3) [(1,1),(3,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3397 big) (by decide : 3≤4)),⟨(cornerNode100_3398 big),True.intro⟩⟩
theorem cornerNode100_3400 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (7,3) (3,0) := by
  exact checkMove (k:=3) big (2,4) (7,3) (3,0) (2,4) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_3320 big),True.intro⟩
theorem cornerNode100_3401 {n : ℕ} (big : 17<n) : Win n 5 (2,4) (7,3) (3,2) := by
  exact checkMove (k:=4) big (2,4) (7,3) (3,2) (2,4) (4,0) [(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_855 big),True.intro⟩
theorem cornerNode100_3402 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (7,3) (3,0) := by
  exact checkMove (k:=2) big (3,3) (7,3) (3,0) (3,2) (7,3) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_2759 big),True.intro⟩
theorem cornerNode100_3403 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (7,3) (3,1) := by
  exact checkMove (k:=2) big (3,3) (7,3) (3,1) (3,3) (5,1) [(2,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_378 big),⟨(cornerNode100_550 big),True.intro⟩⟩
theorem cornerNode100_3404 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (7,3) (5,0) := by
  exact checkMove (k:=2) big (3,3) (7,3) (5,0) (3,3) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_552 big),True.intro⟩
theorem cornerNode100_3405 {n : ℕ} (big : 17<n) : Win n 2 (4,1) (7,3) (6,0) := by
  exact checkMove (k:=1) big (4,1) (7,3) (6,0) (5,2) (7,3) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_439 big),True.intro⟩
theorem cornerNode100_3406 {n : ℕ} (big : 17<n) : Win n 3 (3,2) (7,3) (6,1) := by
  exact checkMove (k:=2) big (3,2) (7,3) (6,1) (4,1) (7,3) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_3405 big),True.intro⟩
theorem cornerNode100_3407 {n : ℕ} (big : 17<n) : Win n 4 (3,3) (7,3) (5,2) := by
  exact checkMove (k:=3) big (3,3) (7,3) (5,2) (3,2) (7,3) [(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_3406 big),True.intro⟩
theorem cornerNode100_3408 {n : ℕ} (big : 17<n) : Win n 5 (2,4) (7,3) (4,1) := by
  exact checkMove (k:=4) big (2,4) (7,3) (4,1) (3,3) (7,3) [(3,0),(3,1),(5,0),(5,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3402 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_3403 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_3404 big) (by decide : 3≤4)),⟨(cornerNode100_3407 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3409 {n : ℕ} (big : 17<n) : Win n 3 (2,3) (7,3) (3,1) := by
  exact checkMove (k:=2) big (2,3) (7,3) (3,1) (2,3) (5,1) [(2,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_158 big),⟨(cornerNode100_161 big),True.intro⟩⟩
theorem cornerNode100_3410 {n : ℕ} (big : 17<n) : Win n 3 (2,3) (5,3) (3,0) := by
  exact checkMove (k:=2) big (2,3) (5,3) (3,0) (2,3) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_158 big),True.intro⟩
theorem cornerNode100_3411 {n : ℕ} (big : 17<n) : Win n 2 (2,3) (5,3) (4,0) := by
  exact checkMove (k:=1) big (2,3) (5,3) (4,0) (3,2) (5,3) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_461 big),True.intro⟩
theorem cornerNode100_3412 {n : ℕ} (big : 17<n) : Win n 4 (2,3) (7,3) (4,1) := by
  exact checkMove (k:=3) big (2,3) (7,3) (4,1) (2,3) (5,3) [(3,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_3410 big),⟨(liftBudget (cornerNode100_3411 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_3413 {n : ℕ} (big : 17<n) : Win n 4 (2,3) (7,3) (5,2) := by
  exact checkMove (k:=3) big (2,3) (7,3) (5,2) (3,2) (7,3) [(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_3406 big),True.intro⟩
theorem cornerNode100_3414 {n : ℕ} (big : 17<n) : Win n 5 (2,4) (7,3) (4,2) := by
  exact checkMove (k:=4) big (2,4) (7,3) (4,2) (2,3) (7,3) [(3,1),(4,1),(5,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3409 big) (by decide : 3≤4)),⟨(cornerNode100_3412 big),⟨(cornerNode100_3413 big),True.intro⟩⟩⟩
theorem cornerNode100_3415 {n : ℕ} (big : 17<n) : Win n 6 (1,5) (7,3) (3,1) := by
  exact checkMove (k:=5) big (1,5) (7,3) (3,1) (2,4) (7,3) [(2,0),(2,1),(2,2),(3,0),(3,2),(4,1),(4,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3393 big) (by decide : 4≤5)),⟨(cornerNode100_3394 big),⟨(cornerNode100_3399 big),⟨(liftBudget (cornerNode100_3400 big) (by decide : 4≤5)),⟨(cornerNode100_3401 big),⟨(cornerNode100_3408 big),⟨(cornerNode100_3414 big),True.intro⟩⟩⟩⟩⟩⟩⟩
theorem cornerNode100_3416 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (4,3) (2,0) := by
  exact checkMove (k:=3) big (2,4) (4,3) (2,0) (2,4) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_2188 big),True.intro⟩
theorem cornerNode100_3417 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (4,3) (2,2) := by
  exact checkMove (k:=3) big (2,4) (4,3) (2,2) (2,4) (4,1) [(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_831 big),True.intro⟩
theorem cornerNode100_3418 {n : ℕ} (big : 17<n) : Win n 3 (1,3) (4,3) (3,1) := by
  exact checkMove (k:=2) big (1,3) (4,3) (3,1) (1,2) (4,3) [(2,0),(3,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1621 big) (by decide : 1≤2)),⟨(cornerNode100_1622 big),True.intro⟩⟩
theorem cornerNode100_3419 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (4,3) (3,0) := by
  exact checkMove (k:=3) big (2,4) (4,3) (3,0) (1,3) (4,3) [(2,0),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_1676 big),⟨(cornerNode100_3418 big),True.intro⟩⟩
theorem cornerNode100_3420 {n : ℕ} (big : 17<n) : Win n 5 (2,4) (7,3) (3,1) := by
  exact checkMove (k:=4) big (2,4) (7,3) (3,1) (2,4) (4,3) [(2,0),(2,2),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_3416 big),⟨(cornerNode100_3417 big),⟨(cornerNode100_3419 big),True.intro⟩⟩⟩
theorem cornerNode100_3421 {n : ℕ} (big : 17<n) : Win n 6 (1,5) (7,3) (3,2) := by
  exact checkMove (k:=5) big (1,5) (7,3) (3,2) (2,4) (7,3) [(2,1),(2,2),(3,1),(4,1),(4,2)]
    (by decide) (by decide) ⟨(cornerNode100_3394 big),⟨(cornerNode100_3399 big),⟨(cornerNode100_3420 big),⟨(cornerNode100_3408 big),⟨(cornerNode100_3414 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3422 {n : ℕ} (big : 17<n) : Win n 4 (3,3) (7,3) (4,1) := by
  exact checkMove (k:=3) big (3,3) (7,3) (4,1) (3,3) (5,3) [(3,0),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1943 big),⟨(liftBudget (cornerNode100_1944 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_3423 {n : ℕ} (big : 17<n) : Win n 1 (4,2) (7,3) (5,0) := by
  exact checkMove (k:=0) big (4,2) (7,3) (5,0) (4,2) (5,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_3424 {n : ℕ} (big : 17<n) : Win n 2 (4,2) (7,3) (6,0) := by
  exact checkMove (k:=1) big (4,2) (7,3) (6,0) (5,2) (7,3) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_439 big),True.intro⟩
theorem cornerNode100_3425 {n : ℕ} (big : 17<n) : Win n 3 (3,3) (7,3) (6,1) := by
  exact checkMove (k:=2) big (3,3) (7,3) (6,1) (4,2) (7,3) [(5,0),(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3423 big) (by decide : 1≤2)),⟨(cornerNode100_3424 big),True.intro⟩⟩
theorem cornerNode100_3426 {n : ℕ} (big : 17<n) : Win n 5 (2,4) (7,3) (5,2) := by
  exact checkMove (k:=4) big (2,4) (7,3) (5,2) (3,3) (7,3) [(4,1),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_3422 big),⟨(liftBudget (cornerNode100_3425 big) (by decide : 3≤4)),True.intro⟩⟩
theorem cornerNode100_3427 {n : ℕ} (big : 17<n) : Win n 6 (1,5) (7,3) (4,2) := by
  exact checkMove (k:=5) big (1,5) (7,3) (4,2) (2,4) (7,3) [(3,1),(3,2),(4,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_3420 big),⟨(cornerNode100_3401 big),⟨(cornerNode100_3408 big),⟨(cornerNode100_3426 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3428 {n : ℕ} (big : 17<n) : Win n 5 (1,5) (7,3) (5,0) := by
  exact checkMove (k:=4) big (1,5) (7,3) (5,0) (1,5) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1546 big),True.intro⟩
theorem cornerNode100_3429 {n : ℕ} (big : 17<n) : Win n 3 (2,3) (7,1) (4,0) := by
  exact checkMove (k:=2) big (2,3) (7,1) (4,0) (2,3) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1579 big),True.intro⟩
theorem cornerNode100_3430 {n : ℕ} (big : 17<n) : Win n 4 (2,3) (7,3) (5,0) := by
  exact checkMove (k:=3) big (2,3) (7,3) (5,0) (2,3) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_3429 big),True.intro⟩
theorem cornerNode100_3431 {n : ℕ} (big : 17<n) : Win n 2 (3,2) (7,3) (5,0) := by
  exact checkMove (k:=1) big (3,2) (7,3) (5,0) (3,2) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_70 big),True.intro⟩
theorem cornerNode100_3432 {n : ℕ} (big : 17<n) : Win n 4 (2,3) (7,3) (6,0) := by
  exact checkMove (k:=3) big (2,3) (7,3) (6,0) (3,2) (7,3) [(5,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3431 big) (by decide : 2≤3)),⟨(cornerNode100_3406 big),True.intro⟩⟩
theorem cornerNode100_3433 {n : ℕ} (big : 17<n) : Win n 5 (2,4) (7,3) (6,1) := by
  exact checkMove (k:=4) big (2,4) (7,3) (6,1) (2,3) (7,3) [(5,0),(5,2),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_3430 big),⟨(cornerNode100_3413 big),⟨(cornerNode100_3432 big),True.intro⟩⟩⟩
theorem cornerNode100_3434 {n : ℕ} (big : 17<n) : Win n 6 (1,5) (7,3) (5,2) := by
  exact checkMove (k:=5) big (1,5) (7,3) (5,2) (2,4) (7,3) [(4,1),(4,2),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_3408 big),⟨(cornerNode100_3414 big),⟨(cornerNode100_3433 big),True.intro⟩⟩⟩
theorem cornerNode100_3435 {n : ℕ} (big : 17<n) : Win n 7 (2,6) (7,3) (4,1) := by
  exact checkMove (k:=6) big (2,6) (7,3) (4,1) (1,5) (7,3) [(3,0),(3,1),(3,2),(4,2),(5,0),(5,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3392 big) (by decide : 5≤6)),⟨(cornerNode100_3415 big),⟨(cornerNode100_3421 big),⟨(cornerNode100_3427 big),⟨(liftBudget (cornerNode100_3428 big) (by decide : 5≤6)),⟨(cornerNode100_3434 big),True.intro⟩⟩⟩⟩⟩⟩
theorem cornerNode100_3436 {n : ℕ} (big : 17<n) : Win n 6 (1,5) (7,3) (4,1) := by
  exact checkMove (k:=5) big (1,5) (7,3) (4,1) (1,5) (6,2) [(3,0),(3,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3316 big),⟨(cornerNode100_3323 big),⟨(cornerNode100_3326 big),True.intro⟩⟩⟩
theorem cornerNode100_3437 {n : ℕ} (big : 17<n) : Win n 3 (2,4) (7,1) (4,0) := by
  exact checkMove (k:=2) big (2,4) (7,1) (4,0) (2,3) (7,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_71 big),⟨(cornerNode100_74 big),True.intro⟩⟩
theorem cornerNode100_3438 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (7,3) (5,0) := by
  exact checkMove (k:=3) big (2,4) (7,3) (5,0) (2,4) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_3437 big),True.intro⟩
theorem cornerNode100_3439 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (7,3) (6,0) := by
  exact checkMove (k:=3) big (2,4) (7,3) (6,0) (3,3) (7,3) [(5,0),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_3404 big),⟨(cornerNode100_3425 big),True.intro⟩⟩
theorem cornerNode100_3440 {n : ℕ} (big : 17<n) : Win n 6 (1,5) (7,3) (6,1) := by
  exact checkMove (k:=5) big (1,5) (7,3) (6,1) (2,4) (7,3) [(5,0),(5,2),(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3438 big) (by decide : 4≤5)),⟨(cornerNode100_3426 big),⟨(liftBudget (cornerNode100_3439 big) (by decide : 4≤5)),True.intro⟩⟩⟩
theorem cornerNode100_3441 {n : ℕ} (big : 17<n) : Win n 7 (2,6) (7,3) (5,2) := by
  exact checkMove (k:=6) big (2,6) (7,3) (5,2) (1,5) (7,3) [(4,1),(4,2),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_3436 big),⟨(cornerNode100_3427 big),⟨(cornerNode100_3440 big),True.intro⟩⟩⟩
theorem cornerNode100_3442 {n : ℕ} (big : 17<n) : Win n 8 (3,7) (7,3) (4,2) := by
  exact checkMove (k:=7) big (3,7) (7,3) (4,2) (2,6) (7,3) [(3,1),(3,2),(4,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_3390 big),⟨(cornerNode100_3391 big),⟨(cornerNode100_3435 big),⟨(cornerNode100_3441 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3443 {n : ℕ} (big : 17<n) : Win n 6 (2,6) (7,3) (5,0) := by
  exact checkMove (k:=5) big (2,6) (7,3) (5,0) (2,6) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_3294 big),True.intro⟩
theorem cornerNode100_3444 {n : ℕ} (big : 17<n) : Win n 6 (2,6) (9,1) (5,0) := by
  exact checkMove (k:=5) big (2,6) (9,1) (5,0) (2,6) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_3294 big),True.intro⟩
theorem cornerNode100_3445 {n : ℕ} (big : 17<n) : Win n 4 (3,5) (9,1) (6,0) := by
  exact checkMove (k:=3) big (3,5) (9,1) (6,0) (4,4) (9,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1282 big),⟨(cornerNode100_1283 big),True.intro⟩⟩
theorem cornerNode100_3446 {n : ℕ} (big : 17<n) : Win n 6 (2,6) (9,1) (7,0) := by
  exact checkMove (k:=5) big (2,6) (9,1) (7,0) (3,5) (9,1) [(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3445 big) (by decide : 4≤5)),True.intro⟩
theorem cornerNode100_3447 {n : ℕ} (big : 17<n) : Win n 7 (2,6) (7,3) (6,0) := by
  exact checkMove (k:=6) big (2,6) (7,3) (6,0) (2,6) (9,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_3444 big),⟨(cornerNode100_3446 big),True.intro⟩⟩
theorem cornerNode100_3448 {n : ℕ} (big : 17<n) : Win n 8 (3,7) (7,3) (6,1) := by
  exact checkMove (k:=7) big (3,7) (7,3) (6,1) (2,6) (7,3) [(5,0),(5,2),(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3443 big) (by decide : 6≤7)),⟨(cornerNode100_3441 big),⟨(cornerNode100_3447 big),True.intro⟩⟩⟩
theorem cornerNode100_3449 {n : ℕ} (big : 17<n) : Win n 9 (3,7) (2,3) (5,2) := by
  exact checkMove (k:=8) big (3,7) (2,3) (5,2) (3,7) (7,3) [(4,1),(4,2),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_3389 big),⟨(cornerNode100_3442 big),⟨(cornerNode100_3448 big),True.intro⟩⟩⟩
theorem cornerNode100_3450 {n : ℕ} (big : 17<n) : Win n 10 (3,7) (2,6) (4,2) := by
  exact checkMove (k:=9) big (3,7) (2,6) (4,2) (3,7) (2,3) [(3,1),(5,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_3337 big),⟨(cornerNode100_3388 big),⟨(cornerNode100_3449 big),True.intro⟩⟩⟩
theorem cornerNode100_3451 {n : ℕ} (big : 17<n) : Win n 7 (3,7) (5,2) (2,3) := by
  exact checkMove (k:=6) big (3,7) (5,2) (2,3) (3,7) (4,2) [(1,3),(1,4),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_1803 big),⟨(cornerNode100_1808 big),⟨(liftBudget (cornerNode100_1809 big) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem cornerNode100_3452 {n : ℕ} (big : 17<n) : Win n 4 (2,6) (3,2) (0,3) := by
  exact checkMove (k:=3) big (2,6) (3,2) (0,3) (1,5) (3,2) [(1,3)]
    (by decide) (by decide) ⟨(cornerNode100_848 big),True.intro⟩
theorem cornerNode100_3453 {n : ℕ} (big : 17<n) : Win n 2 (2,6) (3,2) (0,4) := by
  exact checkMove (k:=1) big (2,6) (3,2) (0,4) (2,6) (1,2) [(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_118 big),True.intro⟩
theorem cornerNode100_3454 {n : ℕ} (big : 17<n) : Win n 4 (2,6) (3,2) (2,4) := by
  exact checkMove (k:=3) big (2,6) (3,2) (2,4) (1,6) (3,2) [(1,3)]
    (by decide) (by decide) ⟨(cornerNode100_1636 big),True.intro⟩
theorem cornerNode100_3455 {n : ℕ} (big : 17<n) : Win n 5 (3,7) (3,2) (1,3) := by
  exact checkMove (k:=4) big (3,7) (3,2) (1,3) (2,6) (3,2) [(0,3),(0,4),(2,4)]
    (by decide) (by decide) ⟨(cornerNode100_3452 big),⟨(liftBudget (cornerNode100_3453 big) (by decide : 2≤4)),⟨(cornerNode100_3454 big),True.intro⟩⟩⟩
theorem cornerNode100_3456 {n : ℕ} (big : 17<n) : Win n 3 (2,7) (3,2) (1,5) := by
  exact checkMove (k:=2) big (2,7) (3,2) (1,5) (2,7) (3,4) [(0,5),(0,6)]
    (by decide) (by decide) ⟨(cornerNode100_1742 big),⟨(liftBudget (cornerNode100_1743 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_3457 {n : ℕ} (big : 17<n) : Win n 5 (3,7) (3,2) (2,5) := by
  exact checkMove (k:=4) big (3,7) (3,2) (2,5) (2,7) (3,2) [(1,5),(2,4)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3456 big) (by decide : 3≤4)),⟨(cornerNode100_1637 big),True.intro⟩⟩
theorem cornerNode100_3458 {n : ℕ} (big : 17<n) : Win n 6 (3,7) (5,2) (2,4) := by
  exact checkMove (k:=5) big (3,7) (5,2) (2,4) (3,7) (3,2) [(1,3),(1,5),(2,5)]
    (by decide) (by decide) ⟨(cornerNode100_3455 big),⟨(liftBudget (cornerNode100_2080 big) (by decide : 4≤5)),⟨(cornerNode100_3457 big),True.intro⟩⟩⟩
theorem cornerNode100_3459 {n : ℕ} (big : 17<n) : Win n 5 (3,5) (5,2) (2,3) := by
  exact checkMove (k:=4) big (3,5) (5,2) (2,3) (3,5) (4,2) [(1,3),(1,4)]
    (by decide) (by decide) ⟨(cornerNode100_300 big),⟨(liftBudget (cornerNode100_304 big) (by decide : 3≤4)),True.intro⟩⟩
theorem cornerNode100_3460 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (5,2) (3,3) := by
  exact checkMove (k:=5) big (3,6) (5,2) (3,3) (3,5) (5,2) [(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_3459 big),True.intro⟩
theorem cornerNode100_3461 {n : ℕ} (big : 17<n) : Win n 7 (3,7) (5,2) (4,4) := by
  exact checkMove (k:=6) big (3,7) (5,2) (4,4) (3,6) (5,2) [(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_3460 big),True.intro⟩
theorem cornerNode100_3462 {n : ℕ} (big : 17<n) : Win n 8 (3,7) (6,2) (3,3) := by
  exact checkMove (k:=7) big (3,7) (6,2) (3,3) (3,7) (5,2) [(2,3),(2,4),(4,4)]
    (by decide) (by decide) ⟨(cornerNode100_3451 big),⟨(liftBudget (cornerNode100_3458 big) (by decide : 6≤7)),⟨(cornerNode100_3461 big),True.intro⟩⟩⟩
theorem cornerNode100_3463 {n : ℕ} (big : 17<n) : Win n 6 (3,7) (4,2) (2,3) := by
  exact checkMove (k:=5) big (3,7) (4,2) (2,3) (2,6) (4,2) [(1,3),(1,4),(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_216 big),⟨(liftBudget (cornerNode100_219 big) (by decide : 3≤5)),⟨(cornerNode100_221 big),True.intro⟩⟩⟩
theorem cornerNode100_3464 {n : ℕ} (big : 17<n) : Win n 5 (3,7) (4,2) (2,5) := by
  exact checkMove (k:=4) big (3,7) (4,2) (2,5) (3,7) (3,3) [(1,4),(1,6)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1160 big) (by decide : 3≤4)),⟨(cornerNode100_1148 big),True.intro⟩⟩
theorem cornerNode100_3465 {n : ℕ} (big : 17<n) : Win n 3 (2,6) (4,3) (1,4) := by
  exact checkMove (k:=2) big (2,6) (4,3) (1,4) (2,6) (3,3) [(0,4),(0,5)]
    (by decide) (by decide) ⟨(cornerNode100_217 big),⟨(liftBudget (cornerNode100_218 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_3466 {n : ℕ} (big : 17<n) : Win n 4 (3,7) (4,3) (2,4) := by
  exact checkMove (k:=3) big (3,7) (4,3) (2,4) (2,6) (4,3) [(1,4)]
    (by decide) (by decide) ⟨(cornerNode100_3465 big),True.intro⟩
theorem cornerNode100_3467 {n : ℕ} (big : 17<n) : Win n 5 (3,7) (4,2) (3,5) := by
  exact checkMove (k:=4) big (3,7) (4,2) (3,5) (3,7) (4,3) [(2,4)]
    (by decide) (by decide) ⟨(cornerNode100_3466 big),True.intro⟩
theorem cornerNode100_3468 {n : ℕ} (big : 17<n) : Win n 7 (3,7) (6,2) (3,4) := by
  exact checkMove (k:=6) big (3,7) (6,2) (3,4) (3,7) (4,2) [(2,3),(2,5),(3,5)]
    (by decide) (by decide) ⟨(cornerNode100_3463 big),⟨(liftBudget (cornerNode100_3464 big) (by decide : 5≤6)),⟨(liftBudget (cornerNode100_3467 big) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem cornerNode100_3469 {n : ℕ} (big : 17<n) : Win n 7 (4,5) (6,2) (3,3) := by
  exact checkMove (k:=6) big (4,5) (6,2) (3,3) (4,5) (4,4) [(2,3),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_1894 big),⟨(cornerNode100_1900 big),True.intro⟩⟩
theorem cornerNode100_3470 {n : ℕ} (big : 17<n) : Win n 8 (4,6) (6,2) (4,3) := by
  exact checkMove (k:=7) big (4,6) (6,2) (4,3) (4,5) (6,2) [(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_3469 big),True.intro⟩
theorem cornerNode100_3471 {n : ℕ} (big : 17<n) : Win n 9 (3,7) (6,2) (5,4) := by
  exact checkMove (k:=8) big (3,7) (6,2) (5,4) (4,6) (6,2) [(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_3470 big),True.intro⟩
theorem cornerNode100_3472 {n : ℕ} (big : 17<n) : Win n 10 (3,7) (2,6) (4,3) := by
  exact checkMove (k:=9) big (3,7) (2,6) (4,3) (3,7) (6,2) [(3,3),(3,4),(5,4)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3462 big) (by decide : 8≤9)),⟨(liftBudget (cornerNode100_3468 big) (by decide : 7≤9)),⟨(cornerNode100_3471 big),True.intro⟩⟩⟩
theorem cornerNode100_3473 {n : ℕ} (big : 17<n) : Win n 6 (3,7) (5,3) (3,4) := by
  exact checkMove (k:=5) big (3,7) (5,3) (3,4) (3,6) (5,3) [(2,4)]
    (by decide) (by decide) ⟨(cornerNode100_1844 big),True.intro⟩
theorem cornerNode100_3474 {n : ℕ} (big : 17<n) : Win n 7 (3,7) (2,6) (4,5) := by
  exact checkMove (k:=6) big (3,7) (2,6) (4,5) (3,7) (5,3) [(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_3473 big),True.intro⟩
theorem cornerNode100_3475 {n : ℕ} (big : 17<n) : Win n 6 (4,7) (2,1) (5,0) := by
  exact checkMove (k:=5) big (4,7) (2,1) (5,0) (5,6) (2,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_2111 big),⟨(cornerNode100_2119 big),True.intro⟩⟩
theorem cornerNode100_3476 {n : ℕ} (big : 17<n) : Win n 7 (4,7) (2,6) (4,0) := by
  exact checkMove (k:=6) big (4,7) (2,6) (4,0) (4,7) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3475 big),True.intro⟩
theorem cornerNode100_3477 {n : ℕ} (big : 17<n) : Win n 6 (4,7) (5,1) (2,0) := by
  exact checkMove (k:=5) big (4,7) (5,1) (2,0) (3,6) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_227 big),⟨(cornerNode100_228 big),True.intro⟩⟩
theorem cornerNode100_3478 {n : ℕ} (big : 17<n) : Win n 7 (4,7) (6,2) (3,0) := by
  exact checkMove (k:=6) big (4,7) (6,2) (3,0) (4,7) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_3477 big),True.intro⟩
theorem cornerNode100_3479 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (6,2) (2,0) := by
  exact checkMove (k:=5) big (3,6) (6,2) (2,0) (3,6) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_227 big),⟨(cornerNode100_228 big),True.intro⟩⟩
theorem cornerNode100_3480 {n : ℕ} (big : 17<n) : Win n 5 (2,5) (6,2) (1,0) := by
  exact checkMove (k:=4) big (2,5) (6,2) (1,0) (2,5) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_224 big),⟨(cornerNode100_226 big),True.intro⟩⟩
theorem cornerNode100_3481 {n : ℕ} (big : 17<n) : Win n 5 (2,5) (6,2) (1,1) := by
  exact checkMove (k:=4) big (2,5) (6,2) (1,1) (1,4) (6,2) [(0,0),(0,1),(1,0),(2,0),(2,1)]
    (by decide) (by decide) ⟨(cornerNode100_3302 big),⟨(cornerNode100_3308 big),⟨(cornerNode100_3311 big),⟨(cornerNode100_3312 big),⟨(cornerNode100_3313 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3482 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (5,1) (1,0) := by
  exact checkMove (k:=3) big (2,5) (5,1) (1,0) (1,4) (5,1) [(0,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_3309 big),⟨(cornerNode100_3310 big),True.intro⟩⟩
theorem cornerNode100_3483 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (5,1) (3,0) := by
  exact checkMove (k:=3) big (2,5) (5,1) (3,0) (1,4) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_3310 big),True.intro⟩
theorem cornerNode100_3484 {n : ℕ} (big : 17<n) : Win n 5 (2,5) (6,2) (2,0) := by
  exact checkMove (k:=4) big (2,5) (6,2) (2,0) (2,5) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_3482 big),⟨(cornerNode100_3483 big),True.intro⟩⟩
theorem cornerNode100_3485 {n : ℕ} (big : 17<n) : Win n 5 (2,5) (6,2) (3,0) := by
  exact checkMove (k:=4) big (2,5) (6,2) (3,0) (2,5) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_226 big),True.intro⟩
theorem cornerNode100_3486 {n : ℕ} (big : 17<n) : Win n 5 (2,5) (6,2) (3,1) := by
  exact checkMove (k:=4) big (2,5) (6,2) (3,1) (2,4) (6,2) [(2,0),(2,1),(3,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_3317 big),⟨(cornerNode100_3318 big),⟨(cornerNode100_3321 big),⟨(cornerNode100_3322 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3487 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (6,2) (2,1) := by
  exact checkMove (k:=5) big (3,6) (6,2) (2,1) (2,5) (6,2) [(1,0),(1,1),(2,0),(3,0),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_3480 big),⟨(cornerNode100_3481 big),⟨(cornerNode100_3484 big),⟨(cornerNode100_3485 big),⟨(cornerNode100_3486 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_3488 {n : ℕ} (big : 17<n) : Win n 5 (3,6) (5,1) (2,0) := by
  exact checkMove (k:=4) big (3,6) (5,1) (2,0) (2,5) (5,1) [(1,0),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_3482 big),⟨(cornerNode100_3483 big),True.intro⟩⟩
theorem cornerNode100_3489 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (6,2) (3,0) := by
  exact checkMove (k:=5) big (3,6) (6,2) (3,0) (3,6) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_3488 big),True.intro⟩
theorem cornerNode100_3490 {n : ℕ} (big : 17<n) : Win n 5 (2,5) (6,2) (5,0) := by
  exact checkMove (k:=4) big (2,5) (6,2) (5,0) (2,4) (6,2) [(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_3322 big),True.intro⟩
theorem cornerNode100_3491 {n : ℕ} (big : 17<n) : Win n 6 (3,6) (6,2) (4,1) := by
  exact checkMove (k:=5) big (3,6) (6,2) (4,1) (2,5) (6,2) [(3,0),(3,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3485 big),⟨(cornerNode100_3486 big),⟨(cornerNode100_3490 big),True.intro⟩⟩⟩
theorem cornerNode100_3492 {n : ℕ} (big : 17<n) : Win n 7 (4,7) (6,2) (3,1) := by
  exact checkMove (k:=6) big (4,7) (6,2) (3,1) (3,6) (6,2) [(2,0),(2,1),(3,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_3479 big),⟨(cornerNode100_3487 big),⟨(cornerNode100_3489 big),⟨(cornerNode100_3491 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3493 {n : ℕ} (big : 17<n) : Win n 7 (4,7) (6,2) (5,0) := by
  exact checkMove (k:=6) big (4,7) (6,2) (5,0) (3,6) (6,2) [(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_3491 big),True.intro⟩
theorem cornerNode100_3494 {n : ℕ} (big : 17<n) : Win n 8 (4,7) (2,6) (4,1) := by
  exact checkMove (k:=7) big (4,7) (2,6) (4,1) (4,7) (6,2) [(3,0),(3,1),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3478 big),⟨(cornerNode100_3492 big),⟨(cornerNode100_3493 big),True.intro⟩⟩⟩
theorem cornerNode100_3495 {n : ℕ} (big : 17<n) : Win n 9 (4,7) (2,3) (3,1) := by
  exact checkMove (k:=8) big (4,7) (2,3) (3,1) (4,6) (2,3) [(3,0),(4,0),(4,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3334 big) (by decide : 7≤8)),⟨(liftBudget (cornerNode100_3335 big) (by decide : 7≤8)),⟨(liftBudget (cornerNode100_3336 big) (by decide : 7≤8)),True.intro⟩⟩⟩
theorem cornerNode100_3496 {n : ℕ} (big : 17<n) : Win n 7 (4,7) (6,1) (3,0) := by
  exact checkMove (k:=6) big (4,7) (6,1) (3,0) (4,7) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_2005 big),True.intro⟩
theorem cornerNode100_3497 {n : ℕ} (big : 17<n) : Win n 8 (4,7) (6,3) (4,0) := by
  exact checkMove (k:=7) big (4,7) (6,3) (4,0) (4,7) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_3496 big),True.intro⟩
theorem cornerNode100_3498 {n : ℕ} (big : 17<n) : Win n 7 (3,6) (6,3) (3,1) := by
  exact checkMove (k:=6) big (3,6) (6,3) (3,1) (3,6) (4,3) [(2,0),(2,2),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1829 big),⟨(cornerNode100_1830 big),⟨(cornerNode100_1839 big),True.intro⟩⟩⟩
theorem cornerNode100_3499 {n : ℕ} (big : 17<n) : Win n 6 (2,5) (6,3) (2,1) := by
  exact checkMove (k:=5) big (2,5) (6,3) (2,1) (2,5) (3,3) [(1,0),(1,2),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_129 big),⟨(cornerNode100_137 big),⟨(cornerNode100_138 big),True.intro⟩⟩⟩
theorem cornerNode100_3500 {n : ℕ} (big : 17<n) : Win n 4 (1,4) (3,0) (0,1) := by
  exact checkMove (k:=3) big (1,4) (3,0) (0,1) (0,3) (3,0) [(1,1)]
    (by decide) (by decide) ⟨(cornerNode100_3341 big),True.intro⟩
theorem cornerNode100_3501 {n : ℕ} (big : 17<n) : Win n 4 (1,4) (3,0) (0,2) := by
  exact checkMove (k:=3) big (1,4) (3,0) (0,2) (1,4) (3,1) [(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_81 big),True.intro⟩
theorem cornerNode100_3502 {n : ℕ} (big : 17<n) : Win n 4 (1,4) (3,0) (2,2) := by
  exact checkMove (k:=3) big (1,4) (3,0) (2,2) (2,4) (3,0) [(1,1)]
    (by decide) (by decide) ⟨(cornerNode100_837 big),True.intro⟩
theorem cornerNode100_3503 {n : ℕ} (big : 17<n) : Win n 5 (2,5) (3,0) (1,1) := by
  exact checkMove (k:=4) big (2,5) (3,0) (1,1) (1,4) (3,0) [(0,1),(0,2),(2,2)]
    (by decide) (by decide) ⟨(cornerNode100_3500 big),⟨(cornerNode100_3501 big),⟨(cornerNode100_3502 big),True.intro⟩⟩⟩
theorem cornerNode100_3504 {n : ℕ} (big : 17<n) : Win n 3 (2,5) (3,0) (1,3) := by
  exact checkMove (k:=2) big (2,5) (3,0) (1,3) (2,5) (3,2) [(0,3),(0,4)]
    (by decide) (by decide) ⟨(cornerNode100_103 big),⟨(liftBudget (cornerNode100_104 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_3505 {n : ℕ} (big : 17<n) : Win n 4 (2,5) (3,0) (2,3) := by
  exact checkMove (k:=3) big (2,5) (3,0) (2,3) (2,5) (3,1) [(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_22 big),True.intro⟩
theorem cornerNode100_3506 {n : ℕ} (big : 17<n) : Win n 6 (2,5) (6,3) (2,2) := by
  exact checkMove (k:=5) big (2,5) (6,3) (2,2) (2,5) (3,0) [(1,1),(1,3),(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_3503 big),⟨(liftBudget (cornerNode100_3504 big) (by decide : 3≤5)),⟨(liftBudget (cornerNode100_3505 big) (by decide : 4≤5)),True.intro⟩⟩⟩
theorem cornerNode100_3507 {n : ℕ} (big : 17<n) : Win n 5 (2,5) (5,2) (2,0) := by
  exact checkMove (k:=4) big (2,5) (5,2) (2,0) (2,5) (4,1) [(1,0)]
    (by decide) (by decide) ⟨(cornerNode100_1833 big),True.intro⟩
theorem cornerNode100_3508 {n : ℕ} (big : 17<n) : Win n 5 (2,5) (5,2) (2,1) := by
  exact checkMove (k:=4) big (2,5) (5,2) (2,1) (1,4) (5,2) [(1,0),(1,1),(2,0),(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_3350 big),⟨(cornerNode100_3357 big),⟨(cornerNode100_3358 big),⟨(cornerNode100_3359 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3509 {n : ℕ} (big : 17<n) : Win n 5 (2,5) (5,2) (4,0) := by
  exact checkMove (k:=4) big (2,5) (5,2) (4,0) (1,4) (5,2) [(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_3359 big),True.intro⟩
theorem cornerNode100_3510 {n : ℕ} (big : 17<n) : Win n 6 (2,5) (6,3) (3,1) := by
  exact checkMove (k:=5) big (2,5) (6,3) (3,1) (2,5) (5,2) [(2,0),(2,1),(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_3507 big),⟨(cornerNode100_3508 big),⟨(cornerNode100_3509 big),True.intro⟩⟩⟩
theorem cornerNode100_3511 {n : ℕ} (big : 17<n) : Win n 5 (1,4) (6,3) (3,1) := by
  exact checkMove (k:=4) big (1,4) (6,3) (3,1) (1,4) (4,3) [(2,0),(2,2),(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_1835 big),⟨(cornerNode100_1836 big),⟨(cornerNode100_1837 big),True.intro⟩⟩⟩
theorem cornerNode100_3512 {n : ℕ} (big : 17<n) : Win n 5 (1,4) (6,3) (3,2) := by
  exact checkMove (k:=4) big (1,4) (6,3) (3,2) (1,3) (6,3) [(2,1),(3,1),(4,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3364 big) (by decide : 3≤4)),⟨(cornerNode100_3365 big),⟨(cornerNode100_3368 big),True.intro⟩⟩⟩
theorem cornerNode100_3513 {n : ℕ} (big : 17<n) : Win n 5 (1,4) (6,3) (5,1) := by
  exact checkMove (k:=4) big (1,4) (6,3) (5,1) (1,3) (6,3) [(4,0),(4,2),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_3371 big),⟨(cornerNode100_3368 big),⟨(cornerNode100_3373 big),True.intro⟩⟩⟩
theorem cornerNode100_3514 {n : ℕ} (big : 17<n) : Win n 6 (2,5) (6,3) (4,2) := by
  exact checkMove (k:=5) big (2,5) (6,3) (4,2) (1,4) (6,3) [(3,1),(3,2),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_3511 big),⟨(cornerNode100_3512 big),⟨(cornerNode100_3513 big),True.intro⟩⟩⟩
theorem cornerNode100_3515 {n : ℕ} (big : 17<n) : Win n 7 (3,6) (6,3) (3,2) := by
  exact checkMove (k:=6) big (3,6) (6,3) (3,2) (2,5) (6,3) [(2,1),(2,2),(3,1),(4,2)]
    (by decide) (by decide) ⟨(cornerNode100_3499 big),⟨(cornerNode100_3506 big),⟨(cornerNode100_3510 big),⟨(cornerNode100_3514 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_3516 {n : ℕ} (big : 17<n) : Win n 5 (2,5) (6,1) (3,0) := by
  exact checkMove (k:=4) big (2,5) (6,1) (3,0) (2,5) (5,1) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_226 big),True.intro⟩
theorem cornerNode100_3517 {n : ℕ} (big : 17<n) : Win n 6 (2,5) (6,3) (4,0) := by
  exact checkMove (k:=5) big (2,5) (6,3) (4,0) (2,5) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_3516 big),True.intro⟩
theorem cornerNode100_3518 {n : ℕ} (big : 17<n) : Win n 4 (2,4) (6,3) (4,0) := by
  exact checkMove (k:=3) big (2,4) (6,3) (4,0) (2,4) (6,1) [(3,0)]
    (by decide) (by decide) ⟨(cornerNode100_2190 big),True.intro⟩

#print axioms cornerNode100_3518
end OMA.S_oeis_a225551.SolUpper100
