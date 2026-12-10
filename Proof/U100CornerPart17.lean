import SolRing
import U100CornerPart01
import U100CornerPart02
import U100CornerPart03
import U100CornerPart04
import U100CornerPart05
import U100CornerPart07
import U100CornerPart08
import U100CornerPart09
import U100CornerPart10
import U100CornerPart11
import U100CornerPart12
import U100CornerPart13
import U100CornerPart14
import U100CornerPart15
import U100CornerPart16
import U100Track

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolHandoff.RingCert
set_option maxHeartbeats 3000000
set_option linter.unnecessarySeqFocus false

theorem cornerNode100_4257 {n : ℕ} (big : 17<n) : Win n 7 (5,7) (4,4) (2,7) := by
  exact checkMove (k:=6) big (5,7) (4,4) (2,7) (4,8) (4,4) [(1,6),(1,8),(2,8),(3,6)]
    (by decide) (by decide) ⟨(cornerNode100_4230 big),⟨(liftBudget (cornerNode100_4240 big) (by decide : 5≤6)),⟨(cornerNode100_4254 big),⟨(liftBudget (cornerNode100_4256 big) (by decide : 5≤6)),True.intro⟩⟩⟩⟩
theorem cornerNode100_4263 {n : ℕ} (big : 17<n) : Win n 5 (4,6) (4,7) (1,5) := by
  simpa [Prod.swap] using (p1340 big)
theorem cornerNode100_4264 {n : ℕ} (big : 17<n) : Win n 4 (4,6) (4,7) (1,6) := by
  exact checkMove (k:=3) big (4,6) (4,7) (1,6) (3,5) (4,7) [(0,5),(0,6),(1,5)]
    (by decide) (by decide) ⟨(cornerNode100_2206 big),⟨(liftBudget (cornerNode100_2207 big) (by decide : 2≤3)),⟨(cornerNode100_2208 big),True.intro⟩⟩⟩
theorem cornerNode100_4265 {n : ℕ} (big : 17<n) : Win n 6 (5,7) (4,7) (2,6) := by
  exact checkMove (k:=5) big (5,7) (4,7) (2,6) (4,6) (4,7) [(1,5),(1,6)]
    (by decide) (by decide) ⟨(cornerNode100_4263 big),⟨(liftBudget (cornerNode100_4264 big) (by decide : 4≤5)),True.intro⟩⟩
theorem cornerNode100_4266 {n : ℕ} (big : 17<n) : Win n 1 (2,8) (4,7) (0,9) := by
  exact checkMove (k:=0) big (2,8) (4,7) (0,9) (2,8) (0,11) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4267 {n : ℕ} (big : 17<n) : Win n 2 (3,9) (4,7) (0,8) := by
  exact checkMove (k:=1) big (3,9) (4,7) (0,8) (2,8) (4,7) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4266 big),True.intro⟩
theorem cornerNode100_4268 {n : ℕ} (big : 17<n) : Win n 4 (3,9) (4,7) (0,9) := by
  exact checkMove (k:=3) big (3,9) (4,7) (0,9) (3,9) (1,7) [(0,10)]
    (by decide) (by decide) ⟨(cornerNode100_4044 big),True.intro⟩
theorem cornerNode100_4269 {n : ℕ} (big : 17<n) : Win n 4 (3,9) (4,7) (1,9) := by
  exact checkMove (k:=3) big (3,9) (4,7) (1,9) (3,9) (1,7) [(0,9),(0,10)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4042 big) (by decide : 2≤3)),⟨(cornerNode100_4044 big),True.intro⟩⟩
theorem cornerNode100_4270 {n : ℕ} (big : 17<n) : Win n 5 (4,8) (4,7) (1,8) := by
  exact checkMove (k:=4) big (4,8) (4,7) (1,8) (3,9) (4,7) [(0,8),(0,9),(1,9)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4267 big) (by decide : 2≤4)),⟨(cornerNode100_4268 big),⟨(cornerNode100_4269 big),True.intro⟩⟩⟩
theorem cornerNode100_4271 {n : ℕ} (big : 17<n) : Win n 1 (2,10) (4,7) (0,9) := by
  exact checkMove (k:=0) big (2,10) (4,7) (0,9) (2,10) (0,7) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4272 {n : ℕ} (big : 17<n) : Win n 2 (3,9) (4,7) (0,10) := by
  exact checkMove (k:=1) big (3,9) (4,7) (0,10) (2,10) (4,7) [(0,9)]
    (by decide) (by decide) ⟨(cornerNode100_4271 big),True.intro⟩
theorem cornerNode100_4273 {n : ℕ} (big : 17<n) : Win n 4 (3,9) (4,7) (1,8) := by
  exact checkMove (k:=3) big (3,9) (4,7) (1,8) (3,9) (3,7) [(0,8),(0,9)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4180 big) (by decide : 2≤3)),⟨(cornerNode100_4181 big),True.intro⟩⟩
theorem cornerNode100_4274 {n : ℕ} (big : 17<n) : Win n 5 (4,8) (4,7) (1,9) := by
  exact checkMove (k:=4) big (4,8) (4,7) (1,9) (3,9) (4,7) [(0,8),(0,9),(0,10),(1,8)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4267 big) (by decide : 2≤4)),⟨(cornerNode100_4268 big),⟨(liftBudget (cornerNode100_4272 big) (by decide : 2≤4)),⟨(cornerNode100_4273 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4275 {n : ℕ} (big : 17<n) : Win n 6 (5,7) (4,7) (2,8) := by
  exact checkMove (k:=5) big (5,7) (4,7) (2,8) (4,8) (4,7) [(1,8),(1,9)]
    (by decide) (by decide) ⟨(cornerNode100_4270 big),⟨(cornerNode100_4274 big),True.intro⟩⟩
theorem cornerNode100_4276 {n : ℕ} (big : 17<n) : Win n 7 (5,7) (4,4) (3,7) := by
  exact checkMove (k:=6) big (5,7) (4,4) (3,7) (5,7) (4,7) [(2,6),(2,8)]
    (by decide) (by decide) ⟨(cornerNode100_4265 big),⟨(cornerNode100_4275 big),True.intro⟩⟩
theorem cornerNode100_4277 {n : ℕ} (big : 17<n) : Win n 8 (6,7) (4,4) (3,6) := by
  exact checkMove (k:=7) big (6,7) (4,4) (3,6) (5,7) (4,4) [(2,5),(2,7),(3,7)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4224 big) (by decide : 6≤7)),⟨(cornerNode100_4257 big),⟨(cornerNode100_4276 big),True.intro⟩⟩⟩
theorem cornerNode100_4278 {n : ℕ} (big : 17<n) : Win n 9 (6,7) (5,3) (4,6) := by
  exact checkMove (k:=8) big (6,7) (5,3) (4,6) (6,7) (4,4) [(3,6),(3,7)]
    (by decide) (by decide) ⟨(cornerNode100_4277 big),⟨(cornerNode100_4222 big),True.intro⟩⟩
theorem cornerNode100_4279 {n : ℕ} (big : 17<n) : Win n 10 (6,7) (2,6) (4,5) := by
  exact checkMove (k:=9) big (6,7) (2,6) (4,5) (6,7) (5,3) [(3,4),(3,6),(4,6)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3943 big) (by decide : 8≤9)),⟨(cornerNode100_4223 big),⟨(cornerNode100_4278 big),True.intro⟩⟩⟩
theorem cornerNode100_4280 {n : ℕ} (big : 17<n) : Win n 7 (7,7) (2,6) (4,0) := by
  exact checkMove (k:=6) big (7,7) (2,6) (4,0) (7,7) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2480 big),True.intro⟩
theorem cornerNode100_4281 {n : ℕ} (big : 17<n) : Win n 9 (7,7) (2,6) (4,1) := by
  exact checkMove (k:=8) big (7,7) (2,6) (4,1) (7,7) (2,2) [(3,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_2482 big),⟨(cornerNode100_2495 big),⟨(cornerNode100_2567 big),True.intro⟩⟩⟩
theorem cornerNode100_4282 {n : ℕ} (big : 17<n) : Win n 8 (7,7) (2,3) (3,1) := by
  exact checkMove (k:=7) big (7,7) (2,3) (3,1) (6,6) (2,3) [(3,0),(4,0),(4,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2640 big) (by decide : 6≤7)),⟨(liftBudget (cornerNode100_2641 big) (by decide : 6≤7)),⟨(cornerNode100_2646 big),True.intro⟩⟩⟩
theorem cornerNode100_4283 {n : ℕ} (big : 17<n) : Win n 7 (7,7) (3,2) (4,0) := by
  exact checkMove (k:=6) big (7,7) (3,2) (4,0) (7,7) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2480 big),True.intro⟩
theorem cornerNode100_4284 {n : ℕ} (big : 17<n) : Win n 7 (7,7) (3,2) (6,0) := by
  exact checkMove (k:=6) big (7,7) (3,2) (6,0) (7,7) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_2493 big),True.intro⟩
theorem cornerNode100_4285 {n : ℕ} (big : 17<n) : Win n 8 (7,7) (3,2) (6,1) := by
  exact checkMove (k:=7) big (7,7) (3,2) (6,1) (6,6) (3,2) [(5,1),(6,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_3616 big),⟨(liftBudget (cornerNode100_2734 big) (by decide : 6≤7)),⟨(cornerNode100_3623 big),⟨(cornerNode100_3624 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4286 {n : ℕ} (big : 17<n) : Win n 9 (7,7) (2,3) (5,1) := by
  exact checkMove (k:=8) big (7,7) (2,3) (5,1) (7,7) (3,2) [(4,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4283 big) (by decide : 7≤8)),⟨(liftBudget (cornerNode100_4284 big) (by decide : 7≤8)),⟨(cornerNode100_4285 big),True.intro⟩⟩⟩
theorem cornerNode100_4287 {n : ℕ} (big : 17<n) : Win n 8 (6,6) (2,3) (6,1) := by
  exact checkMove (k:=7) big (6,6) (2,3) (6,1) (6,6) (3,2) [(5,1),(6,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_3616 big),⟨(liftBudget (cornerNode100_2734 big) (by decide : 6≤7)),⟨(cornerNode100_3623 big),⟨(cornerNode100_3624 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4288 {n : ℕ} (big : 17<n) : Win n 5 (5,5) (8,3) (6,0) := by
  exact checkMove (k:=4) big (5,5) (8,3) (6,0) (5,5) (8,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1239 big),True.intro⟩
theorem cornerNode100_4289 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (8,3) (7,1) := by
  simpa [Prod.swap] using (liftBudget (p940 big) (by decide : 4≤5))
theorem cornerNode100_4290 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (8,3) (6,2) := by
  simpa [Prod.swap] using (p941 big)
theorem cornerNode100_4291 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (8,3) (7,0) := by
  exact checkMove (k:=5) big (5,5) (8,3) (7,0) (4,4) (8,3) [(6,0),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2799 big) (by decide : 4≤5)),⟨(cornerNode100_4289 big),True.intro⟩⟩
theorem cornerNode100_4292 {n : ℕ} (big : 17<n) : Win n 7 (5,5) (2,3) (7,1) := by
  exact checkMove (k:=6) big (5,5) (2,3) (7,1) (5,5) (8,3) [(6,0),(6,2),(7,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4288 big) (by decide : 5≤6)),⟨(cornerNode100_4290 big),⟨(cornerNode100_4291 big),True.intro⟩⟩⟩
theorem cornerNode100_4293 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (9,3) (6,1) := by
  exact checkMove (k:=5) big (5,5) (9,3) (6,1) (5,4) (9,3) [(5,0),(5,1),(5,2),(6,2),(7,0),(7,2)]
    (by decide) (by decide) ⟨(cornerNode100_3095 big),⟨(cornerNode100_3107 big),⟨(cornerNode100_3108 big),⟨(cornerNode100_3114 big),⟨(liftBudget (cornerNode100_3115 big) (by decide : 4≤5)),⟨(cornerNode100_3119 big),True.intro⟩⟩⟩⟩⟩⟩
theorem cornerNode100_4294 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (9,3) (6,2) := by
  exact checkMove (k:=5) big (5,5) (9,3) (6,2) (5,4) (9,3) [(5,1),(5,2),(6,1),(7,2)]
    (by decide) (by decide) ⟨(cornerNode100_3107 big),⟨(cornerNode100_3108 big),⟨(cornerNode100_3129 big),⟨(cornerNode100_3119 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4295 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (9,3) (7,0) := by
  exact checkMove (k:=3) big (4,4) (9,3) (7,0) (4,4) (9,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_2502 big),True.intro⟩
theorem cornerNode100_4296 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (9,3) (7,2) := by
  exact checkMove (k:=4) big (4,4) (9,3) (7,2) (5,3) (9,3) [(6,1),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_3106 big),⟨(liftBudget (cornerNode100_3118 big) (by decide : 3≤4)),True.intro⟩⟩
theorem cornerNode100_4297 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (9,3) (7,0) := by
  simpa [Prod.swap] using (p302 big)
theorem cornerNode100_4298 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (9,3) (8,0) := by
  exact checkMove (k:=3) big (4,4) (9,3) (8,0) (5,3) (9,3) [(7,0),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_4297 big),⟨(cornerNode100_3118 big),True.intro⟩⟩
theorem cornerNode100_4299 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (9,3) (8,1) := by
  exact checkMove (k:=5) big (5,5) (9,3) (8,1) (4,4) (9,3) [(7,0),(7,2),(8,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4295 big) (by decide : 4≤5)),⟨(cornerNode100_4296 big),⟨(liftBudget (cornerNode100_4298 big) (by decide : 4≤5)),True.intro⟩⟩⟩
theorem cornerNode100_4300 {n : ℕ} (big : 17<n) : Win n 7 (5,5) (2,3) (7,2) := by
  exact checkMove (k:=6) big (5,5) (2,3) (7,2) (5,5) (9,3) [(6,1),(6,2),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_4293 big),⟨(cornerNode100_4294 big),⟨(cornerNode100_4299 big),True.intro⟩⟩⟩
theorem cornerNode100_4301 {n : ℕ} (big : 17<n) : Win n 8 (6,6) (2,3) (6,2) := by
  exact checkMove (k:=7) big (6,6) (2,3) (6,2) (5,5) (2,3) [(5,1),(5,2),(6,1),(7,1),(7,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2645 big) (by decide : 6≤7)),⟨(liftBudget (cornerNode100_2472 big) (by decide : 6≤7)),⟨(cornerNode100_2775 big),⟨(cornerNode100_4292 big),⟨(cornerNode100_4300 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_4302 {n : ℕ} (big : 17<n) : Win n 9 (7,7) (2,3) (5,2) := by
  exact checkMove (k:=8) big (7,7) (2,3) (5,2) (6,6) (2,3) [(4,2),(5,1),(6,1),(6,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2646 big) (by decide : 7≤8)),⟨(cornerNode100_2757 big),⟨(cornerNode100_4287 big),⟨(cornerNode100_4301 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4303 {n : ℕ} (big : 17<n) : Win n 10 (7,7) (2,6) (4,2) := by
  exact checkMove (k:=9) big (7,7) (2,6) (4,2) (7,7) (2,3) [(3,1),(5,1),(5,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4282 big) (by decide : 8≤9)),⟨(cornerNode100_4286 big),⟨(cornerNode100_4302 big),True.intro⟩⟩⟩
theorem cornerNode100_4304 {n : ℕ} (big : 17<n) : Win n 9 (7,7) (2,4) (3,2) := by
  exact checkMove (k:=8) big (7,7) (2,4) (3,2) (6,6) (2,4) [(3,1),(4,1),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_2647 big),⟨(cornerNode100_2476 big),⟨(cornerNode100_2682 big),True.intro⟩⟩⟩
theorem cornerNode100_4305 {n : ℕ} (big : 17<n) : Win n 9 (7,7) (2,4) (5,2) := by
  exact checkMove (k:=8) big (7,7) (2,4) (5,2) (6,6) (2,4) [(4,1),(4,3),(5,3),(6,1),(6,2),(6,3)]
    (by decide) (by decide) ⟨(cornerNode100_2476 big),⟨(cornerNode100_2682 big),⟨(cornerNode100_2637 big),⟨(cornerNode100_3700 big),⟨(cornerNode100_3747 big),⟨(cornerNode100_3770 big),True.intro⟩⟩⟩⟩⟩⟩
theorem cornerNode100_4306 {n : ℕ} (big : 17<n) : Win n 9 (7,7) (2,4) (5,3) := by
  exact checkMove (k:=8) big (7,7) (2,4) (5,3) (6,6) (2,4) [(4,3),(5,2),(6,2),(6,3)]
    (by decide) (by decide) ⟨(cornerNode100_2682 big),⟨(cornerNode100_2635 big),⟨(cornerNode100_3747 big),⟨(cornerNode100_3770 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4307 {n : ℕ} (big : 17<n) : Win n 10 (7,7) (2,6) (4,3) := by
  exact checkMove (k:=9) big (7,7) (2,6) (4,3) (7,7) (2,4) [(3,2),(5,2),(5,3)]
    (by decide) (by decide) ⟨(cornerNode100_4304 big),⟨(cornerNode100_4305 big),⟨(cornerNode100_4306 big),True.intro⟩⟩⟩
theorem cornerNode100_4308 {n : ℕ} (big : 17<n) : Win n 1 (6,2) (4,6) (6,0) := by
  exact checkMove (k:=0) big (6,2) (4,6) (6,0) (6,2) (4,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4309 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (4,6) (5,0) := by
  exact checkMove (k:=1) big (6,3) (4,6) (5,0) (6,2) (4,6) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_4308 big),True.intro⟩
theorem cornerNode100_4310 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (4,6) (6,0) := by
  exact checkMove (k:=2) big (6,3) (4,6) (6,0) (6,3) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_430 big),True.intro⟩
theorem cornerNode100_4311 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (4,0) (7,1) := by
  exact checkMove (k:=3) big (6,3) (4,0) (7,1) (6,3) (8,4) [(6,0),(6,1),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_3752 big),⟨(cornerNode100_3753 big),⟨(liftBudget (cornerNode100_3754 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_4312 {n : ℕ} (big : 17<n) : Win n 5 (6,3) (4,6) (6,1) := by
  exact checkMove (k:=4) big (6,3) (4,6) (6,1) (6,3) (4,0) [(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_4311 big),True.intro⟩
theorem cornerNode100_4313 {n : ℕ} (big : 17<n) : Win n 6 (5,4) (4,6) (5,1) := by
  exact checkMove (k:=5) big (5,4) (4,6) (5,1) (6,3) (4,6) [(5,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4309 big) (by decide : 2≤5)),⟨(liftBudget (cornerNode100_4310 big) (by decide : 3≤5)),⟨(cornerNode100_4312 big),True.intro⟩⟩⟩
theorem cornerNode100_4314 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (7,3) (5,0) := by
  exact checkMove (k:=4) big (5,4) (7,3) (5,0) (5,4) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1927 big),True.intro⟩
theorem cornerNode100_4315 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (4,0) (6,1) := by
  exact checkMove (k:=4) big (5,4) (4,0) (6,1) (6,3) (4,0) [(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_4311 big),True.intro⟩
theorem cornerNode100_4316 {n : ℕ} (big : 17<n) : Win n 6 (5,4) (7,3) (5,2) := by
  exact checkMove (k:=5) big (5,4) (7,3) (5,2) (5,4) (4,0) [(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_4315 big),True.intro⟩
theorem cornerNode100_4317 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (7,3) (6,0) := by
  exact checkMove (k:=4) big (5,4) (7,3) (6,0) (5,4) (7,2) [(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_669 big),True.intro⟩
theorem cornerNode100_4318 {n : ℕ} (big : 17<n) : Win n 7 (5,4) (4,6) (6,1) := by
  exact checkMove (k:=6) big (5,4) (4,6) (6,1) (5,4) (7,3) [(5,0),(5,2),(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4314 big) (by decide : 5≤6)),⟨(cornerNode100_4316 big),⟨(liftBudget (cornerNode100_4317 big) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem cornerNode100_4319 {n : ℕ} (big : 17<n) : Win n 6 (5,4) (8,2) (5,1) := by
  simpa [Prod.swap] using (liftBudget (swapWin (p1247 big)) (by decide : 5≤6))
theorem cornerNode100_4320 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (8,2) (6,1) := by
  exact checkMove (k:=3) big (5,4) (8,2) (6,1) (5,3) (8,2) [(5,0),(5,1),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1299 big),⟨(cornerNode100_1300 big),⟨(cornerNode100_1301 big),True.intro⟩⟩⟩
theorem cornerNode100_4321 {n : ℕ} (big : 17<n) : Win n 7 (5,4) (4,6) (6,2) := by
  exact checkMove (k:=6) big (5,4) (4,6) (6,2) (5,4) (8,2) [(5,1),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_4319 big),⟨(liftBudget (cornerNode100_4320 big) (by decide : 4≤6)),True.intro⟩⟩
theorem cornerNode100_4322 {n : ℕ} (big : 17<n) : Win n 8 (6,5) (4,6) (5,2) := by
  exact checkMove (k:=7) big (6,5) (4,6) (5,2) (5,4) (4,6) [(5,1),(6,1),(6,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4313 big) (by decide : 6≤7)),⟨(cornerNode100_4318 big),⟨(cornerNode100_4321 big),True.intro⟩⟩⟩
theorem cornerNode100_4323 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (4,3) (5,1) := by
  exact checkMove (k:=5) big (6,5) (4,3) (5,1) (6,4) (4,3) [(5,0),(6,0),(6,2)]
    (by decide) (by decide) ⟨(cornerNode100_1340 big),⟨(liftBudget (cornerNode100_1341 big) (by decide : 4≤5)),⟨(cornerNode100_1342 big),True.intro⟩⟩⟩
theorem cornerNode100_4324 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (4,3) (7,1) := by
  exact checkMove (k:=6) big (6,5) (4,3) (7,1) (6,5) (8,3) [(6,0),(6,2),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_3083 big),⟨(cornerNode100_3088 big),⟨(cornerNode100_3093 big),True.intro⟩⟩⟩
theorem cornerNode100_4325 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (4,3) (7,2) := by
  exact checkMove (k:=6) big (6,5) (4,3) (7,2) (6,5) (9,3) [(6,1),(6,2),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_3120 big),⟨(cornerNode100_3130 big),⟨(cornerNode100_3133 big),True.intro⟩⟩⟩
theorem cornerNode100_4326 {n : ℕ} (big : 17<n) : Win n 8 (6,5) (4,6) (6,2) := by
  exact checkMove (k:=7) big (6,5) (4,6) (6,2) (6,5) (4,3) [(5,1),(7,1),(7,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4323 big) (by decide : 6≤7)),⟨(cornerNode100_4324 big),⟨(cornerNode100_4325 big),True.intro⟩⟩⟩
theorem cornerNode100_4327 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (4,6) (6,3) := by
  exact checkMove (k:=6) big (6,5) (4,6) (6,3) (6,5) (6,4) [(5,2),(7,2)]
    (by decide) (by decide) ⟨(cornerNode100_2609 big),⟨(cornerNode100_2632 big),True.intro⟩⟩
theorem cornerNode100_4328 {n : ℕ} (big : 17<n) : Win n 9 (6,6) (4,6) (5,3) := by
  exact checkMove (k:=8) big (6,6) (4,6) (5,3) (6,5) (4,6) [(5,2),(6,2),(6,3)]
    (by decide) (by decide) ⟨(cornerNode100_4322 big),⟨(cornerNode100_4326 big),⟨(liftBudget (cornerNode100_4327 big) (by decide : 7≤8)),True.intro⟩⟩⟩
theorem cornerNode100_4329 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (8,5) (6,1) := by
  exact checkMove (k:=4) big (6,4) (8,5) (6,1) (6,4) (6,3) [(5,0),(5,1),(7,0),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_1348 big),⟨(cornerNode100_756 big),⟨(cornerNode100_1350 big),⟨(cornerNode100_762 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4330 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (8,5) (6,2) := by
  exact checkMove (k:=4) big (6,4) (8,5) (6,2) (6,4) (6,3) [(5,1),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_756 big),⟨(cornerNode100_762 big),True.intro⟩⟩
theorem cornerNode100_4331 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (8,5) (6,0) := by
  exact checkMove (k:=2) big (6,3) (8,5) (6,0) (6,3) (8,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_685 big),True.intro⟩
theorem cornerNode100_4332 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (8,5) (6,1) := by
  exact checkMove (k:=2) big (6,3) (8,5) (6,1) (6,3) (8,1) [(5,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_685 big),⟨(cornerNode100_687 big),True.intro⟩⟩
theorem cornerNode100_4333 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (8,5) (7,0) := by
  simpa [Prod.swap] using (p992 big)
theorem cornerNode100_4334 {n : ℕ} (big : 17<n) : Win n 4 (6,4) (8,5) (7,1) := by
  exact checkMove (k:=3) big (6,4) (8,5) (7,1) (6,3) (8,5) [(6,0),(6,1),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_4331 big),⟨(cornerNode100_4332 big),⟨(liftBudget (cornerNode100_4333 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_4335 {n : ℕ} (big : 17<n) : Win n 6 (6,4) (4,1) (7,2) := by
  exact checkMove (k:=5) big (6,4) (4,1) (7,2) (6,4) (8,5) [(6,1),(6,2),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_4329 big),⟨(cornerNode100_4330 big),⟨(liftBudget (cornerNode100_4334 big) (by decide : 4≤5)),True.intro⟩⟩⟩
theorem cornerNode100_4336 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (4,1) (6,2) := by
  exact checkMove (k:=6) big (6,5) (4,1) (6,2) (6,4) (4,1) [(7,2)]
    (by decide) (by decide) ⟨(cornerNode100_4335 big),True.intro⟩
theorem cornerNode100_4337 {n : ℕ} (big : 17<n) : Win n 8 (6,5) (4,6) (5,3) := by
  exact checkMove (k:=7) big (6,5) (4,6) (5,3) (6,5) (4,1) [(6,2)]
    (by decide) (by decide) ⟨(cornerNode100_4336 big),True.intro⟩
theorem cornerNode100_4338 {n : ℕ} (big : 17<n) : Win n 4 (7,4) (4,2) (5,0) := by
  exact checkMove (k:=3) big (7,4) (4,2) (5,0) (6,3) (4,2) [(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_673 big),True.intro⟩
theorem cornerNode100_4339 {n : ℕ} (big : 17<n) : Win n 6 (7,4) (4,6) (6,1) := by
  exact checkMove (k:=5) big (7,4) (4,6) (6,1) (7,4) (4,2) [(5,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4338 big) (by decide : 4≤5)),⟨(cornerNode100_2581 big),⟨(cornerNode100_3714 big),True.intro⟩⟩⟩
theorem cornerNode100_4340 {n : ℕ} (big : 17<n) : Win n 6 (7,4) (4,6) (6,2) := by
  exact checkMove (k:=5) big (7,4) (4,6) (6,2) (7,4) (4,2) [(6,1),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2580 big) (by decide : 4≤5)),⟨(cornerNode100_3714 big),True.intro⟩⟩
theorem cornerNode100_4341 {n : ℕ} (big : 17<n) : Win n 6 (7,4) (4,6) (7,1) := by
  exact checkMove (k:=5) big (7,4) (4,6) (7,1) (7,4) (7,3) [(6,0),(6,1),(8,0),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_2868 big),⟨(liftBudget (cornerNode100_1439 big) (by decide : 4≤5)),⟨(cornerNode100_2872 big),⟨(liftBudget (cornerNode100_1445 big) (by decide : 4≤5)),True.intro⟩⟩⟩⟩
theorem cornerNode100_4342 {n : ℕ} (big : 17<n) : Win n 4 (7,4) (12,1) (9,0) := by
  exact checkMove (k:=3) big (7,4) (12,1) (9,0) (7,4) (11,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2617 big),True.intro⟩
theorem cornerNode100_4343 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (7,1) (10,0) := by
  exact checkMove (k:=4) big (7,4) (7,1) (10,0) (7,4) (12,1) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_4342 big),True.intro⟩
theorem cornerNode100_4344 {n : ℕ} (big : 17<n) : Win n 6 (7,4) (7,3) (9,0) := by
  exact checkMove (k:=5) big (7,4) (7,3) (9,0) (7,4) (7,1) [(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_4343 big),True.intro⟩
theorem cornerNode100_4345 {n : ℕ} (big : 17<n) : Win n 2 (7,2) (11,3) (6,0) := by
  exact checkMove (k:=1) big (7,2) (11,3) (6,0) (7,2) (5,3) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_464 big),True.intro⟩
theorem cornerNode100_4346 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (11,3) (7,0) := by
  exact checkMove (k:=2) big (8,3) (11,3) (7,0) (7,2) (11,3) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_4345 big),True.intro⟩
theorem cornerNode100_4347 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (6,8) (8,0) := by
  exact checkMove (k:=0) big (8,2) (6,8) (8,0) (8,2) (6,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4348 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (6,8) (7,0) := by
  exact checkMove (k:=1) big (8,3) (6,8) (7,0) (8,2) (6,8) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_4347 big),True.intro⟩
theorem cornerNode100_4349 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (6,8) (8,0) := by
  exact checkMove (k:=2) big (8,3) (6,8) (8,0) (8,3) (6,1) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_1471 big),True.intro⟩
theorem cornerNode100_4350 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (6,8) (8,1) := by
  exact checkMove (k:=2) big (8,3) (6,8) (8,1) (8,3) (6,1) [(8,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_2526 big),⟨(cornerNode100_1471 big),True.intro⟩⟩
theorem cornerNode100_4351 {n : ℕ} (big : 17<n) : Win n 4 (8,3) (11,3) (7,1) := by
  exact checkMove (k:=3) big (8,3) (11,3) (7,1) (8,3) (6,8) [(7,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4348 big) (by decide : 2≤3)),⟨(cornerNode100_4349 big),⟨(cornerNode100_4350 big),True.intro⟩⟩⟩
theorem cornerNode100_4353 {n : ℕ} (big : 17<n) : Win n 4 (8,3) (11,3) (9,0) := by
  simpa [Prod.swap] using (liftBudget (swapWin (p1387 big)) (by decide : 3≤4))
theorem cornerNode100_4354 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (11,3) (8,1) := by
  exact checkMove (k:=4) big (7,4) (11,3) (8,1) (8,3) (11,3) [(7,0),(7,1),(9,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4346 big) (by decide : 3≤4)),⟨(cornerNode100_4351 big),⟨(cornerNode100_4353 big),True.intro⟩⟩⟩
theorem cornerNode100_4355 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (9,1) (7,0) := by
  simpa [Prod.swap] using (swapWin (p1397 big))
theorem cornerNode100_4356 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (11,3) (7,1) := by
  simpa [Prod.swap] using (liftBudget (swapWin (p1488 big)) (by decide : 3≤4))
theorem cornerNode100_4358 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (11,3) (8,1) := by
  simpa [Prod.swap] using (swapWin (p1448 big))
theorem cornerNode100_4361 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (11,3) (9,2) := by
  simpa [Prod.swap] using (swapWin (p1487 big))
theorem cornerNode100_4362 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (11,3) (8,2) := by
  exact checkMove (k:=4) big (7,4) (11,3) (8,2) (6,3) (11,3) [(7,1),(8,1),(9,2)]
    (by decide) (by decide) ⟨(cornerNode100_4356 big),⟨(cornerNode100_4358 big),⟨(cornerNode100_4361 big),True.intro⟩⟩⟩
theorem cornerNode100_4363 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (11,3) (10,0) := by
  simpa [Prod.swap] using (swapWin (p1389 big))
theorem cornerNode100_4364 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (11,3) (10,1) := by
  exact checkMove (k:=4) big (7,4) (11,3) (10,1) (8,3) (11,3) [(9,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_4353 big),⟨(liftBudget (cornerNode100_4363 big) (by decide : 2≤4)),True.intro⟩⟩
theorem cornerNode100_4365 {n : ℕ} (big : 17<n) : Win n 6 (7,4) (7,3) (9,2) := by
  exact checkMove (k:=5) big (7,4) (7,3) (9,2) (7,4) (11,3) [(8,1),(8,2),(10,1)]
    (by decide) (by decide) ⟨(cornerNode100_4354 big),⟨(cornerNode100_4362 big),⟨(cornerNode100_4364 big),True.intro⟩⟩⟩
theorem cornerNode100_4366 {n : ℕ} (big : 17<n) : Win n 7 (7,4) (4,6) (8,1) := by
  exact checkMove (k:=6) big (7,4) (4,6) (8,1) (7,4) (7,3) [(8,0),(9,0),(9,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2872 big) (by decide : 5≤6)),⟨(cornerNode100_4344 big),⟨(cornerNode100_4365 big),True.intro⟩⟩⟩
theorem cornerNode100_4367 {n : ℕ} (big : 17<n) : Win n 8 (6,5) (4,6) (7,2) := by
  exact checkMove (k:=7) big (6,5) (4,6) (7,2) (7,4) (4,6) [(6,1),(6,2),(7,1),(8,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4339 big) (by decide : 6≤7)),⟨(liftBudget (cornerNode100_4340 big) (by decide : 6≤7)),⟨(liftBudget (cornerNode100_4341 big) (by decide : 6≤7)),⟨(cornerNode100_4366 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4368 {n : ℕ} (big : 17<n) : Win n 9 (6,6) (4,6) (6,3) := by
  exact checkMove (k:=8) big (6,6) (4,6) (6,3) (6,5) (4,6) [(5,2),(5,3),(6,2),(7,2)]
    (by decide) (by decide) ⟨(cornerNode100_4322 big),⟨(cornerNode100_4337 big),⟨(cornerNode100_4326 big),⟨(cornerNode100_4367 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4369 {n : ℕ} (big : 17<n) : Win n 10 (6,6) (2,6) (5,4) := by
  exact checkMove (k:=9) big (6,6) (2,6) (5,4) (6,6) (4,6) [(5,3),(6,3)]
    (by decide) (by decide) ⟨(cornerNode100_4328 big),⟨(cornerNode100_4368 big),True.intro⟩⟩
theorem cornerNode100_4370 {n : ℕ} (big : 17<n) : Win n 11 (7,7) (2,6) (4,5) := by
  exact checkMove (k:=10) big (7,7) (2,6) (4,5) (6,6) (2,6) [(3,4),(5,4)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2722 big) (by decide : 9≤10)),⟨(cornerNode100_4369 big),True.intro⟩⟩
theorem cornerNode100_4371 {n : ℕ} (big : 17<n) : Win n 7 (8,7) (2,6) (4,0) := by
  exact checkMove (k:=6) big (8,7) (2,6) (4,0) (8,7) (2,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_2842 big),True.intro⟩
theorem cornerNode100_4372 {n : ℕ} (big : 17<n) : Win n 9 (8,7) (2,6) (4,1) := by
  exact checkMove (k:=8) big (8,7) (2,6) (4,1) (8,7) (2,2) [(3,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_2887 big),⟨(cornerNode100_2890 big),⟨(cornerNode100_2905 big),True.intro⟩⟩⟩
theorem cornerNode100_4373 {n : ℕ} (big : 17<n) : Win n 10 (8,7) (2,6) (4,2) := by
  exact checkMove (k:=9) big (8,7) (2,6) (4,2) (8,7) (2,3) [(3,1),(5,1),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_2915 big),⟨(cornerNode100_3017 big),⟨(cornerNode100_3136 big),True.intro⟩⟩⟩
theorem cornerNode100_4374 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (2,4) (3,1) := by
  exact checkMove (k:=7) big (7,6) (2,4) (3,1) (7,6) (2,3) [(3,0),(4,0),(4,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2912 big) (by decide : 6≤7)),⟨(liftBudget (cornerNode100_2913 big) (by decide : 6≤7)),⟨(cornerNode100_2914 big),True.intro⟩⟩⟩
theorem cornerNode100_4375 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (2,4) (3,2) := by
  exact checkMove (k:=5) big (6,5) (2,4) (3,2) (5,4) (2,4) [(3,1),(4,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_802 big) (by decide : 4≤5)),⟨(cornerNode100_808 big),True.intro⟩⟩
theorem cornerNode100_4376 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (2,4) (4,3) := by
  exact checkMove (k:=7) big (7,6) (2,4) (4,3) (6,5) (2,4) [(3,2),(5,2),(5,3)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4375 big) (by decide : 6≤7)),⟨(cornerNode100_2636 big),⟨(cornerNode100_2576 big),True.intro⟩⟩⟩
theorem cornerNode100_4377 {n : ℕ} (big : 17<n) : Win n 9 (8,7) (2,4) (3,2) := by
  exact checkMove (k:=8) big (8,7) (2,4) (3,2) (7,6) (2,4) [(3,1),(4,1),(4,3)]
    (by decide) (by decide) ⟨(cornerNode100_4374 big),⟨(cornerNode100_2884 big),⟨(cornerNode100_4376 big),True.intro⟩⟩⟩
theorem cornerNode100_4378 {n : ℕ} (big : 17<n) : Win n 6 (7,6) (4,2) (5,0) := by
  exact checkMove (k:=5) big (7,6) (4,2) (5,0) (7,6) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1402 big),True.intro⟩
theorem cornerNode100_4379 {n : ℕ} (big : 17<n) : Win n 6 (7,6) (4,2) (7,0) := by
  exact checkMove (k:=5) big (7,6) (4,2) (7,0) (7,6) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2901 big),True.intro⟩
theorem cornerNode100_4380 {n : ℕ} (big : 17<n) : Win n 7 (7,6) (4,2) (7,1) := by
  exact checkMove (k:=6) big (7,6) (4,2) (7,1) (7,5) (4,2) [(6,1),(7,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_3679 big),⟨(liftBudget (cornerNode100_3680 big) (by decide : 5≤6)),⟨(cornerNode100_3683 big),⟨(cornerNode100_3698 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4381 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (2,4) (6,1) := by
  exact checkMove (k:=7) big (7,6) (2,4) (6,1) (7,6) (4,2) [(5,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4378 big) (by decide : 6≤7)),⟨(liftBudget (cornerNode100_4379 big) (by decide : 6≤7)),⟨(cornerNode100_4380 big),True.intro⟩⟩⟩
theorem cornerNode100_4382 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (2,4) (6,2) := by
  exact checkMove (k:=7) big (7,6) (2,4) (6,2) (7,5) (2,4) [(5,2),(5,3),(6,1),(6,3),(7,1),(7,2),(7,3)]
    (by decide) (by decide) ⟨(cornerNode100_3707 big),⟨(cornerNode100_3716 big),⟨(cornerNode100_3719 big),⟨(cornerNode100_3743 big),⟨(cornerNode100_3744 big),⟨(cornerNode100_3745 big),⟨(cornerNode100_3746 big),True.intro⟩⟩⟩⟩⟩⟩⟩
theorem cornerNode100_4383 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (2,4) (6,3) := by
  exact checkMove (k:=7) big (7,6) (2,4) (6,3) (7,5) (2,4) [(5,2),(5,3),(6,2),(7,2),(7,3)]
    (by decide) (by decide) ⟨(cornerNode100_3707 big),⟨(cornerNode100_3716 big),⟨(cornerNode100_3769 big),⟨(cornerNode100_3745 big),⟨(cornerNode100_3746 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_4384 {n : ℕ} (big : 17<n) : Win n 9 (8,7) (2,4) (5,2) := by
  exact checkMove (k:=8) big (8,7) (2,4) (5,2) (7,6) (2,4) [(4,1),(4,3),(5,3),(6,1),(6,2),(6,3)]
    (by decide) (by decide) ⟨(cornerNode100_2884 big),⟨(cornerNode100_4376 big),⟨(cornerNode100_2908 big),⟨(cornerNode100_4381 big),⟨(cornerNode100_4382 big),⟨(cornerNode100_4383 big),True.intro⟩⟩⟩⟩⟩⟩
theorem cornerNode100_4385 {n : ℕ} (big : 17<n) : Win n 9 (8,7) (2,4) (5,3) := by
  exact checkMove (k:=8) big (8,7) (2,4) (5,3) (7,6) (2,4) [(4,3),(5,2),(6,2),(6,3)]
    (by decide) (by decide) ⟨(cornerNode100_4376 big),⟨(cornerNode100_2907 big),⟨(cornerNode100_4382 big),⟨(cornerNode100_4383 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4386 {n : ℕ} (big : 17<n) : Win n 10 (8,7) (2,6) (4,3) := by
  exact checkMove (k:=9) big (8,7) (2,6) (4,3) (8,7) (2,4) [(3,2),(5,2),(5,3)]
    (by decide) (by decide) ⟨(cornerNode100_4377 big),⟨(cornerNode100_4384 big),⟨(cornerNode100_4385 big),True.intro⟩⟩⟩
theorem cornerNode100_4387 {n : ℕ} (big : 17<n) : Win n 6 (5,4) (2,6) (3,2) := by
  exact checkMove (k:=5) big (5,4) (2,6) (3,2) (5,4) (2,4) [(3,1),(4,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_802 big) (by decide : 4≤5)),⟨(cornerNode100_808 big),True.intro⟩⟩
theorem cornerNode100_4388 {n : ℕ} (big : 17<n) : Win n 7 (5,4) (2,6) (3,4) := by
  exact checkMove (k:=6) big (5,4) (2,6) (3,4) (5,4) (1,5) [(2,3)]
    (by decide) (by decide) ⟨(cornerNode100_592 big),True.intro⟩
theorem cornerNode100_4389 {n : ℕ} (big : 17<n) : Win n 8 (6,5) (2,6) (3,3) := by
  exact checkMove (k:=7) big (6,5) (2,6) (3,3) (5,4) (2,6) [(3,2),(3,4),(4,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4387 big) (by decide : 6≤7)),⟨(cornerNode100_4388 big),⟨(liftBudget (cornerNode100_1926 big) (by decide : 6≤7)),True.intro⟩⟩⟩
theorem cornerNode100_4390 {n : ℕ} (big : 17<n) : Win n 8 (6,4) (2,6) (3,4) := by
  exact checkMove (k:=7) big (6,4) (2,6) (3,4) (5,4) (2,6) [(3,3)]
    (by decide) (by decide) ⟨(cornerNode100_2828 big),True.intro⟩
theorem cornerNode100_4391 {n : ℕ} (big : 17<n) : Win n 9 (6,5) (2,6) (4,5) := by
  exact checkMove (k:=8) big (6,5) (2,6) (4,5) (6,4) (2,6) [(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_4390 big),True.intro⟩
theorem cornerNode100_4392 {n : ℕ} (big : 17<n) : Win n 10 (7,6) (2,6) (3,4) := by
  exact checkMove (k:=9) big (7,6) (2,6) (3,4) (6,5) (2,6) [(3,3),(4,3),(4,5)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4389 big) (by decide : 8≤9)),⟨(liftBudget (cornerNode100_3285 big) (by decide : 8≤9)),⟨(cornerNode100_4391 big),True.intro⟩⟩⟩
theorem cornerNode100_4393 {n : ℕ} (big : 17<n) : Win n 9 (7,6) (4,6) (5,3) := by
  exact checkMove (k:=8) big (7,6) (4,6) (5,3) (6,5) (4,6) [(5,2),(6,2),(6,3)]
    (by decide) (by decide) ⟨(cornerNode100_4322 big),⟨(cornerNode100_4326 big),⟨(liftBudget (cornerNode100_4327 big) (by decide : 7≤8)),True.intro⟩⟩⟩
theorem cornerNode100_4394 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (4,4) (5,1) := by
  exact checkMove (k:=6) big (6,5) (4,4) (5,1) (6,5) (4,3) [(5,0),(6,0),(6,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1424 big) (by decide : 5≤6)),⟨(liftBudget (cornerNode100_1425 big) (by decide : 5≤6)),⟨(cornerNode100_1447 big),True.intro⟩⟩⟩
theorem cornerNode100_4395 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (4,4) (6,1) := by
  exact checkMove (k:=6) big (6,5) (4,4) (6,1) (6,5) (4,2) [(5,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2577 big) (by decide : 5≤6)),⟨(cornerNode100_2579 big),⟨(cornerNode100_2595 big),True.intro⟩⟩⟩
theorem cornerNode100_4396 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (4,4) (6,3) := by
  exact checkMove (k:=6) big (6,5) (4,4) (6,3) (6,5) (6,4) [(5,2),(7,2)]
    (by decide) (by decide) ⟨(cornerNode100_2609 big),⟨(cornerNode100_2632 big),True.intro⟩⟩
theorem cornerNode100_4397 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (4,4) (5,2) := by
  exact checkMove (k:=7) big (7,6) (4,4) (5,2) (6,5) (4,4) [(5,1),(6,1),(6,3)]
    (by decide) (by decide) ⟨(cornerNode100_4394 big),⟨(cornerNode100_4395 big),⟨(cornerNode100_4396 big),True.intro⟩⟩⟩
theorem cornerNode100_4398 {n : ℕ} (big : 17<n) : Win n 5 (8,5) (4,2) (5,0) := by
  exact checkMove (k:=4) big (8,5) (4,2) (5,0) (7,4) (4,2) [(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_2580 big),True.intro⟩
theorem cornerNode100_4399 {n : ℕ} (big : 17<n) : Win n 3 (9,4) (6,1) (8,0) := by
  exact checkMove (k:=2) big (9,4) (6,1) (8,0) (8,3) (6,1) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_1471 big),True.intro⟩
theorem cornerNode100_4400 {n : ℕ} (big : 17<n) : Win n 2 (10,3) (6,1) (9,0) := by
  exact checkMove (k:=1) big (10,3) (6,1) (9,0) (9,2) (6,1) [(8,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_1469 big),⟨(cornerNode100_1470 big),True.intro⟩⟩
theorem cornerNode100_4401 {n : ℕ} (big : 17<n) : Win n 1 (11,2) (6,1) (10,0) := by
  exact checkMove (k:=0) big (11,2) (6,1) (10,0) (11,2) (10,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4402 {n : ℕ} (big : 17<n) : Win n 1 (11,2) (6,1) (12,0) := by
  exact checkMove (k:=0) big (11,2) (6,1) (12,0) (11,2) (12,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4403 {n : ℕ} (big : 17<n) : Win n 2 (10,3) (6,1) (11,0) := by
  exact checkMove (k:=1) big (10,3) (6,1) (11,0) (11,2) (6,1) [(10,0),(12,0)]
    (by decide) (by decide) ⟨(cornerNode100_4401 big),⟨(cornerNode100_4402 big),True.intro⟩⟩
theorem cornerNode100_4404 {n : ℕ} (big : 17<n) : Win n 3 (9,4) (6,1) (10,0) := by
  exact checkMove (k:=2) big (9,4) (6,1) (10,0) (10,3) (6,1) [(9,0),(11,0)]
    (by decide) (by decide) ⟨(cornerNode100_4400 big),⟨(cornerNode100_4403 big),True.intro⟩⟩
theorem cornerNode100_4405 {n : ℕ} (big : 17<n) : Win n 4 (8,5) (6,1) (9,0) := by
  exact checkMove (k:=3) big (8,5) (6,1) (9,0) (9,4) (6,1) [(8,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_4399 big),⟨(cornerNode100_4404 big),True.intro⟩⟩
theorem cornerNode100_4406 {n : ℕ} (big : 17<n) : Win n 5 (8,5) (5,1) (8,0) := by
  exact checkMove (k:=4) big (8,5) (5,1) (8,0) (8,5) (6,1) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_4405 big),True.intro⟩
theorem cornerNode100_4407 {n : ℕ} (big : 17<n) : Win n 6 (8,5) (4,2) (7,0) := by
  exact checkMove (k:=5) big (8,5) (4,2) (7,0) (8,5) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_4406 big),True.intro⟩
theorem cornerNode100_4408 {n : ℕ} (big : 17<n) : Win n 6 (8,5) (4,2) (7,1) := by
  exact checkMove (k:=5) big (8,5) (4,2) (7,1) (7,4) (4,2) [(6,1),(7,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2580 big) (by decide : 4≤5)),⟨(cornerNode100_2581 big),⟨(cornerNode100_2582 big),⟨(cornerNode100_2594 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4409 {n : ℕ} (big : 17<n) : Win n 7 (8,5) (4,4) (6,1) := by
  exact checkMove (k:=6) big (8,5) (4,4) (6,1) (8,5) (4,2) [(5,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4398 big) (by decide : 5≤6)),⟨(cornerNode100_4407 big),⟨(cornerNode100_4408 big),True.intro⟩⟩⟩
theorem cornerNode100_4410 {n : ℕ} (big : 17<n) : Win n 4 (7,3) (4,4) (5,1) := by
  exact checkMove (k:=3) big (7,3) (4,4) (5,1) (7,3) (4,3) [(5,0),(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_730 big) (by decide : 2≤3)),⟨(cornerNode100_731 big),True.intro⟩⟩
theorem cornerNode100_4411 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (4,4) (6,1) := by
  exact checkMove (k:=2) big (7,3) (4,4) (6,1) (7,3) (4,1) [(6,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_733 big),⟨(cornerNode100_734 big),True.intro⟩⟩
theorem cornerNode100_4412 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (4,4) (5,2) := by
  exact checkMove (k:=4) big (8,4) (4,4) (5,2) (7,3) (4,4) [(5,1),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_4410 big),⟨(liftBudget (cornerNode100_4411 big) (by decide : 3≤4)),True.intro⟩⟩
theorem cornerNode100_4413 {n : ℕ} (big : 17<n) : Win n 4 (8,4) (6,4) (7,1) := by
  exact checkMove (k:=3) big (8,4) (6,4) (7,1) (8,3) (6,4) [(7,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2621 big) (by decide : 2≤3)),⟨(cornerNode100_2625 big),⟨(cornerNode100_2630 big),True.intro⟩⟩⟩
theorem cornerNode100_4414 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (6,4) (8,1) := by
  exact checkMove (k:=4) big (8,4) (6,4) (8,1) (8,3) (6,4) [(7,0),(7,1),(8,0),(9,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_2621 big) (by decide : 2≤4)),⟨(cornerNode100_2624 big),⟨(liftBudget (cornerNode100_2625 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_2627 big) (by decide : 2≤4)),True.intro⟩⟩⟩⟩
theorem cornerNode100_4415 {n : ℕ} (big : 17<n) : Win n 6 (8,4) (4,4) (7,2) := by
  exact checkMove (k:=5) big (8,4) (4,4) (7,2) (8,4) (6,4) [(7,1),(8,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4413 big) (by decide : 4≤5)),⟨(cornerNode100_4414 big),True.intro⟩⟩
theorem cornerNode100_4416 {n : ℕ} (big : 17<n) : Win n 7 (8,5) (4,4) (6,3) := by
  exact checkMove (k:=6) big (8,5) (4,4) (6,3) (8,4) (4,4) [(5,2),(7,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4412 big) (by decide : 5≤6)),⟨(cornerNode100_4415 big),True.intro⟩⟩
theorem cornerNode100_4417 {n : ℕ} (big : 17<n) : Win n 4 (8,4) (5,3) (6,1) := by
  exact checkMove (k:=3) big (8,4) (5,3) (6,1) (7,3) (5,3) [(6,0),(7,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1458 big) (by decide : 2≤3)),⟨(cornerNode100_1459 big),True.intro⟩⟩
theorem cornerNode100_4418 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (5,3) (8,1) := by
  exact checkMove (k:=4) big (8,4) (5,3) (8,1) (8,3) (5,3) [(7,0),(9,0),(9,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1466 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_3076 big) (by decide : 3≤4)),⟨(cornerNode100_3077 big),True.intro⟩⟩⟩
theorem cornerNode100_4419 {n : ℕ} (big : 17<n) : Win n 5 (8,4) (5,3) (8,2) := by
  exact checkMove (k:=4) big (8,4) (5,3) (8,2) (8,4) (8,3) [(7,1),(9,1)]
    (by decide) (by decide) ⟨(cornerNode100_3178 big),⟨(cornerNode100_3184 big),True.intro⟩⟩
theorem cornerNode100_4420 {n : ℕ} (big : 17<n) : Win n 6 (8,5) (5,3) (7,2) := by
  exact checkMove (k:=5) big (8,5) (5,3) (7,2) (8,4) (5,3) [(6,1),(8,1),(8,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4417 big) (by decide : 4≤5)),⟨(cornerNode100_4418 big),⟨(cornerNode100_4419 big),True.intro⟩⟩⟩
theorem cornerNode100_4421 {n : ℕ} (big : 17<n) : Win n 7 (8,5) (4,4) (7,3) := by
  exact checkMove (k:=6) big (8,5) (4,4) (7,3) (8,5) (5,3) [(7,2),(8,2)]
    (by decide) (by decide) ⟨(cornerNode100_4420 big),⟨(cornerNode100_3079 big),True.intro⟩⟩
theorem cornerNode100_4422 {n : ℕ} (big : 17<n) : Win n 5 (8,5) (6,2) (7,0) := by
  exact checkMove (k:=4) big (8,5) (6,2) (7,0) (8,4) (6,2) [(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_2979 big),True.intro⟩
theorem cornerNode100_4423 {n : ℕ} (big : 17<n) : Win n 1 (7,2) (12,1) (6,0) := by
  exact checkMove (k:=0) big (7,2) (12,1) (6,0) (7,2) (6,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4424 {n : ℕ} (big : 17<n) : Win n 1 (7,2) (12,1) (8,0) := by
  simpa [Prod.swap] using (p455 big)
theorem cornerNode100_4425 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (12,1) (7,0) := by
  exact checkMove (k:=1) big (8,3) (12,1) (7,0) (7,2) (12,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_4423 big),⟨(cornerNode100_4424 big),True.intro⟩⟩
theorem cornerNode100_4426 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (12,1) (8,0) := by
  simpa [Prod.swap] using (p386 big)
theorem cornerNode100_4427 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (12,1) (10,0) := by
  simpa [Prod.swap] using (p387 big)
theorem cornerNode100_4428 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (12,1) (9,0) := by
  exact checkMove (k:=1) big (8,3) (12,1) (9,0) (9,2) (12,1) [(8,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_4426 big),⟨(cornerNode100_4427 big),True.intro⟩⟩
theorem cornerNode100_4429 {n : ℕ} (big : 17<n) : Win n 3 (7,4) (12,1) (8,0) := by
  exact checkMove (k:=2) big (7,4) (12,1) (8,0) (8,3) (12,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_4425 big),⟨(cornerNode100_4428 big),True.intro⟩⟩
theorem cornerNode100_4430 {n : ℕ} (big : 17<n) : Win n 3 (7,4) (12,1) (10,0) := by
  exact checkMove (k:=2) big (7,4) (12,1) (10,0) (8,3) (12,1) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_4428 big),True.intro⟩
theorem cornerNode100_4431 {n : ℕ} (big : 17<n) : Win n 4 (8,5) (12,1) (9,0) := by
  exact checkMove (k:=3) big (8,5) (12,1) (9,0) (7,4) (12,1) [(8,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_4429 big),⟨(cornerNode100_4430 big),True.intro⟩⟩
theorem cornerNode100_4432 {n : ℕ} (big : 17<n) : Win n 5 (8,5) (7,1) (10,0) := by
  exact checkMove (k:=4) big (8,5) (7,1) (10,0) (8,5) (12,1) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_4431 big),True.intro⟩
theorem cornerNode100_4433 {n : ℕ} (big : 17<n) : Win n 6 (8,5) (6,2) (9,0) := by
  exact checkMove (k:=5) big (8,5) (6,2) (9,0) (8,5) (7,1) [(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_4432 big),True.intro⟩
theorem cornerNode100_4434 {n : ℕ} (big : 17<n) : Win n 4 (9,4) (6,2) (8,1) := by
  exact checkMove (k:=3) big (9,4) (6,2) (8,1) (9,3) (6,2) [(7,0),(9,0),(9,1)]
    (by decide) (by decide) ⟨(cornerNode100_2969 big),⟨(cornerNode100_2972 big),⟨(cornerNode100_2978 big),True.intro⟩⟩⟩
theorem cornerNode100_4435 {n : ℕ} (big : 17<n) : Win n 5 (9,4) (6,2) (9,0) := by
  exact checkMove (k:=4) big (9,4) (6,2) (9,0) (9,4) (7,1) [(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_3047 big),True.intro⟩
theorem cornerNode100_4437 {n : ℕ} (big : 17<n) : Win n 2 (8,2) (11,2) (7,0) := by
  simpa [Prod.swap] using (p82 big)
theorem cornerNode100_4438 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (11,2) (8,0) := by
  exact checkMove (k:=2) big (8,3) (11,2) (8,0) (8,2) (11,2) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_4437 big),True.intro⟩
theorem cornerNode100_4439 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (11,2) (8,1) := by
  exact checkMove (k:=2) big (8,3) (11,2) (8,1) (8,3) (10,1) [(7,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_2555 big),⟨(cornerNode100_2557 big),True.intro⟩⟩
theorem cornerNode100_4440 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (11,2) (10,0) := by
  exact checkMove (k:=2) big (8,3) (11,2) (10,0) (8,3) (12,1) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_4428 big),True.intro⟩
theorem cornerNode100_4441 {n : ℕ} (big : 17<n) : Win n 4 (9,4) (11,2) (9,1) := by
  exact checkMove (k:=3) big (9,4) (11,2) (9,1) (8,3) (11,2) [(8,0),(8,1),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_4438 big),⟨(cornerNode100_4439 big),⟨(cornerNode100_4440 big),True.intro⟩⟩⟩
theorem cornerNode100_4442 {n : ℕ} (big : 17<n) : Win n 5 (9,4) (6,2) (10,0) := by
  exact checkMove (k:=4) big (9,4) (6,2) (10,0) (9,4) (11,2) [(9,1)]
    (by decide) (by decide) ⟨(cornerNode100_4441 big),True.intro⟩
theorem cornerNode100_4443 {n : ℕ} (big : 17<n) : Win n 3 (10,3) (6,2) (9,0) := by
  exact checkMove (k:=2) big (10,3) (6,2) (9,0) (9,2) (6,2) [(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_2971 big),True.intro⟩
theorem cornerNode100_4444 {n : ℕ} (big : 17<n) : Win n 4 (10,3) (6,2) (9,1) := by
  exact checkMove (k:=3) big (10,3) (6,2) (9,1) (10,3) (7,1) [(9,0),(10,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_3035 big) (by decide : 2≤3)),⟨(cornerNode100_3039 big),True.intro⟩⟩
theorem cornerNode100_4445 {n : ℕ} (big : 17<n) : Win n 2 (10,2) (6,2) (9,0) := by
  exact checkMove (k:=1) big (10,2) (6,2) (9,0) (10,2) (7,1) [(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_3052 big),True.intro⟩
theorem cornerNode100_4446 {n : ℕ} (big : 17<n) : Win n 1 (10,2) (12,8) (10,0) := by
  exact checkMove (k:=0) big (10,2) (12,8) (10,0) (10,2) (4,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4447 {n : ℕ} (big : 17<n) : Win n 2 (10,2) (6,2) (11,0) := by
  exact checkMove (k:=1) big (10,2) (6,2) (11,0) (10,2) (12,8) [(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_4446 big),True.intro⟩
theorem cornerNode100_4448 {n : ℕ} (big : 17<n) : Win n 3 (10,3) (6,2) (10,0) := by
  exact checkMove (k:=2) big (10,3) (6,2) (10,0) (10,2) (6,2) [(9,0),(11,0)]
    (by decide) (by decide) ⟨(cornerNode100_4445 big),⟨(cornerNode100_4447 big),True.intro⟩⟩
theorem cornerNode100_4449 {n : ℕ} (big : 17<n) : Win n 2 (10,3) (12,1) (9,0) := by
  exact checkMove (k:=1) big (10,3) (12,1) (9,0) (9,2) (12,1) [(8,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_4426 big),⟨(cornerNode100_4427 big),True.intro⟩⟩
theorem cornerNode100_4450 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (12,1) (9,0) := by
  simpa [Prod.swap] using (p42 big)
theorem cornerNode100_4451 {n : ℕ} (big : 17<n) : Win n 2 (10,3) (12,1) (10,0) := by
  exact checkMove (k:=1) big (10,3) (12,1) (10,0) (9,2) (12,1) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_4450 big),True.intro⟩
theorem cornerNode100_4452 {n : ℕ} (big : 17<n) : Win n 3 (10,3) (12,2) (10,1) := by
  exact checkMove (k:=2) big (10,3) (12,2) (10,1) (10,3) (12,1) [(9,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_4449 big),⟨(cornerNode100_4451 big),True.intro⟩⟩
theorem cornerNode100_4453 {n : ℕ} (big : 17<n) : Win n 4 (10,3) (6,2) (11,0) := by
  exact checkMove (k:=3) big (10,3) (6,2) (11,0) (10,3) (12,2) [(10,1)]
    (by decide) (by decide) ⟨(cornerNode100_4452 big),True.intro⟩
theorem cornerNode100_4454 {n : ℕ} (big : 17<n) : Win n 3 (10,3) (12,8) (10,0) := by
  exact checkMove (k:=2) big (10,3) (12,8) (10,0) (10,3) (12,1) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_4449 big),True.intro⟩
theorem cornerNode100_4455 {n : ℕ} (big : 17<n) : Win n 3 (10,3) (12,8) (10,1) := by
  exact checkMove (k:=2) big (10,3) (12,8) (10,1) (10,3) (12,1) [(9,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_4449 big),⟨(cornerNode100_4451 big),True.intro⟩⟩
theorem cornerNode100_4456 {n : ℕ} (big : 17<n) : Win n 2 (10,3) (12,8) (11,0) := by
  exact checkMove (k:=1) big (10,3) (12,8) (11,0) (10,2) (12,8) [(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_4446 big),True.intro⟩
theorem cornerNode100_4457 {n : ℕ} (big : 17<n) : Win n 4 (10,3) (6,2) (11,1) := by
  exact checkMove (k:=3) big (10,3) (6,2) (11,1) (10,3) (12,8) [(10,0),(10,1),(11,0)]
    (by decide) (by decide) ⟨(cornerNode100_4454 big),⟨(cornerNode100_4455 big),⟨(liftBudget (cornerNode100_4456 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_4458 {n : ℕ} (big : 17<n) : Win n 5 (9,4) (6,2) (10,1) := by
  exact checkMove (k:=4) big (9,4) (6,2) (10,1) (10,3) (6,2) [(9,0),(9,1),(10,0),(11,0),(11,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4443 big) (by decide : 3≤4)),⟨(cornerNode100_4444 big),⟨(liftBudget (cornerNode100_4448 big) (by decide : 3≤4)),⟨(cornerNode100_4453 big),⟨(cornerNode100_4457 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_4459 {n : ℕ} (big : 17<n) : Win n 6 (8,5) (6,2) (9,1) := by
  exact checkMove (k:=5) big (8,5) (6,2) (9,1) (9,4) (6,2) [(8,1),(9,0),(10,0),(10,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4434 big) (by decide : 4≤5)),⟨(cornerNode100_4435 big),⟨(cornerNode100_4442 big),⟨(cornerNode100_4458 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4460 {n : ℕ} (big : 17<n) : Win n 7 (8,5) (4,4) (8,1) := by
  exact checkMove (k:=6) big (8,5) (4,4) (8,1) (8,5) (6,2) [(7,0),(9,0),(9,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4422 big) (by decide : 5≤6)),⟨(cornerNode100_4433 big),⟨(cornerNode100_4459 big),True.intro⟩⟩⟩
theorem cornerNode100_4461 {n : ℕ} (big : 17<n) : Win n 4 (7,4) (8,1) (5,0) := by
  simpa [Prod.swap] using (swapWin (p1643 big))
theorem cornerNode100_4462 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (8,4) (6,0) := by
  exact checkMove (k:=4) big (7,4) (8,4) (6,0) (7,4) (8,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_4461 big),True.intro⟩
theorem cornerNode100_4468 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (8,4) (6,1) := by
  simpa [Prod.swap] using (swapWin (p1617 big))
theorem cornerNode100_4469 {n : ℕ} (big : 17<n) : Win n 4 (7,4) (8,4) (7,0) := by
  exact checkMove (k:=3) big (7,4) (8,4) (7,0) (7,4) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1478 big),True.intro⟩
theorem cornerNode100_4470 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (8,4) (7,2) := by
  exact checkMove (k:=4) big (7,4) (8,4) (7,2) (7,4) (7,3) [(6,1),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_1439 big),⟨(cornerNode100_1445 big),True.intro⟩⟩
theorem cornerNode100_4471 {n : ℕ} (big : 17<n) : Win n 6 (8,5) (8,4) (7,1) := by
  exact checkMove (k:=5) big (8,5) (8,4) (7,1) (7,4) (8,4) [(6,0),(6,1),(7,0),(7,2)]
    (by decide) (by decide) ⟨(cornerNode100_4462 big),⟨(cornerNode100_4468 big),⟨(liftBudget (cornerNode100_4469 big) (by decide : 4≤5)),⟨(cornerNode100_4470 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4472 {n : ℕ} (big : 17<n) : Win n 4 (7,4) (8,4) (7,1) := by
  exact checkMove (k:=3) big (7,4) (8,4) (7,1) (6,3) (8,4) [(6,0),(6,1),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_3752 big),⟨(cornerNode100_3753 big),⟨(liftBudget (cornerNode100_3754 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_4473 {n : ℕ} (big : 17<n) : Win n 6 (8,5) (8,4) (7,2) := by
  exact checkMove (k:=5) big (8,5) (8,4) (7,2) (7,4) (8,4) [(6,1),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_4468 big),⟨(liftBudget (cornerNode100_4472 big) (by decide : 4≤5)),True.intro⟩⟩
theorem cornerNode100_4474 {n : ℕ} (big : 17<n) : Win n 1 (10,2) (6,1) (9,0) := by
  exact checkMove (k:=0) big (10,2) (6,1) (9,0) (10,2) (7,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4475 {n : ℕ} (big : 17<n) : Win n 1 (10,2) (6,1) (11,0) := by
  exact checkMove (k:=0) big (10,2) (6,1) (11,0) (10,2) (11,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4476 {n : ℕ} (big : 17<n) : Win n 2 (9,3) (6,1) (10,0) := by
  exact checkMove (k:=1) big (9,3) (6,1) (10,0) (10,2) (6,1) [(9,0),(11,0)]
    (by decide) (by decide) ⟨(cornerNode100_4474 big),⟨(cornerNode100_4475 big),True.intro⟩⟩
theorem cornerNode100_4477 {n : ℕ} (big : 17<n) : Win n 3 (9,4) (6,1) (9,0) := by
  exact checkMove (k:=2) big (9,4) (6,1) (9,0) (9,3) (6,1) [(8,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_3196 big),⟨(cornerNode100_4476 big),True.intro⟩⟩
theorem cornerNode100_4478 {n : ℕ} (big : 17<n) : Win n 4 (9,4) (11,1) (8,0) := by
  exact checkMove (k:=3) big (9,4) (11,1) (8,0) (9,4) (6,1) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_4477 big),True.intro⟩
theorem cornerNode100_4479 {n : ℕ} (big : 17<n) : Win n 5 (9,4) (8,4) (9,0) := by
  exact checkMove (k:=4) big (9,4) (8,4) (9,0) (9,4) (11,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_4478 big),True.intro⟩
theorem cornerNode100_4480 {n : ℕ} (big : 17<n) : Win n 5 (9,4) (8,4) (9,2) := by
  exact checkMove (k:=4) big (9,4) (8,4) (9,2) (9,4) (9,3) [(8,1),(10,1)]
    (by decide) (by decide) ⟨(cornerNode100_3067 big),⟨(cornerNode100_3073 big),True.intro⟩⟩
theorem cornerNode100_4481 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (13,1) (8,0) := by
  exact checkMove (k:=0) big (9,2) (13,1) (8,0) (9,2) (8,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4482 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (13,1) (10,0) := by
  simpa [Prod.swap] using (p279 big)
theorem cornerNode100_4483 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (13,1) (9,0) := by
  exact checkMove (k:=1) big (8,3) (13,1) (9,0) (9,2) (13,1) [(8,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_4481 big),⟨(cornerNode100_4482 big),True.intro⟩⟩
theorem cornerNode100_4484 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (13,1) (11,0) := by
  exact checkMove (k:=1) big (8,3) (13,1) (11,0) (9,2) (13,1) [(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_4482 big),True.intro⟩
theorem cornerNode100_4485 {n : ℕ} (big : 17<n) : Win n 3 (9,4) (13,1) (10,0) := by
  exact checkMove (k:=2) big (9,4) (13,1) (10,0) (8,3) (13,1) [(9,0),(11,0)]
    (by decide) (by decide) ⟨(cornerNode100_4483 big),⟨(cornerNode100_4484 big),True.intro⟩⟩
theorem cornerNode100_4486 {n : ℕ} (big : 17<n) : Win n 4 (9,4) (8,1) (11,0) := by
  exact checkMove (k:=3) big (9,4) (8,1) (11,0) (9,4) (13,1) [(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_4485 big),True.intro⟩
theorem cornerNode100_4487 {n : ℕ} (big : 17<n) : Win n 5 (9,4) (8,4) (10,0) := by
  exact checkMove (k:=4) big (9,4) (8,4) (10,0) (9,4) (8,1) [(11,0)]
    (by decide) (by decide) ⟨(cornerNode100_4486 big),True.intro⟩
theorem cornerNode100_4488 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (8,4) (10,0) := by
  exact checkMove (k:=0) big (9,2) (8,4) (10,0) (9,2) (12,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4489 {n : ℕ} (big : 17<n) : Win n 2 (10,3) (8,4) (9,0) := by
  exact checkMove (k:=1) big (10,3) (8,4) (9,0) (9,2) (8,4) [(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_4488 big),True.intro⟩
theorem cornerNode100_4490 {n : ℕ} (big : 17<n) : Win n 2 (10,3) (8,3) (9,0) := by
  exact checkMove (k:=1) big (10,3) (8,3) (9,0) (10,2) (8,3) [(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_3179 big),True.intro⟩
theorem cornerNode100_4491 {n : ℕ} (big : 17<n) : Win n 3 (10,3) (8,3) (10,0) := by
  exact checkMove (k:=2) big (10,3) (8,3) (10,0) (10,2) (8,3) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_3182 big),True.intro⟩
theorem cornerNode100_4492 {n : ℕ} (big : 17<n) : Win n 4 (10,3) (8,4) (9,1) := by
  exact checkMove (k:=3) big (10,3) (8,4) (9,1) (10,3) (8,3) [(9,0),(10,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4490 big) (by decide : 2≤3)),⟨(cornerNode100_4491 big),True.intro⟩⟩
theorem cornerNode100_4493 {n : ℕ} (big : 17<n) : Win n 3 (10,3) (8,4) (10,0) := by
  exact checkMove (k:=2) big (10,3) (8,4) (10,0) (10,3) (8,1) [(11,0)]
    (by decide) (by decide) ⟨(cornerNode100_3038 big),True.intro⟩
theorem cornerNode100_4494 {n : ℕ} (big : 17<n) : Win n 1 (11,2) (8,4) (10,0) := by
  exact checkMove (k:=0) big (11,2) (8,4) (10,0) (11,2) (8,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4495 {n : ℕ} (big : 17<n) : Win n 2 (10,3) (8,4) (11,0) := by
  exact checkMove (k:=1) big (10,3) (8,4) (11,0) (11,2) (8,4) [(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_4494 big),True.intro⟩
theorem cornerNode100_4496 {n : ℕ} (big : 17<n) : Win n 5 (9,4) (8,4) (10,1) := by
  exact checkMove (k:=4) big (9,4) (8,4) (10,1) (10,3) (8,4) [(9,0),(9,1),(10,0),(11,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4489 big) (by decide : 2≤4)),⟨(cornerNode100_4492 big),⟨(liftBudget (cornerNode100_4493 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_4495 big) (by decide : 2≤4)),True.intro⟩⟩⟩⟩
theorem cornerNode100_4497 {n : ℕ} (big : 17<n) : Win n 6 (8,5) (8,4) (9,1) := by
  exact checkMove (k:=5) big (8,5) (8,4) (9,1) (9,4) (8,4) [(9,0),(9,2),(10,0),(10,1)]
    (by decide) (by decide) ⟨(cornerNode100_4479 big),⟨(cornerNode100_4480 big),⟨(cornerNode100_4487 big),⟨(cornerNode100_4496 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4498 {n : ℕ} (big : 17<n) : Win n 1 (10,2) (8,1) (11,0) := by
  exact checkMove (k:=0) big (10,2) (8,1) (11,0) (10,2) (11,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_4499 {n : ℕ} (big : 17<n) : Win n 2 (10,3) (8,1) (10,0) := by
  exact checkMove (k:=1) big (10,3) (8,1) (10,0) (10,2) (8,1) [(11,0)]
    (by decide) (by decide) ⟨(cornerNode100_4498 big),True.intro⟩
theorem cornerNode100_4500 {n : ℕ} (big : 17<n) : Win n 3 (10,3) (8,4) (10,1) := by
  exact checkMove (k:=2) big (10,3) (8,4) (10,1) (10,3) (8,1) [(10,0),(11,0)]
    (by decide) (by decide) ⟨(cornerNode100_4499 big),⟨(cornerNode100_3038 big),True.intro⟩⟩
theorem cornerNode100_4501 {n : ℕ} (big : 17<n) : Win n 4 (9,4) (8,4) (9,1) := by
  exact checkMove (k:=3) big (9,4) (8,4) (9,1) (10,3) (8,4) [(9,0),(10,0),(10,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4489 big) (by decide : 2≤3)),⟨(cornerNode100_4493 big),⟨(cornerNode100_4500 big),True.intro⟩⟩⟩
theorem cornerNode100_4502 {n : ℕ} (big : 17<n) : Win n 6 (8,5) (8,4) (9,2) := by
  exact checkMove (k:=5) big (8,5) (8,4) (9,2) (9,4) (8,4) [(9,1),(10,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_4501 big) (by decide : 4≤5)),⟨(cornerNode100_4496 big),True.intro⟩⟩
theorem cornerNode100_4503 {n : ℕ} (big : 17<n) : Win n 7 (8,5) (4,4) (8,2) := by
  exact checkMove (k:=6) big (8,5) (4,4) (8,2) (8,5) (8,4) [(7,1),(7,2),(9,1),(9,2)]
    (by decide) (by decide) ⟨(cornerNode100_4471 big),⟨(cornerNode100_4473 big),⟨(cornerNode100_4497 big),⟨(cornerNode100_4502 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4504 {n : ℕ} (big : 17<n) : Win n 7 (8,5) (4,4) (8,3) := by
  exact checkMove (k:=6) big (8,5) (4,4) (8,3) (8,5) (8,4) [(7,2),(9,2)]
    (by decide) (by decide) ⟨(cornerNode100_4473 big),⟨(cornerNode100_4502 big),True.intro⟩⟩
theorem cornerNode100_4505 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (4,4) (7,2) := by
  exact checkMove (k:=7) big (7,6) (4,4) (7,2) (8,5) (4,4) [(6,1),(6,3),(7,3),(8,1),(8,2),(8,3)]
    (by decide) (by decide) ⟨(cornerNode100_4409 big),⟨(cornerNode100_4416 big),⟨(cornerNode100_4421 big),⟨(cornerNode100_4460 big),⟨(cornerNode100_4503 big),⟨(cornerNode100_4504 big),True.intro⟩⟩⟩⟩⟩⟩
theorem cornerNode100_4506 {n : ℕ} (big : 17<n) : Win n 7 (8,5) (4,4) (7,2) := by
  exact checkMove (k:=6) big (8,5) (4,4) (7,2) (8,5) (5,3) [(6,1),(8,1),(8,2)]
    (by decide) (by decide) ⟨(cornerNode100_3022 big),⟨(cornerNode100_3075 big),⟨(cornerNode100_3079 big),True.intro⟩⟩⟩
theorem cornerNode100_4507 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (4,4) (7,3) := by
  exact checkMove (k:=7) big (7,6) (4,4) (7,3) (8,5) (4,4) [(6,3),(7,2),(8,2),(8,3)]
    (by decide) (by decide) ⟨(cornerNode100_4416 big),⟨(cornerNode100_4506 big),⟨(cornerNode100_4503 big),⟨(cornerNode100_4504 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_4508 {n : ℕ} (big : 17<n) : Win n 9 (7,6) (4,6) (6,3) := by
  exact checkMove (k:=8) big (7,6) (4,6) (6,3) (7,6) (4,4) [(5,2),(7,2),(7,3)]
    (by decide) (by decide) ⟨(cornerNode100_4397 big),⟨(cornerNode100_4505 big),⟨(cornerNode100_4507 big),True.intro⟩⟩⟩
theorem cornerNode100_4509 {n : ℕ} (big : 17<n) : Win n 10 (7,6) (2,6) (5,4) := by
  exact checkMove (k:=9) big (7,6) (2,6) (5,4) (7,6) (4,6) [(5,3),(6,3)]
    (by decide) (by decide) ⟨(cornerNode100_4393 big),⟨(cornerNode100_4508 big),True.intro⟩⟩
theorem cornerNode100_4510 {n : ℕ} (big : 17<n) : Win n 9 (7,5) (2,6) (4,5) := by
  exact checkMove (k:=8) big (7,5) (2,6) (4,5) (6,4) (2,6) [(3,4)]
    (by decide) (by decide) ⟨(cornerNode100_4390 big),True.intro⟩
theorem cornerNode100_4511 {n : ℕ} (big : 17<n) : Win n 6 (6,4) (3,5) (4,2) := by
  exact checkMove (k:=5) big (6,4) (3,5) (4,2) (6,4) (3,4) [(4,1),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_778 big) (by decide : 4≤5)),⟨(cornerNode100_782 big),True.intro⟩⟩

#print axioms cornerNode100_4511
end OMA.S_oeis_a225551.SolUpper100
