import SolRing
import U100CornerPart00
import U100CornerPart01
import U100CornerPart02
import U100CornerPart03
import U100CornerPart04
import U100Track

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolHandoff.RingCert
set_option maxHeartbeats 3000000
set_option linter.unnecessarySeqFocus false

theorem cornerNode100_1259 {n : ℕ} (big : 17<n) : Win n 1 (4,2) (8,1) (3,0) := by
  simpa [Prod.swap] using (p144 big)
theorem cornerNode100_1260 {n : ℕ} (big : 17<n) : Win n 1 (4,2) (8,1) (5,0) := by
  simpa [Prod.swap] using (p18 big)
theorem cornerNode100_1261 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (8,1) (4,0) := by
  simpa [Prod.swap] using (p156 big)
theorem cornerNode100_1262 {n : ℕ} (big : 17<n) : Win n 2 (3,3) (8,1) (6,0) := by
  simpa [Prod.swap] using (p157 big)
theorem cornerNode100_1263 {n : ℕ} (big : 17<n) : Win n 3 (4,4) (8,1) (5,0) := by
  simpa [Prod.swap] using (p158 big)
theorem cornerNode100_1264 {n : ℕ} (big : 17<n) : Win n 4 (4,4) (3,1) (6,0) := by
  exact checkMove (k:=3) big (4,4) (3,1) (6,0) (4,4) (8,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1263 big),True.intro⟩
theorem cornerNode100_1265 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (2,2) (5,0) := by
  exact checkMove (k:=4) big (4,4) (2,2) (5,0) (4,4) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1264 big),True.intro⟩
theorem cornerNode100_1266 {n : ℕ} (big : 17<n) : Win n 4 (5,3) (2,2) (4,1) := by
  exact checkMove (k:=3) big (5,3) (2,2) (4,1) (5,3) (2,1) [(4,0),(5,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_540 big) (by decide : 2≤3)),⟨(liftBudget (cornerNode100_557 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_1267 {n : ℕ} (big : 17<n) : Win n 4 (5,3) (2,2) (6,0) := by
  exact checkMove (k:=3) big (5,3) (2,2) (6,0) (5,3) (7,2) [(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_564 big),True.intro⟩
theorem cornerNode100_1268 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (7,7) (5,0) := by
  exact checkMove (k:=2) big (5,3) (7,7) (5,0) (5,3) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_449 big),True.intro⟩
theorem cornerNode100_1269 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (7,7) (5,1) := by
  exact checkMove (k:=2) big (5,3) (7,7) (5,1) (5,3) (7,1) [(4,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_449 big),⟨(cornerNode100_452 big),True.intro⟩⟩
theorem cornerNode100_1270 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (7,7) (6,0) := by
  exact checkMove (k:=1) big (5,3) (7,7) (6,0) (5,2) (7,7) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_705 big),True.intro⟩
theorem cornerNode100_1271 {n : ℕ} (big : 17<n) : Win n 4 (5,3) (2,2) (6,1) := by
  exact checkMove (k:=3) big (5,3) (2,2) (6,1) (5,3) (7,7) [(5,0),(5,1),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1268 big),⟨(cornerNode100_1269 big),⟨(liftBudget (cornerNode100_1270 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_1272 {n : ℕ} (big : 17<n) : Win n 5 (4,4) (2,2) (5,1) := by
  exact checkMove (k:=4) big (4,4) (2,2) (5,1) (5,3) (2,2) [(4,1),(5,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_1266 big),⟨(liftBudget (cornerNode100_707 big) (by decide : 3≤4)),⟨(cornerNode100_1267 big),⟨(cornerNode100_1271 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1273 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (2,2) (4,1) := by
  exact checkMove (k:=5) big (5,5) (2,2) (4,1) (4,4) (2,2) [(3,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1258 big) (by decide : 4≤5)),⟨(cornerNode100_1265 big),⟨(cornerNode100_1272 big),True.intro⟩⟩⟩
theorem cornerNode100_1274 {n : ℕ} (big : 17<n) : Win n 5 (5,5) (3,1) (6,0) := by
  exact checkMove (k:=4) big (5,5) (3,1) (6,0) (5,5) (8,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1239 big),True.intro⟩
theorem cornerNode100_1275 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (2,2) (5,0) := by
  exact checkMove (k:=5) big (5,5) (2,2) (5,0) (5,5) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1274 big),True.intro⟩
theorem cornerNode100_1276 {n : ℕ} (big : 17<n) : Win n 1 (4,2) (9,1) (3,0) := by
  exact checkMove (k:=0) big (4,2) (9,1) (3,0) (4,2) (3,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1277 {n : ℕ} (big : 17<n) : Win n 1 (4,2) (9,1) (5,0) := by
  simpa [Prod.swap] using (swapWin (p1929 big))
theorem cornerNode100_1278 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (9,1) (4,0) := by
  exact checkMove (k:=1) big (5,3) (9,1) (4,0) (4,2) (9,1) [(3,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1276 big),⟨(cornerNode100_1277 big),True.intro⟩⟩
theorem cornerNode100_1281 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (9,1) (6,0) := by
  simpa [Prod.swap] using (p94 big)
theorem cornerNode100_1282 {n : ℕ} (big : 17<n) : Win n 3 (4,4) (9,1) (5,0) := by
  exact checkMove (k:=2) big (4,4) (9,1) (5,0) (5,3) (9,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1278 big),⟨(cornerNode100_1281 big),True.intro⟩⟩
theorem cornerNode100_1283 {n : ℕ} (big : 17<n) : Win n 3 (4,4) (9,1) (7,0) := by
  exact checkMove (k:=2) big (4,4) (9,1) (7,0) (5,3) (9,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1281 big),True.intro⟩
theorem cornerNode100_1284 {n : ℕ} (big : 17<n) : Win n 4 (5,5) (9,1) (6,0) := by
  exact checkMove (k:=3) big (5,5) (9,1) (6,0) (4,4) (9,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1282 big),⟨(cornerNode100_1283 big),True.intro⟩⟩
theorem cornerNode100_1285 {n : ℕ} (big : 17<n) : Win n 5 (5,5) (1,1) (7,0) := by
  exact checkMove (k:=4) big (5,5) (1,1) (7,0) (5,5) (9,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1284 big),True.intro⟩
theorem cornerNode100_1286 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (2,2) (6,0) := by
  exact checkMove (k:=5) big (5,5) (2,2) (6,0) (5,5) (1,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_415 big) (by decide : 4≤5)),⟨(cornerNode100_1285 big),True.intro⟩⟩
theorem cornerNode100_1287 {n : ℕ} (big : 17<n) : Win n 3 (6,4) (3,1) (6,0) := by
  simpa [Prod.swap] using (p1122 big)
theorem cornerNode100_1288 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (2,2) (5,0) := by
  exact checkMove (k:=4) big (6,4) (2,2) (5,0) (6,4) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1287 big) (by decide : 3≤4)),True.intro⟩
theorem cornerNode100_1289 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (2,2) (5,1) := by
  exact checkMove (k:=4) big (6,4) (2,2) (5,1) (5,3) (2,2) [(4,1),(5,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_1266 big),⟨(liftBudget (cornerNode100_707 big) (by decide : 3≤4)),⟨(cornerNode100_1267 big),⟨(cornerNode100_1271 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1290 {n : ℕ} (big : 17<n) : Win n 3 (6,4) (1,1) (5,0) := by
  exact checkMove (k:=2) big (6,4) (1,1) (5,0) (5,3) (1,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_400 big),⟨(cornerNode100_403 big),True.intro⟩⟩
theorem cornerNode100_1291 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (1,1) (6,0) := by
  exact checkMove (k:=1) big (7,3) (1,1) (6,0) (6,2) (1,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_401 big),⟨(cornerNode100_402 big),True.intro⟩⟩
theorem cornerNode100_1292 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (1,1) (7,0) := by
  exact checkMove (k:=0) big (8,2) (1,1) (7,0) (8,2) (7,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1293 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (1,1) (9,0) := by
  exact checkMove (k:=0) big (8,2) (1,1) (9,0) (8,2) (9,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1294 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (1,1) (8,0) := by
  exact checkMove (k:=1) big (7,3) (1,1) (8,0) (8,2) (1,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_1292 big),⟨(cornerNode100_1293 big),True.intro⟩⟩
theorem cornerNode100_1295 {n : ℕ} (big : 17<n) : Win n 3 (6,4) (1,1) (7,0) := by
  exact checkMove (k:=2) big (6,4) (1,1) (7,0) (7,3) (1,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1291 big),⟨(cornerNode100_1294 big),True.intro⟩⟩
theorem cornerNode100_1296 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (2,2) (6,0) := by
  exact checkMove (k:=4) big (6,4) (2,2) (6,0) (6,4) (1,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1290 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_1295 big) (by decide : 3≤4)),True.intro⟩⟩
theorem cornerNode100_1299 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (8,2) (5,0) := by
  simpa [Prod.swap] using (p339 big)
theorem cornerNode100_1300 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (8,2) (5,1) := by
  simpa [Prod.swap] using (p336 big)
theorem cornerNode100_1301 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (8,2) (7,0) := by
  simpa [Prod.swap] using (p340 big)
theorem cornerNode100_1302 {n : ℕ} (big : 17<n) : Win n 4 (6,4) (8,2) (6,1) := by
  exact checkMove (k:=3) big (6,4) (8,2) (6,1) (5,3) (8,2) [(5,0),(5,1),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1299 big),⟨(cornerNode100_1300 big),⟨(cornerNode100_1301 big),True.intro⟩⟩⟩
theorem cornerNode100_1303 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (2,2) (7,0) := by
  exact checkMove (k:=4) big (6,4) (2,2) (7,0) (6,4) (8,2) [(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_1302 big),True.intro⟩
theorem cornerNode100_1304 {n : ℕ} (big : 17<n) : Win n 1 (7,2) (5,1) (8,0) := by
  simpa [Prod.swap] using (p1101 big)
theorem cornerNode100_1305 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (5,1) (7,0) := by
  simpa [Prod.swap] using (p1102 big)
theorem cornerNode100_1306 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (5,1) (7,0) := by
  simpa [Prod.swap] using (p1103 big)
theorem cornerNode100_1307 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (5,1) (9,0) := by
  simpa [Prod.swap] using (p1104 big)
theorem cornerNode100_1308 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (5,1) (8,0) := by
  simpa [Prod.swap] using (p1105 big)
theorem cornerNode100_1309 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (5,2) (7,1) := by
  exact checkMove (k:=2) big (7,3) (5,2) (7,1) (7,3) (5,1) [(7,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1305 big),⟨(cornerNode100_1308 big),True.intro⟩⟩
theorem cornerNode100_1310 {n : ℕ} (big : 17<n) : Win n 4 (7,3) (2,2) (6,0) := by
  exact checkMove (k:=3) big (7,3) (2,2) (6,0) (7,3) (5,2) [(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_1309 big),True.intro⟩
theorem cornerNode100_1311 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (3,1) (6,0) := by
  simpa [Prod.swap] using (p1138 big)
theorem cornerNode100_1312 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (4,2) (5,0) := by
  simpa [Prod.swap] using (p1139 big)
theorem cornerNode100_1313 {n : ℕ} (big : 17<n) : Win n 1 (7,2) (9,7) (7,0) := by
  simpa [Prod.swap] using (p1140 big)
theorem cornerNode100_1314 {n : ℕ} (big : 17<n) : Win n 2 (7,2) (4,2) (8,0) := by
  simpa [Prod.swap] using (p1141 big)
theorem cornerNode100_1315 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (4,2) (7,0) := by
  simpa [Prod.swap] using (p1142 big)
theorem cornerNode100_1316 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (4,2) (7,1) := by
  simpa [Prod.swap] using (p1137 big)
theorem cornerNode100_1317 {n : ℕ} (big : 17<n) : Win n 4 (7,3) (2,2) (6,1) := by
  exact checkMove (k:=3) big (7,3) (2,2) (6,1) (7,3) (4,2) [(5,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_1312 big),⟨(cornerNode100_1315 big),⟨(cornerNode100_1316 big),True.intro⟩⟩⟩
theorem cornerNode100_1318 {n : ℕ} (big : 17<n) : Win n 1 (7,2) (2,2) (6,0) := by
  exact checkMove (k:=0) big (7,2) (2,2) (6,0) (7,2) (4,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1319 {n : ℕ} (big : 17<n) : Win n 1 (7,2) (9,9) (7,0) := by
  exact checkMove (k:=0) big (7,2) (9,9) (7,0) (7,2) (0,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1320 {n : ℕ} (big : 17<n) : Win n 2 (7,2) (2,2) (8,0) := by
  exact checkMove (k:=1) big (7,2) (2,2) (8,0) (7,2) (9,9) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1319 big),True.intro⟩
theorem cornerNode100_1321 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (2,2) (7,0) := by
  exact checkMove (k:=2) big (7,3) (2,2) (7,0) (7,2) (2,2) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1318 big) (by decide : 1≤2)),⟨(cornerNode100_1320 big),True.intro⟩⟩
theorem cornerNode100_1322 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (9,1) (6,0) := by
  simpa [Prod.swap] using (p205 big)
theorem cornerNode100_1324 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (9,1) (7,0) := by
  simpa [Prod.swap] using (swapWin (p1650 big))
theorem cornerNode100_1325 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (9,2) (7,1) := by
  exact checkMove (k:=2) big (7,3) (9,2) (7,1) (7,3) (9,1) [(6,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1322 big),⟨(cornerNode100_1324 big),True.intro⟩⟩
theorem cornerNode100_1326 {n : ℕ} (big : 17<n) : Win n 4 (7,3) (2,2) (8,0) := by
  exact checkMove (k:=3) big (7,3) (2,2) (8,0) (7,3) (9,2) [(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_1325 big),True.intro⟩
theorem cornerNode100_1327 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (9,9) (7,0) := by
  exact checkMove (k:=2) big (7,3) (9,9) (7,0) (7,3) (9,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1322 big),True.intro⟩
theorem cornerNode100_1328 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (9,9) (7,1) := by
  exact checkMove (k:=2) big (7,3) (9,9) (7,1) (7,3) (9,1) [(6,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1322 big),⟨(cornerNode100_1324 big),True.intro⟩⟩
theorem cornerNode100_1329 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (9,9) (8,0) := by
  exact checkMove (k:=1) big (7,3) (9,9) (8,0) (7,2) (9,9) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1319 big),True.intro⟩
theorem cornerNode100_1330 {n : ℕ} (big : 17<n) : Win n 4 (7,3) (2,2) (8,1) := by
  exact checkMove (k:=3) big (7,3) (2,2) (8,1) (7,3) (9,9) [(7,0),(7,1),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1327 big),⟨(cornerNode100_1328 big),⟨(liftBudget (cornerNode100_1329 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_1331 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (2,2) (7,1) := by
  exact checkMove (k:=4) big (6,4) (2,2) (7,1) (7,3) (2,2) [(6,0),(6,1),(7,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_1310 big),⟨(cornerNode100_1317 big),⟨(liftBudget (cornerNode100_1321 big) (by decide : 3≤4)),⟨(cornerNode100_1326 big),⟨(cornerNode100_1330 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_1332 {n : ℕ} (big : 17<n) : Win n 6 (5,5) (2,2) (6,1) := by
  exact checkMove (k:=5) big (5,5) (2,2) (6,1) (6,4) (2,2) [(5,0),(5,1),(6,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_1288 big),⟨(cornerNode100_1289 big),⟨(cornerNode100_1296 big),⟨(cornerNode100_1303 big),⟨(cornerNode100_1331 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_1333 {n : ℕ} (big : 17<n) : Win n 7 (6,6) (2,2) (5,1) := by
  exact checkMove (k:=6) big (6,6) (2,2) (5,1) (5,5) (2,2) [(4,1),(5,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_1273 big),⟨(cornerNode100_1275 big),⟨(cornerNode100_1286 big),⟨(cornerNode100_1332 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1334 {n : ℕ} (big : 17<n) : Win n 8 (6,6) (1,3) (4,1) := by
  exact checkMove (k:=7) big (6,6) (1,3) (4,1) (6,6) (2,2) [(3,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1246 big) (by decide : 6≤7)),⟨(cornerNode100_1256 big),⟨(cornerNode100_1333 big),True.intro⟩⟩⟩
theorem cornerNode100_1335 {n : ℕ} (big : 17<n) : Win n 7 (5,5) (1,3) (5,1) := by
  exact checkMove (k:=6) big (5,5) (1,3) (5,1) (5,5) (2,2) [(4,1),(5,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_1273 big),⟨(cornerNode100_1275 big),⟨(cornerNode100_1286 big),⟨(cornerNode100_1332 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1336 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (2,2) (3,0) := by
  exact checkMove (k:=4) big (6,4) (2,2) (3,0) (5,3) (2,2) [(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_1266 big),True.intro⟩
theorem cornerNode100_1337 {n : ℕ} (big : 17<n) : Win n 6 (6,4) (1,3) (4,1) := by
  exact checkMove (k:=5) big (6,4) (1,3) (4,1) (6,4) (2,2) [(3,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_1336 big),⟨(cornerNode100_1288 big),⟨(cornerNode100_1289 big),True.intro⟩⟩⟩
theorem cornerNode100_1338 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (1,3) (4,2) := by
  exact checkMove (k:=4) big (6,4) (1,3) (4,2) (6,3) (1,3) [(3,2),(4,1),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_422 big),⟨(cornerNode100_425 big),⟨(cornerNode100_432 big),True.intro⟩⟩⟩
theorem cornerNode100_1339 {n : ℕ} (big : 17<n) : Win n 4 (6,4) (4,2) (6,1) := by
  exact checkMove (k:=3) big (6,4) (4,2) (6,1) (7,3) (4,2) [(5,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_1312 big),⟨(cornerNode100_1315 big),⟨(cornerNode100_1316 big),True.intro⟩⟩⟩
theorem cornerNode100_1340 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (4,3) (5,0) := by
  exact checkMove (k:=4) big (6,4) (4,3) (5,0) (6,4) (4,2) [(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_1339 big),True.intro⟩
theorem cornerNode100_1341 {n : ℕ} (big : 17<n) : Win n 4 (6,4) (4,3) (6,0) := by
  exact checkMove (k:=3) big (6,4) (4,3) (6,0) (6,4) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_740 big),True.intro⟩
theorem cornerNode100_1342 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (4,3) (6,2) := by
  exact checkMove (k:=4) big (6,4) (4,3) (6,2) (6,4) (6,3) [(5,1),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_756 big),⟨(cornerNode100_762 big),True.intro⟩⟩
theorem cornerNode100_1343 {n : ℕ} (big : 17<n) : Win n 6 (6,4) (1,3) (5,1) := by
  exact checkMove (k:=5) big (6,4) (1,3) (5,1) (6,4) (4,3) [(5,0),(6,0),(6,2)]
    (by decide) (by decide) ⟨(cornerNode100_1340 big),⟨(liftBudget (cornerNode100_1341 big) (by decide : 4≤5)),⟨(cornerNode100_1342 big),True.intro⟩⟩⟩
theorem cornerNode100_1344 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (8,1) (4,0) := by
  simpa [Prod.swap] using (p145 big)
theorem cornerNode100_1345 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (8,1) (5,0) := by
  simpa [Prod.swap] using (p17 big)
theorem cornerNode100_1346 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (8,1) (6,0) := by
  simpa [Prod.swap] using (p19 big)
theorem cornerNode100_1347 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (6,3) (5,1) := by
  exact checkMove (k:=2) big (5,3) (6,3) (5,1) (5,3) (8,1) [(4,0),(5,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1344 big),⟨(cornerNode100_1345 big),⟨(cornerNode100_1346 big),True.intro⟩⟩⟩
theorem cornerNode100_1348 {n : ℕ} (big : 17<n) : Win n 4 (6,4) (6,3) (5,0) := by
  exact checkMove (k:=3) big (6,4) (6,3) (5,0) (5,3) (6,3) [(4,0),(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_753 big),⟨(cornerNode100_1347 big),True.intro⟩⟩
theorem cornerNode100_1349 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (6,3) (7,1) := by
  exact checkMove (k:=2) big (7,3) (6,3) (7,1) (7,3) (4,1) [(6,0),(7,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_733 big),⟨(cornerNode100_734 big),⟨(cornerNode100_739 big),True.intro⟩⟩⟩
theorem cornerNode100_1350 {n : ℕ} (big : 17<n) : Win n 4 (6,4) (6,3) (7,0) := by
  exact checkMove (k:=3) big (6,4) (6,3) (7,0) (7,3) (6,3) [(7,1),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1349 big),⟨(cornerNode100_761 big),True.intro⟩⟩
theorem cornerNode100_1351 {n : ℕ} (big : 17<n) : Win n 6 (6,4) (1,3) (6,1) := by
  exact checkMove (k:=5) big (6,4) (1,3) (6,1) (6,4) (6,3) [(5,0),(5,1),(7,0),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1348 big) (by decide : 4≤5)),⟨(liftBudget (cornerNode100_756 big) (by decide : 4≤5)),⟨(liftBudget (cornerNode100_1350 big) (by decide : 4≤5)),⟨(liftBudget (cornerNode100_762 big) (by decide : 4≤5)),True.intro⟩⟩⟩⟩
theorem cornerNode100_1352 {n : ℕ} (big : 17<n) : Win n 5 (6,4) (1,3) (6,2) := by
  exact checkMove (k:=4) big (6,4) (1,3) (6,2) (6,4) (6,3) [(5,1),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_756 big),⟨(cornerNode100_762 big),True.intro⟩⟩
theorem cornerNode100_1353 {n : ℕ} (big : 17<n) : Win n 7 (5,5) (1,3) (5,2) := by
  exact checkMove (k:=6) big (5,5) (1,3) (5,2) (6,4) (1,3) [(4,1),(4,2),(5,1),(6,1),(6,2)]
    (by decide) (by decide) ⟨(cornerNode100_1337 big),⟨(liftBudget (cornerNode100_1338 big) (by decide : 5≤6)),⟨(cornerNode100_1343 big),⟨(cornerNode100_1351 big),⟨(liftBudget (cornerNode100_1352 big) (by decide : 5≤6)),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_1354 {n : ℕ} (big : 17<n) : Win n 8 (6,6) (1,3) (4,2) := by
  exact checkMove (k:=7) big (6,6) (1,3) (4,2) (5,5) (1,3) [(3,2),(4,1),(5,1),(5,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_508 big) (by decide : 6≤7)),⟨(liftBudget (cornerNode100_471 big) (by decide : 6≤7)),⟨(cornerNode100_1335 big),⟨(cornerNode100_1353 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1355 {n : ℕ} (big : 17<n) : Win n 9 (6,6) (1,5) (3,2) := by
  exact checkMove (k:=8) big (6,6) (1,5) (3,2) (6,6) (1,3) [(2,1),(4,1),(4,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1245 big) (by decide : 7≤8)),⟨(cornerNode100_1334 big),⟨(cornerNode100_1354 big),True.intro⟩⟩⟩
theorem cornerNode100_1356 {n : ℕ} (big : 17<n) : Win n 1 (5,2) (3,5) (5,0) := by
  exact checkMove (k:=0) big (5,2) (3,5) (5,0) (5,2) (3,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1357 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (3,5) (4,0) := by
  exact checkMove (k:=1) big (4,3) (3,5) (4,0) (5,2) (3,5) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1356 big),True.intro⟩
theorem cornerNode100_1358 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (7,1) (4,0) := by
  simpa [Prod.swap] using (p361 big)
theorem cornerNode100_1359 {n : ℕ} (big : 17<n) : Win n 4 (4,3) (3,5) (5,0) := by
  exact checkMove (k:=3) big (4,3) (3,5) (5,0) (4,3) (7,1) [(4,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1358 big) (by decide : 2≤3)),True.intro⟩
theorem cornerNode100_1360 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (7,1) (5,0) := by
  simpa [Prod.swap] using (p362 big)
theorem cornerNode100_1361 {n : ℕ} (big : 17<n) : Win n 4 (4,3) (3,5) (5,1) := by
  exact checkMove (k:=3) big (4,3) (3,5) (5,1) (4,3) (7,1) [(4,0),(5,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1358 big) (by decide : 2≤3)),⟨(liftBudget (cornerNode100_1360 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_1362 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (3,5) (4,1) := by
  exact checkMove (k:=4) big (5,4) (3,5) (4,1) (4,3) (3,5) [(4,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1357 big) (by decide : 2≤4)),⟨(cornerNode100_1359 big),⟨(cornerNode100_1361 big),True.intro⟩⟩⟩
theorem cornerNode100_1363 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (3,2) (5,1) := by
  exact checkMove (k:=2) big (5,3) (3,2) (5,1) (5,3) (3,1) [(5,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_708 big),⟨(cornerNode100_711 big),True.intro⟩⟩
theorem cornerNode100_1364 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (3,2) (4,0) := by
  exact checkMove (k:=3) big (5,4) (3,2) (4,0) (5,3) (3,2) [(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_1363 big),True.intro⟩
theorem cornerNode100_1367 {n : ℕ} (big : 17<n) : Win n 2 (4,3) (9,1) (5,0) := by
  simpa [Prod.swap] using (swapWin (p1258 big))
theorem cornerNode100_1369 {n : ℕ} (big : 17<n) : Win n 3 (5,4) (9,1) (6,0) := by
  simpa [Prod.swap] using (swapWin (p1260 big))
theorem cornerNode100_1370 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (4,1) (7,0) := by
  exact checkMove (k:=3) big (5,4) (4,1) (7,0) (5,4) (9,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1369 big),True.intro⟩
theorem cornerNode100_1371 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (3,2) (6,0) := by
  exact checkMove (k:=4) big (5,4) (3,2) (6,0) (5,4) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1370 big),True.intro⟩
theorem cornerNode100_1372 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (3,2) (6,1) := by
  exact checkMove (k:=4) big (5,4) (3,2) (6,1) (6,3) (3,2) [(5,1),(6,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_785 big),⟨(liftBudget (cornerNode100_678 big) (by decide : 3≤4)),⟨(cornerNode100_786 big),⟨(cornerNode100_790 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1373 {n : ℕ} (big : 17<n) : Win n 6 (5,4) (3,5) (5,1) := by
  exact checkMove (k:=5) big (5,4) (3,5) (5,1) (5,4) (3,2) [(4,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1364 big) (by decide : 4≤5)),⟨(cornerNode100_1371 big),⟨(cornerNode100_1372 big),True.intro⟩⟩⟩
theorem cornerNode100_1374 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (3,5) (5,2) := by
  exact checkMove (k:=4) big (5,4) (3,5) (5,2) (5,4) (5,3) [(4,1),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_463 big),⟨(cornerNode100_469 big),True.intro⟩⟩
theorem cornerNode100_1375 {n : ℕ} (big : 17<n) : Win n 7 (5,5) (3,5) (4,2) := by
  exact checkMove (k:=6) big (5,5) (3,5) (4,2) (5,4) (3,5) [(4,1),(5,1),(5,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1362 big) (by decide : 5≤6)),⟨(cornerNode100_1373 big),⟨(liftBudget (cornerNode100_1374 big) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem cornerNode100_1376 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (7,4) (5,0) := by
  simpa [Prod.swap] using (p192 big)
theorem cornerNode100_1377 {n : ℕ} (big : 17<n) : Win n 3 (5,3) (7,4) (5,1) := by
  exact checkMove (k:=2) big (5,3) (7,4) (5,1) (5,3) (7,1) [(4,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_449 big),⟨(cornerNode100_452 big),True.intro⟩⟩
theorem cornerNode100_1379 {n : ℕ} (big : 17<n) : Win n 2 (5,3) (7,4) (6,0) := by
  simpa [Prod.swap] using (p193 big)
theorem cornerNode100_1380 {n : ℕ} (big : 17<n) : Win n 4 (5,3) (3,0) (6,1) := by
  exact checkMove (k:=3) big (5,3) (3,0) (6,1) (5,3) (7,4) [(5,0),(5,1),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1376 big),⟨(cornerNode100_1377 big),⟨(liftBudget (cornerNode100_1379 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_1381 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (3,0) (5,1) := by
  exact checkMove (k:=4) big (5,4) (3,0) (5,1) (5,3) (3,0) [(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_1380 big),True.intro⟩
theorem cornerNode100_1382 {n : ℕ} (big : 17<n) : Win n 6 (5,4) (3,5) (4,2) := by
  exact checkMove (k:=5) big (5,4) (3,5) (4,2) (5,4) (3,0) [(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_1381 big),True.intro⟩
theorem cornerNode100_1383 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (3,5) (5,0) := by
  exact checkMove (k:=3) big (6,3) (3,5) (5,0) (6,3) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_431 big),True.intro⟩
theorem cornerNode100_1384 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (3,5) (5,1) := by
  exact checkMove (k:=3) big (6,3) (3,5) (5,1) (6,3) (3,1) [(5,0),(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_427 big) (by decide : 2≤3)),⟨(cornerNode100_431 big),True.intro⟩⟩
theorem cornerNode100_1385 {n : ℕ} (big : 17<n) : Win n 1 (6,2) (3,5) (5,0) := by
  exact checkMove (k:=0) big (6,2) (3,5) (5,0) (6,2) (3,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1386 {n : ℕ} (big : 17<n) : Win n 1 (6,2) (8,5) (6,0) := by
  simpa [Prod.swap] using (p991 big)
theorem cornerNode100_1387 {n : ℕ} (big : 17<n) : Win n 2 (6,2) (3,5) (7,0) := by
  exact checkMove (k:=1) big (6,2) (3,5) (7,0) (6,2) (8,5) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1386 big),True.intro⟩
theorem cornerNode100_1388 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (3,5) (6,0) := by
  exact checkMove (k:=2) big (6,3) (3,5) (6,0) (6,2) (3,5) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1385 big) (by decide : 1≤2)),⟨(cornerNode100_1387 big),True.intro⟩⟩
theorem cornerNode100_1389 {n : ℕ} (big : 17<n) : Win n 2 (7,2) (3,5) (6,0) := by
  exact checkMove (k:=1) big (7,2) (3,5) (6,0) (7,2) (5,3) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_464 big),True.intro⟩
theorem cornerNode100_1390 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (3,5) (7,0) := by
  exact checkMove (k:=2) big (6,3) (3,5) (7,0) (7,2) (3,5) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1389 big),True.intro⟩
theorem cornerNode100_1391 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (3,5) (6,1) := by
  exact checkMove (k:=4) big (5,4) (3,5) (6,1) (6,3) (3,5) [(5,0),(5,1),(6,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1383 big),⟨(cornerNode100_1384 big),⟨(liftBudget (cornerNode100_1388 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_1390 big) (by decide : 3≤4)),True.intro⟩⟩⟩⟩
theorem cornerNode100_1392 {n : ℕ} (big : 17<n) : Win n 7 (5,5) (3,5) (5,2) := by
  exact checkMove (k:=6) big (5,5) (3,5) (5,2) (5,4) (3,5) [(4,1),(4,2),(5,1),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1362 big) (by decide : 5≤6)),⟨(cornerNode100_1382 big),⟨(cornerNode100_1373 big),⟨(liftBudget (cornerNode100_1391 big) (by decide : 5≤6)),True.intro⟩⟩⟩⟩
theorem cornerNode100_1393 {n : ℕ} (big : 17<n) : Win n 8 (5,5) (1,5) (4,3) := by
  exact checkMove (k:=7) big (5,5) (1,5) (4,3) (5,5) (3,5) [(4,2),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_1375 big),⟨(cornerNode100_1392 big),True.intro⟩⟩
theorem cornerNode100_1394 {n : ℕ} (big : 17<n) : Win n 9 (6,6) (1,5) (3,4) := by
  exact checkMove (k:=8) big (6,6) (1,5) (3,4) (5,5) (1,5) [(2,3),(4,3)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_530 big) (by decide : 7≤8)),⟨(cornerNode100_1393 big),True.intro⟩⟩
theorem cornerNode100_1395 {n : ℕ} (big : 17<n) : Win n 6 (7,6) (1,5) (3,0) := by
  exact checkMove (k:=5) big (7,6) (1,5) (3,0) (7,6) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_620 big),True.intro⟩
theorem cornerNode100_1396 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (1,5) (3,1) := by
  exact checkMove (k:=7) big (7,6) (1,5) (3,1) (7,6) (1,2) [(2,0),(4,0),(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_628 big),⟨(liftBudget (cornerNode100_639 big) (by decide : 6≤7)),⟨(cornerNode100_696 big),True.intro⟩⟩⟩
theorem cornerNode100_1397 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (1,3) (2,0) := by
  exact checkMove (k:=6) big (6,5) (1,3) (2,0) (6,5) (1,2) [(3,1)]
    (by decide) (by decide) ⟨(cornerNode100_643 big),True.intro⟩
theorem cornerNode100_1398 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (1,3) (2,1) := by
  exact checkMove (k:=3) big (5,4) (1,3) (2,1) (4,3) (1,3) [(2,0),(3,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_583 big) (by decide : 2≤3)),⟨(cornerNode100_474 big),True.intro⟩⟩
theorem cornerNode100_1399 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (1,3) (3,2) := by
  exact checkMove (k:=5) big (6,5) (1,3) (3,2) (5,4) (1,3) [(2,1),(4,1),(4,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1398 big) (by decide : 4≤5)),⟨(cornerNode100_486 big),⟨(cornerNode100_433 big),True.intro⟩⟩⟩
theorem cornerNode100_1400 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (1,3) (2,1) := by
  exact checkMove (k:=7) big (7,6) (1,3) (2,1) (6,5) (1,3) [(2,0),(3,0),(3,2)]
    (by decide) (by decide) ⟨(cornerNode100_1397 big),⟨(liftBudget (cornerNode100_616 big) (by decide : 6≤7)),⟨(liftBudget (cornerNode100_1399 big) (by decide : 6≤7)),True.intro⟩⟩⟩
theorem cornerNode100_1401 {n : ℕ} (big : 17<n) : Win n 6 (7,6) (2,2) (3,0) := by
  exact checkMove (k:=5) big (7,6) (2,2) (3,0) (7,6) (1,1) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_620 big),True.intro⟩
theorem cornerNode100_1402 {n : ℕ} (big : 17<n) : Win n 5 (7,6) (3,1) (6,0) := by
  exact checkMove (k:=4) big (7,6) (3,1) (6,0) (6,5) (3,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1247 big),⟨(cornerNode100_1254 big),True.intro⟩⟩
theorem cornerNode100_1403 {n : ℕ} (big : 17<n) : Win n 7 (7,6) (2,2) (5,0) := by
  exact checkMove (k:=6) big (7,6) (2,2) (5,0) (7,6) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1402 big) (by decide : 5≤6)),True.intro⟩
theorem cornerNode100_1404 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (2,2) (3,0) := by
  exact checkMove (k:=3) big (5,4) (2,2) (3,0) (4,3) (2,2) [(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_1257 big),True.intro⟩
theorem cornerNode100_1405 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (2,2) (5,0) := by
  exact checkMove (k:=3) big (5,4) (2,2) (5,0) (5,4) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_437 big),True.intro⟩
theorem cornerNode100_1406 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (2,2) (5,1) := by
  exact checkMove (k:=4) big (5,4) (2,2) (5,1) (5,3) (2,2) [(4,1),(5,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_1266 big),⟨(liftBudget (cornerNode100_707 big) (by decide : 3≤4)),⟨(cornerNode100_1267 big),⟨(cornerNode100_1271 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1407 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (2,2) (4,1) := by
  exact checkMove (k:=5) big (6,5) (2,2) (4,1) (5,4) (2,2) [(3,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1404 big) (by decide : 4≤5)),⟨(liftBudget (cornerNode100_1405 big) (by decide : 4≤5)),⟨(cornerNode100_1406 big),True.intro⟩⟩⟩
theorem cornerNode100_1408 {n : ℕ} (big : 17<n) : Win n 3 (6,4) (3,1) (5,0) := by
  exact checkMove (k:=2) big (6,4) (3,1) (5,0) (5,3) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_711 big),True.intro⟩
theorem cornerNode100_1409 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (3,1) (7,0) := by
  exact checkMove (k:=0) big (8,2) (3,1) (7,0) (8,2) (7,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1410 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (3,1) (9,0) := by
  exact checkMove (k:=0) big (8,2) (3,1) (9,0) (8,2) (9,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1411 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (3,1) (8,0) := by
  exact checkMove (k:=1) big (7,3) (3,1) (8,0) (8,2) (3,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_1409 big),⟨(cornerNode100_1410 big),True.intro⟩⟩
theorem cornerNode100_1412 {n : ℕ} (big : 17<n) : Win n 3 (6,4) (3,1) (7,0) := by
  exact checkMove (k:=2) big (6,4) (3,1) (7,0) (7,3) (3,1) [(6,0),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1311 big),⟨(cornerNode100_1411 big),True.intro⟩⟩
theorem cornerNode100_1413 {n : ℕ} (big : 17<n) : Win n 4 (6,5) (3,1) (6,0) := by
  exact checkMove (k:=3) big (6,5) (3,1) (6,0) (6,4) (3,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1408 big),⟨(cornerNode100_1412 big),True.intro⟩⟩
theorem cornerNode100_1414 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (2,2) (5,0) := by
  exact checkMove (k:=5) big (6,5) (2,2) (5,0) (6,5) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1413 big) (by decide : 4≤5)),True.intro⟩
theorem cornerNode100_1415 {n : ℕ} (big : 17<n) : Win n 3 (5,4) (9,1) (5,0) := by
  exact checkMove (k:=2) big (5,4) (9,1) (5,0) (5,3) (9,1) [(4,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1278 big),⟨(cornerNode100_1281 big),True.intro⟩⟩
theorem cornerNode100_1416 {n : ℕ} (big : 17<n) : Win n 3 (5,4) (9,1) (7,0) := by
  exact checkMove (k:=2) big (5,4) (9,1) (7,0) (5,3) (9,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1281 big),True.intro⟩
theorem cornerNode100_1417 {n : ℕ} (big : 17<n) : Win n 4 (6,5) (9,1) (6,0) := by
  exact checkMove (k:=3) big (6,5) (9,1) (6,0) (5,4) (9,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1415 big),⟨(cornerNode100_1416 big),True.intro⟩⟩
theorem cornerNode100_1418 {n : ℕ} (big : 17<n) : Win n 5 (6,5) (1,1) (7,0) := by
  exact checkMove (k:=4) big (6,5) (1,1) (7,0) (6,5) (9,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1417 big),True.intro⟩
theorem cornerNode100_1419 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (2,2) (6,0) := by
  exact checkMove (k:=5) big (6,5) (2,2) (6,0) (6,5) (1,1) [(5,0),(7,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_619 big) (by decide : 4≤5)),⟨(cornerNode100_1418 big),True.intro⟩⟩
theorem cornerNode100_1420 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (2,2) (6,1) := by
  exact checkMove (k:=5) big (6,5) (2,2) (6,1) (6,4) (2,2) [(5,0),(5,1),(6,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_1288 big),⟨(cornerNode100_1289 big),⟨(cornerNode100_1296 big),⟨(cornerNode100_1303 big),⟨(cornerNode100_1331 big),True.intro⟩⟩⟩⟩⟩
theorem cornerNode100_1421 {n : ℕ} (big : 17<n) : Win n 7 (7,6) (2,2) (5,1) := by
  exact checkMove (k:=6) big (7,6) (2,2) (5,1) (6,5) (2,2) [(4,1),(5,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_1407 big),⟨(cornerNode100_1414 big),⟨(cornerNode100_1419 big),⟨(cornerNode100_1420 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1422 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (1,3) (4,1) := by
  exact checkMove (k:=7) big (7,6) (1,3) (4,1) (7,6) (2,2) [(3,0),(5,0),(5,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1401 big) (by decide : 6≤7)),⟨(cornerNode100_1403 big),⟨(cornerNode100_1421 big),True.intro⟩⟩⟩
theorem cornerNode100_1423 {n : ℕ} (big : 17<n) : Win n 4 (6,4) (4,3) (5,1) := by
  exact checkMove (k:=3) big (6,4) (4,3) (5,1) (5,3) (4,3) [(5,0),(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_502 big) (by decide : 2≤3)),⟨(cornerNode100_505 big),True.intro⟩⟩
theorem cornerNode100_1424 {n : ℕ} (big : 17<n) : Win n 5 (6,5) (4,3) (5,0) := by
  exact checkMove (k:=4) big (6,5) (4,3) (5,0) (6,4) (4,3) [(5,1),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1423 big),⟨(cornerNode100_1341 big),True.intro⟩⟩
theorem cornerNode100_1425 {n : ℕ} (big : 17<n) : Win n 5 (6,5) (4,3) (6,0) := by
  exact checkMove (k:=4) big (6,5) (4,3) (6,0) (6,5) (4,1) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_652 big),True.intro⟩
theorem cornerNode100_1426 {n : ℕ} (big : 17<n) : Win n 4 (7,4) (4,3) (5,1) := by
  exact checkMove (k:=3) big (7,4) (4,3) (5,1) (6,3) (4,3) [(5,0),(6,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_720 big) (by decide : 2≤3)),⟨(cornerNode100_721 big),True.intro⟩⟩
theorem cornerNode100_1427 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (10,3) (8,0) := by
  simpa [Prod.swap] using (p9 big)
theorem cornerNode100_1428 {n : ℕ} (big : 17<n) : Win n 2 (8,2) (4,3) (9,0) := by
  exact checkMove (k:=1) big (8,2) (4,3) (9,0) (8,2) (10,3) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1427 big),True.intro⟩
theorem cornerNode100_1429 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (4,3) (8,0) := by
  exact checkMove (k:=2) big (7,3) (4,3) (8,0) (8,2) (4,3) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_1428 big),True.intro⟩
theorem cornerNode100_1430 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (9,8) (7,0) := by
  exact checkMove (k:=2) big (7,3) (9,8) (7,0) (7,3) (9,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1322 big),True.intro⟩
theorem cornerNode100_1431 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (9,8) (7,1) := by
  exact checkMove (k:=2) big (7,3) (9,8) (7,1) (7,3) (9,1) [(6,0),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1322 big),⟨(cornerNode100_1324 big),True.intro⟩⟩
theorem cornerNode100_1432 {n : ℕ} (big : 17<n) : Win n 1 (7,2) (9,8) (7,0) := by
  exact checkMove (k:=0) big (7,2) (9,8) (7,0) (7,2) (1,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1433 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (9,8) (8,0) := by
  exact checkMove (k:=1) big (7,3) (9,8) (8,0) (7,2) (9,8) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1432 big),True.intro⟩
theorem cornerNode100_1434 {n : ℕ} (big : 17<n) : Win n 4 (7,3) (4,3) (8,1) := by
  exact checkMove (k:=3) big (7,3) (4,3) (8,1) (7,3) (9,8) [(7,0),(7,1),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1430 big),⟨(cornerNode100_1431 big),⟨(liftBudget (cornerNode100_1433 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_1435 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (4,3) (7,1) := by
  exact checkMove (k:=4) big (7,4) (4,3) (7,1) (7,3) (4,3) [(6,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_731 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_1429 big) (by decide : 3≤4)),⟨(cornerNode100_1434 big),True.intro⟩⟩⟩
theorem cornerNode100_1437 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (7,3) (5,0) := by
  simpa [Prod.swap] using (p249 big)
theorem cornerNode100_1438 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (7,3) (6,0) := by
  simpa [Prod.swap] using (p250 big)
theorem cornerNode100_1439 {n : ℕ} (big : 17<n) : Win n 4 (7,4) (7,3) (6,1) := by
  exact checkMove (k:=3) big (7,4) (7,3) (6,1) (6,3) (7,3) [(5,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1437 big),⟨(liftBudget (cornerNode100_1438 big) (by decide : 2≤3)),True.intro⟩⟩
theorem cornerNode100_1440 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (7,3) (9,0) := by
  exact checkMove (k:=0) big (9,2) (7,3) (9,0) (9,2) (4,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1441 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (7,3) (8,0) := by
  exact checkMove (k:=1) big (8,3) (7,3) (8,0) (9,2) (7,3) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_1440 big),True.intro⟩
theorem cornerNode100_1442 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (7,4) (9,0) := by
  exact checkMove (k:=0) big (9,2) (7,4) (9,0) (9,2) (3,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1443 {n : ℕ} (big : 17<n) : Win n 2 (9,2) (7,3) (8,0) := by
  exact checkMove (k:=1) big (9,2) (7,3) (8,0) (9,2) (7,4) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_1442 big),True.intro⟩
theorem cornerNode100_1444 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (7,3) (9,0) := by
  exact checkMove (k:=2) big (8,3) (7,3) (9,0) (9,2) (7,3) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1443 big),True.intro⟩
theorem cornerNode100_1445 {n : ℕ} (big : 17<n) : Win n 4 (7,4) (7,3) (8,1) := by
  exact checkMove (k:=3) big (7,4) (7,3) (8,1) (8,3) (7,3) [(8,0),(9,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1441 big) (by decide : 2≤3)),⟨(cornerNode100_1444 big),True.intro⟩⟩
theorem cornerNode100_1446 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (4,3) (7,2) := by
  exact checkMove (k:=4) big (7,4) (4,3) (7,2) (7,4) (7,3) [(6,1),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_1439 big),⟨(cornerNode100_1445 big),True.intro⟩⟩
theorem cornerNode100_1447 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (4,3) (6,2) := by
  exact checkMove (k:=5) big (6,5) (4,3) (6,2) (7,4) (4,3) [(5,1),(7,1),(7,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1426 big) (by decide : 4≤5)),⟨(cornerNode100_1435 big),⟨(cornerNode100_1446 big),True.intro⟩⟩⟩
theorem cornerNode100_1448 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (1,3) (5,1) := by
  exact checkMove (k:=6) big (6,5) (1,3) (5,1) (6,5) (4,3) [(5,0),(6,0),(6,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1424 big) (by decide : 5≤6)),⟨(liftBudget (cornerNode100_1425 big) (by decide : 5≤6)),⟨(cornerNode100_1447 big),True.intro⟩⟩⟩
theorem cornerNode100_1449 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (3,2) (5,1) := by
  exact checkMove (k:=3) big (5,4) (3,2) (5,1) (6,3) (3,2) [(4,0),(6,0),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_675 big),⟨(cornerNode100_678 big),⟨(cornerNode100_679 big),True.intro⟩⟩⟩
theorem cornerNode100_1450 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (3,3) (4,0) := by
  exact checkMove (k:=4) big (5,4) (3,3) (4,0) (5,4) (3,2) [(5,1)]
    (by decide) (by decide) ⟨(cornerNode100_1449 big),True.intro⟩
theorem cornerNode100_1451 {n : ℕ} (big : 17<n) : Win n 4 (5,4) (3,3) (5,0) := by
  exact checkMove (k:=3) big (5,4) (3,3) (5,0) (5,4) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_437 big),True.intro⟩
theorem cornerNode100_1452 {n : ℕ} (big : 17<n) : Win n 5 (5,4) (3,3) (5,2) := by
  exact checkMove (k:=4) big (5,4) (3,3) (5,2) (5,4) (5,3) [(4,1),(6,1)]
    (by decide) (by decide) ⟨(cornerNode100_463 big),⟨(cornerNode100_469 big),True.intro⟩⟩
theorem cornerNode100_1453 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (3,3) (4,1) := by
  exact checkMove (k:=5) big (6,5) (3,3) (4,1) (5,4) (3,3) [(4,0),(5,0),(5,2)]
    (by decide) (by decide) ⟨(cornerNode100_1450 big),⟨(liftBudget (cornerNode100_1451 big) (by decide : 4≤5)),⟨(cornerNode100_1452 big),True.intro⟩⟩⟩
theorem cornerNode100_1454 {n : ℕ} (big : 17<n) : Win n 4 (7,4) (3,3) (5,0) := by
  exact checkMove (k:=3) big (7,4) (3,3) (5,0) (7,4) (3,1) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1248 big),True.intro⟩
theorem cornerNode100_1455 {n : ℕ} (big : 17<n) : Win n 2 (6,2) (3,3) (4,0) := by
  exact checkMove (k:=1) big (6,2) (3,3) (4,0) (5,2) (3,3) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_182 big),True.intro⟩
theorem cornerNode100_1456 {n : ℕ} (big : 17<n) : Win n 1 (6,2) (3,3) (5,0) := by
  exact checkMove (k:=0) big (6,2) (3,3) (5,0) (6,2) (3,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1457 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (3,3) (4,1) := by
  exact checkMove (k:=2) big (7,3) (3,3) (4,1) (6,2) (3,3) [(4,0),(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_1455 big),⟨(liftBudget (cornerNode100_1456 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_1458 {n : ℕ} (big : 17<n) : Win n 2 (7,3) (5,3) (6,0) := by
  exact checkMove (k:=1) big (7,3) (5,3) (6,0) (7,2) (5,3) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_464 big),True.intro⟩
theorem cornerNode100_1459 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (5,3) (7,0) := by
  exact checkMove (k:=2) big (7,3) (5,3) (7,0) (7,2) (5,3) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_467 big),True.intro⟩
theorem cornerNode100_1460 {n : ℕ} (big : 17<n) : Win n 4 (7,3) (3,3) (6,1) := by
  exact checkMove (k:=3) big (7,3) (3,3) (6,1) (7,3) (5,3) [(6,0),(7,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1458 big) (by decide : 2≤3)),⟨(cornerNode100_1459 big),True.intro⟩⟩
theorem cornerNode100_1461 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (3,3) (5,2) := by
  exact checkMove (k:=4) big (7,4) (3,3) (5,2) (7,3) (3,3) [(4,1),(6,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1457 big) (by decide : 3≤4)),⟨(cornerNode100_1460 big),True.intro⟩⟩
theorem cornerNode100_1462 {n : ℕ} (big : 17<n) : Win n 2 (6,1) (3,3) (4,0) := by
  exact checkMove (k:=1) big (6,1) (3,3) (4,0) (5,2) (3,3) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_182 big),True.intro⟩
theorem cornerNode100_1463 {n : ℕ} (big : 17<n) : Win n 3 (7,2) (3,3) (4,1) := by
  exact checkMove (k:=2) big (7,2) (3,3) (4,1) (6,1) (3,3) [(4,0)]
    (by decide) (by decide) ⟨(cornerNode100_1462 big),True.intro⟩
theorem cornerNode100_1464 {n : ℕ} (big : 17<n) : Win n 4 (8,3) (3,3) (5,2) := by
  exact checkMove (k:=3) big (8,3) (3,3) (5,2) (7,2) (3,3) [(4,1)]
    (by decide) (by decide) ⟨(cornerNode100_1463 big),True.intro⟩
theorem cornerNode100_1465 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (5,3) (6,0) := by
  exact checkMove (k:=1) big (8,3) (5,3) (6,0) (7,2) (5,3) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_464 big),True.intro⟩
theorem cornerNode100_1466 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (5,3) (7,0) := by
  exact checkMove (k:=2) big (8,3) (5,3) (7,0) (7,2) (5,3) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_467 big),True.intro⟩
theorem cornerNode100_1467 {n : ℕ} (big : 17<n) : Win n 4 (8,3) (3,3) (6,1) := by
  exact checkMove (k:=3) big (8,3) (3,3) (6,1) (8,3) (5,3) [(6,0),(7,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1465 big) (by decide : 2≤3)),⟨(cornerNode100_1466 big),True.intro⟩⟩
theorem cornerNode100_1468 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (5,1) (7,0) := by
  exact checkMove (k:=1) big (8,3) (5,1) (7,0) (7,2) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1304 big),True.intro⟩
theorem cornerNode100_1469 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (6,1) (8,0) := by
  exact checkMove (k:=0) big (9,2) (6,1) (8,0) (9,2) (6,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1470 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (6,1) (10,0) := by
  exact checkMove (k:=0) big (9,2) (6,1) (10,0) (9,2) (10,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1471 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (6,1) (9,0) := by
  exact checkMove (k:=1) big (8,3) (6,1) (9,0) (9,2) (6,1) [(8,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_1469 big),⟨(cornerNode100_1470 big),True.intro⟩⟩
theorem cornerNode100_1472 {n : ℕ} (big : 17<n) : Win n 3 (8,3) (5,1) (8,0) := by
  exact checkMove (k:=2) big (8,3) (5,1) (8,0) (8,3) (6,1) [(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_1471 big),True.intro⟩
theorem cornerNode100_1473 {n : ℕ} (big : 17<n) : Win n 4 (8,3) (3,3) (7,1) := by
  exact checkMove (k:=3) big (8,3) (3,3) (7,1) (8,3) (5,1) [(7,0),(8,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1468 big) (by decide : 2≤3)),⟨(cornerNode100_1472 big),True.intro⟩⟩
theorem cornerNode100_1474 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (3,3) (6,2) := by
  exact checkMove (k:=4) big (7,4) (3,3) (6,2) (8,3) (3,3) [(5,2),(6,1),(7,1)]
    (by decide) (by decide) ⟨(cornerNode100_1464 big),⟨(cornerNode100_1467 big),⟨(cornerNode100_1473 big),True.intro⟩⟩⟩
theorem cornerNode100_1475 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (5,1) (8,0) := by
  exact checkMove (k:=0) big (9,2) (5,1) (8,0) (9,2) (6,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1476 {n : ℕ} (big : 17<n) : Win n 1 (9,2) (5,1) (10,0) := by
  exact checkMove (k:=0) big (9,2) (5,1) (10,0) (9,2) (10,1) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1477 {n : ℕ} (big : 17<n) : Win n 2 (8,3) (5,1) (9,0) := by
  exact checkMove (k:=1) big (8,3) (5,1) (9,0) (9,2) (5,1) [(8,0),(10,0)]
    (by decide) (by decide) ⟨(cornerNode100_1475 big),⟨(cornerNode100_1476 big),True.intro⟩⟩
theorem cornerNode100_1478 {n : ℕ} (big : 17<n) : Win n 3 (7,4) (5,1) (8,0) := by
  exact checkMove (k:=2) big (7,4) (5,1) (8,0) (8,3) (5,1) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_1468 big),⟨(cornerNode100_1477 big),True.intro⟩⟩
theorem cornerNode100_1479 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (3,3) (7,0) := by
  exact checkMove (k:=4) big (7,4) (3,3) (7,0) (7,4) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1478 big) (by decide : 3≤4)),True.intro⟩
theorem cornerNode100_1480 {n : ℕ} (big : 17<n) : Win n 2 (7,2) (3,3) (8,0) := by
  exact checkMove (k:=1) big (7,2) (3,3) (8,0) (7,2) (9,3) [(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_746 big),True.intro⟩
theorem cornerNode100_1481 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (3,3) (7,0) := by
  exact checkMove (k:=2) big (7,3) (3,3) (7,0) (7,2) (3,3) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1480 big),True.intro⟩
theorem cornerNode100_1482 {n : ℕ} (big : 17<n) : Win n 1 (8,2) (5,1) (8,0) := by
  exact checkMove (k:=0) big (8,2) (5,1) (8,0) (8,2) (4,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1483 {n : ℕ} (big : 17<n) : Win n 2 (8,2) (3,3) (7,0) := by
  exact checkMove (k:=1) big (8,2) (3,3) (7,0) (8,2) (5,1) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1482 big),True.intro⟩
theorem cornerNode100_1484 {n : ℕ} (big : 17<n) : Win n 2 (8,2) (3,3) (9,0) := by
  exact checkMove (k:=1) big (8,2) (3,3) (9,0) (8,2) (10,3) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1427 big),True.intro⟩
theorem cornerNode100_1485 {n : ℕ} (big : 17<n) : Win n 3 (7,3) (3,3) (8,0) := by
  exact checkMove (k:=2) big (7,3) (3,3) (8,0) (8,2) (3,3) [(7,0),(9,0)]
    (by decide) (by decide) ⟨(cornerNode100_1483 big),⟨(cornerNode100_1484 big),True.intro⟩⟩
theorem cornerNode100_1486 {n : ℕ} (big : 17<n) : Win n 4 (7,3) (3,3) (8,1) := by
  exact checkMove (k:=3) big (7,3) (3,3) (8,1) (7,3) (9,9) [(7,0),(7,1),(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1327 big),⟨(cornerNode100_1328 big),⟨(liftBudget (cornerNode100_1329 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_1487 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (3,3) (7,1) := by
  exact checkMove (k:=4) big (7,4) (3,3) (7,1) (7,3) (3,3) [(6,1),(7,0),(8,0),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_1460 big),⟨(liftBudget (cornerNode100_1481 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_1485 big) (by decide : 3≤4)),⟨(cornerNode100_1486 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1488 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (3,3) (7,2) := by
  exact checkMove (k:=4) big (7,4) (3,3) (7,2) (7,4) (7,3) [(6,1),(8,1)]
    (by decide) (by decide) ⟨(cornerNode100_1439 big),⟨(cornerNode100_1445 big),True.intro⟩⟩
theorem cornerNode100_1489 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (3,3) (6,1) := by
  exact checkMove (k:=5) big (6,5) (3,3) (6,1) (7,4) (3,3) [(5,0),(5,2),(6,2),(7,0),(7,1),(7,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1454 big) (by decide : 4≤5)),⟨(cornerNode100_1461 big),⟨(cornerNode100_1474 big),⟨(cornerNode100_1479 big),⟨(cornerNode100_1487 big),⟨(cornerNode100_1488 big),True.intro⟩⟩⟩⟩⟩⟩
theorem cornerNode100_1490 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (3,3) (7,0) := by
  exact checkMove (k:=2) big (6,3) (3,3) (7,0) (7,2) (3,3) [(8,0)]
    (by decide) (by decide) ⟨(cornerNode100_1480 big),True.intro⟩
theorem cornerNode100_1491 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (8,8) (6,0) := by
  exact checkMove (k:=2) big (6,3) (8,8) (6,0) (6,3) (8,1) [(5,0)]
    (by decide) (by decide) ⟨(cornerNode100_685 big),True.intro⟩
theorem cornerNode100_1492 {n : ℕ} (big : 17<n) : Win n 3 (6,3) (8,8) (6,1) := by
  exact checkMove (k:=2) big (6,3) (8,8) (6,1) (6,3) (8,1) [(5,0),(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_685 big),⟨(cornerNode100_687 big),True.intro⟩⟩
theorem cornerNode100_1493 {n : ℕ} (big : 17<n) : Win n 1 (6,2) (8,8) (6,0) := by
  exact checkMove (k:=0) big (6,2) (8,8) (6,0) (6,2) (0,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1494 {n : ℕ} (big : 17<n) : Win n 2 (6,3) (8,8) (7,0) := by
  exact checkMove (k:=1) big (6,3) (8,8) (7,0) (6,2) (8,8) [(6,0)]
    (by decide) (by decide) ⟨(cornerNode100_1493 big),True.intro⟩
theorem cornerNode100_1495 {n : ℕ} (big : 17<n) : Win n 4 (6,3) (3,3) (7,1) := by
  exact checkMove (k:=3) big (6,3) (3,3) (7,1) (6,3) (8,8) [(6,0),(6,1),(7,0)]
    (by decide) (by decide) ⟨(cornerNode100_1491 big),⟨(cornerNode100_1492 big),⟨(liftBudget (cornerNode100_1494 big) (by decide : 2≤3)),True.intro⟩⟩⟩
theorem cornerNode100_1496 {n : ℕ} (big : 17<n) : Win n 5 (7,4) (3,3) (6,1) := by
  exact checkMove (k:=4) big (7,4) (3,3) (6,1) (6,3) (3,3) [(5,0),(7,0),(7,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_424 big) (by decide : 3≤4)),⟨(liftBudget (cornerNode100_1490 big) (by decide : 3≤4)),⟨(cornerNode100_1495 big),True.intro⟩⟩⟩
theorem cornerNode100_1497 {n : ℕ} (big : 17<n) : Win n 6 (6,5) (3,3) (6,2) := by
  exact checkMove (k:=5) big (6,5) (3,3) (6,2) (7,4) (3,3) [(5,2),(6,1),(7,1),(7,2)]
    (by decide) (by decide) ⟨(cornerNode100_1461 big),⟨(cornerNode100_1496 big),⟨(cornerNode100_1487 big),⟨(cornerNode100_1488 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1498 {n : ℕ} (big : 17<n) : Win n 7 (6,5) (1,3) (5,2) := by
  exact checkMove (k:=6) big (6,5) (1,3) (5,2) (6,5) (3,3) [(4,1),(6,1),(6,2)]
    (by decide) (by decide) ⟨(cornerNode100_1453 big),⟨(cornerNode100_1489 big),⟨(cornerNode100_1497 big),True.intro⟩⟩⟩
theorem cornerNode100_1499 {n : ℕ} (big : 17<n) : Win n 8 (7,6) (1,3) (4,2) := by
  exact checkMove (k:=7) big (7,6) (1,3) (4,2) (6,5) (1,3) [(3,2),(4,1),(5,1),(5,2)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1399 big) (by decide : 6≤7)),⟨(liftBudget (cornerNode100_622 big) (by decide : 6≤7)),⟨(cornerNode100_1448 big),⟨(cornerNode100_1498 big),True.intro⟩⟩⟩⟩
theorem cornerNode100_1500 {n : ℕ} (big : 17<n) : Win n 9 (7,6) (1,5) (3,2) := by
  exact checkMove (k:=8) big (7,6) (1,5) (3,2) (7,6) (1,3) [(2,1),(4,1),(4,2)]
    (by decide) (by decide) ⟨(cornerNode100_1400 big),⟨(cornerNode100_1422 big),⟨(cornerNode100_1499 big),True.intro⟩⟩⟩
theorem cornerNode100_1501 {n : ℕ} (big : 17<n) : Win n 4 (4,3) (1,5) (2,1) := by
  exact checkMove (k:=3) big (4,3) (1,5) (2,1) (4,3) (1,3) [(2,0),(3,0)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_583 big) (by decide : 2≤3)),⟨(cornerNode100_474 big),True.intro⟩⟩
theorem cornerNode100_1502 {n : ℕ} (big : 17<n) : Win n 1 (2,2) (0,3) (2,0) := by
  exact checkMove (k:=0) big (2,2) (0,3) (2,0) (2,2) (0,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1503 {n : ℕ} (big : 17<n) : Win n 2 (3,2) (0,3) (1,0) := by
  exact checkMove (k:=1) big (3,2) (0,3) (1,0) (2,2) (0,3) [(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1502 big),True.intro⟩
theorem cornerNode100_1504 {n : ℕ} (big : 17<n) : Win n 1 (3,2) (0,3) (2,0) := by
  exact checkMove (k:=0) big (3,2) (0,3) (2,0) (3,2) (0,0) []
    (by decide) (by decide) True.intro
theorem cornerNode100_1505 {n : ℕ} (big : 17<n) : Win n 3 (3,2) (0,4) (1,1) := by
  exact checkMove (k:=2) big (3,2) (0,4) (1,1) (3,2) (0,3) [(1,0),(2,0)]
    (by decide) (by decide) ⟨(cornerNode100_1503 big),⟨(liftBudget (cornerNode100_1504 big) (by decide : 1≤2)),True.intro⟩⟩
theorem cornerNode100_1506 {n : ℕ} (big : 17<n) : Win n 4 (4,3) (0,4) (1,2) := by
  exact checkMove (k:=3) big (4,3) (0,4) (1,2) (3,2) (0,4) [(1,1)]
    (by decide) (by decide) ⟨(cornerNode100_1505 big),True.intro⟩
theorem cornerNode100_1507 {n : ℕ} (big : 17<n) : Win n 5 (4,3) (1,5) (2,3) := by
  exact checkMove (k:=4) big (4,3) (1,5) (2,3) (4,3) (0,4) [(1,2)]
    (by decide) (by decide) ⟨(cornerNode100_1506 big),True.intro⟩
theorem cornerNode100_1508 {n : ℕ} (big : 17<n) : Win n 6 (5,4) (1,5) (2,2) := by
  exact checkMove (k:=5) big (5,4) (1,5) (2,2) (4,3) (1,5) [(2,1),(2,3),(3,1)]
    (by decide) (by decide) ⟨(liftBudget (cornerNode100_1501 big) (by decide : 4≤5)),⟨(cornerNode100_1507 big),⟨(liftBudget (cornerNode100_198 big) (by decide : 4≤5)),True.intro⟩⟩⟩

#print axioms cornerNode100_1508
end OMA.S_oeis_a225551.SolUpper100
