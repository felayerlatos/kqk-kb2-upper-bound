import U100Book4Part00
import U96Top

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper96
open EdgeBridge (After tr)
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

private theorem room4_0_0 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 17 (tr a (-1,6)) (tr a (-2,5)) (tr a (0,0)) := by
  exact checkedAfter91 (u:=(-1,6)) (t:=(-2,5)) (b:=(0,0)) (children:=[(-1,0),(-1,1),(0,1),(1,0),(1,1)]) room (by decide) ⟨(liftBudget (bookNode100_65 room) (by decide : 13≤17)),⟨(liftBudget (bookNode100_162 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_237 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_248 room) (by decide : 10≤17)),⟨(bookNode100_366 room),True.intro⟩⟩⟩⟩⟩
private theorem room4_0_1 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 17 (tr a (-1,6)) (tr a (-2,5)) (tr a (0,1)) := by
  exact checkedAfter91 (u:=(-1,6)) (t:=(-2,5)) (b:=(0,1)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1)]) room (by decide) ⟨(liftBudget (bookNode100_65 room) (by decide : 13≤17)),⟨(liftBudget (bookNode100_162 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_379 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_396 room) (by decide : 7≤17)),⟨(liftBudget (bookNode100_590 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_248 room) (by decide : 10≤17)),⟨(bookNode100_366 room),True.intro⟩⟩⟩⟩⟩⟩⟩
private theorem room4_0_2 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 17 (tr a (-1,6)) (tr a (-2,5)) (tr a (0,2)) := by
  exact checkedAfter91 (u:=(-1,6)) (t:=(-2,5)) (b:=(0,2)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(1,1),(1,3)]) room (by decide) ⟨(liftBudget (bookNode100_162 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_379 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_591 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_237 room) (by decide : 8≤17)),⟨(bookNode100_366 room),⟨(liftBudget (bookNode100_846 room) (by decide : 10≤17)),True.intro⟩⟩⟩⟩⟩⟩
private theorem room4_0_3 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 17 (tr a (-1,6)) (tr a (-2,5)) (tr a (0,3)) := by
  exact checkedAfter91 (u:=(-1,6)) (t:=(-2,5)) (b:=(0,3)) (children:=[(-1,2),(-1,3),(0,2),(0,4),(1,3),(1,4)]) room (by decide) ⟨(liftBudget (bookNode100_379 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_591 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_590 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_902 room) (by decide : 11≤17)),⟨(liftBudget (bookNode100_846 room) (by decide : 10≤17)),⟨(bookNode100_1107 room),True.intro⟩⟩⟩⟩⟩⟩
private theorem room4_0_4 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 17 (tr a (-1,6)) (tr a (-2,5)) (tr a (0,4)) := by
  exact checkedAfter91 (u:=(-1,6)) (t:=(-2,5)) (b:=(0,4)) (children:=[(-1,3),(1,3),(1,4)]) room (by decide) ⟨(liftBudget (bookNode100_591 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_846 room) (by decide : 10≤17)),⟨(bookNode100_1107 room),True.intro⟩⟩⟩
private theorem room4_1_0 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 17 (tr a (0,6)) (tr a (-2,5)) (tr a (0,0)) := by
  exact checkedAfter91 (u:=(0,6)) (t:=(-2,5)) (b:=(0,0)) (children:=[(-1,0),(-1,1),(0,1),(1,0),(1,1)]) room (by decide) ⟨(liftBudget (bookNode100_1109 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_1183 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_1245 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_1248 room) (by decide : 8≤17)),⟨(bookNode100_1282 room),True.intro⟩⟩⟩⟩⟩
private theorem room4_1_1 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 17 (tr a (0,6)) (tr a (-2,5)) (tr a (0,1)) := by
  exact checkedAfter91 (u:=(0,6)) (t:=(-2,5)) (b:=(0,1)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1)]) room (by decide) ⟨(liftBudget (bookNode100_1109 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_1183 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_1283 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_1284 room) (by decide : 6≤17)),⟨(liftBudget (bookNode100_1288 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_1248 room) (by decide : 8≤17)),⟨(bookNode100_1282 room),True.intro⟩⟩⟩⟩⟩⟩⟩
private theorem room4_1_2 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 17 (tr a (0,6)) (tr a (-2,5)) (tr a (0,2)) := by
  exact checkedAfter91 (u:=(0,6)) (t:=(-2,5)) (b:=(0,2)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(1,1),(1,3)]) room (by decide) ⟨(liftBudget (bookNode100_1183 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_1283 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_1289 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_1245 room) (by decide : 8≤17)),⟨(bookNode100_1282 room),⟨(liftBudget (bookNode100_1481 room) (by decide : 10≤17)),True.intro⟩⟩⟩⟩⟩⟩
private theorem room4_1_3 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 17 (tr a (0,6)) (tr a (-2,5)) (tr a (0,3)) := by
  exact checkedAfter91 (u:=(0,6)) (t:=(-2,5)) (b:=(0,3)) (children:=[(-1,2),(-1,3),(0,2),(0,4),(1,3),(1,4)]) room (by decide) ⟨(liftBudget (bookNode100_1283 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_1289 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_1288 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_1581 room) (by decide : 10≤17)),⟨(liftBudget (bookNode100_1481 room) (by decide : 10≤17)),⟨(liftBudget (bookNode100_1742 room) (by decide : 13≤17)),True.intro⟩⟩⟩⟩⟩⟩
private theorem room4_1_4 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 17 (tr a (0,6)) (tr a (-2,5)) (tr a (0,4)) := by
  exact checkedAfter91 (u:=(0,6)) (t:=(-2,5)) (b:=(0,4)) (children:=[(-1,3),(1,3),(1,4)]) room (by decide) ⟨(liftBudget (bookNode100_1289 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_1481 room) (by decide : 10≤17)),⟨(liftBudget (bookNode100_1742 room) (by decide : 13≤17)),True.intro⟩⟩⟩
private theorem room4_2_0 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 17 (tr a (1,6)) (tr a (-2,5)) (tr a (0,0)) := by
  exact checkedAfter91 (u:=(1,6)) (t:=(-2,5)) (b:=(0,0)) (children:=[(-1,0),(-1,1),(0,1),(1,0),(1,1)]) room (by decide) ⟨(liftBudget (bookNode100_1744 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_1780 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_1793 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_1804 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_1851 room) (by decide : 15≤17)),True.intro⟩⟩⟩⟩⟩
private theorem room4_2_1 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 17 (tr a (1,6)) (tr a (-2,5)) (tr a (0,1)) := by
  exact checkedAfter91 (u:=(1,6)) (t:=(-2,5)) (b:=(0,1)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1)]) room (by decide) ⟨(liftBudget (bookNode100_1744 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_1780 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_1866 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_1867 room) (by decide : 6≤17)),⟨(liftBudget (bookNode100_1943 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_1804 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_1851 room) (by decide : 15≤17)),True.intro⟩⟩⟩⟩⟩⟩⟩
private theorem room4_2_2 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 17 (tr a (1,6)) (tr a (-2,5)) (tr a (0,2)) := by
  exact checkedAfter91 (u:=(1,6)) (t:=(-2,5)) (b:=(0,2)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(1,1),(1,3)]) room (by decide) ⟨(liftBudget (bookNode100_1780 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_1866 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_1944 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_1793 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_1851 room) (by decide : 15≤17)),⟨(liftBudget (bookNode100_2068 room) (by decide : 9≤17)),True.intro⟩⟩⟩⟩⟩⟩
private theorem room4_2_3 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 17 (tr a (1,6)) (tr a (-2,5)) (tr a (0,3)) := by
  exact checkedAfter91 (u:=(1,6)) (t:=(-2,5)) (b:=(0,3)) (children:=[(-1,2),(-1,3),(0,2),(0,4),(1,3),(1,4)]) room (by decide) ⟨(liftBudget (bookNode100_1866 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_1944 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_1943 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_2119 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_2068 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_2120 room) (by decide : 9≤17)),True.intro⟩⟩⟩⟩⟩⟩
private theorem room4_2_4 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 17 (tr a (1,6)) (tr a (-2,5)) (tr a (0,4)) := by
  exact checkedAfter91 (u:=(1,6)) (t:=(-2,5)) (b:=(0,4)) (children:=[(-1,3),(1,3),(1,4)]) room (by decide) ⟨(liftBudget (bookNode100_1944 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_2068 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_2120 room) (by decide : 9≤17)),True.intro⟩⟩⟩
private theorem room4_3_0 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 17 (tr a (2,6)) (tr a (-2,5)) (tr a (0,0)) := by
  exact checkedAfter91 (u:=(2,6)) (t:=(-2,5)) (b:=(0,0)) (children:=[(-1,0),(-1,1),(0,1),(1,0),(1,1)]) room (by decide) ⟨(liftBudget (bookNode100_2124 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_2135 room) (by decide : 10≤17)),⟨(liftBudget (bookNode100_2142 room) (by decide : 11≤17)),⟨(liftBudget (bookNode100_2145 room) (by decide : 7≤17)),⟨(liftBudget (bookNode100_2207 room) (by decide : 11≤17)),True.intro⟩⟩⟩⟩⟩
private theorem room4_3_1 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 17 (tr a (2,6)) (tr a (-2,5)) (tr a (0,1)) := by
  exact checkedAfter91 (u:=(2,6)) (t:=(-2,5)) (b:=(0,1)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1)]) room (by decide) ⟨(liftBudget (bookNode100_2124 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_2135 room) (by decide : 10≤17)),⟨(liftBudget (bookNode100_2211 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_2212 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_2234 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_2145 room) (by decide : 7≤17)),⟨(liftBudget (bookNode100_2207 room) (by decide : 11≤17)),True.intro⟩⟩⟩⟩⟩⟩⟩
private theorem room4_3_2 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 17 (tr a (2,6)) (tr a (-2,5)) (tr a (0,2)) := by
  exact checkedAfter91 (u:=(2,6)) (t:=(-2,5)) (b:=(0,2)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(1,1),(1,3)]) room (by decide) ⟨(liftBudget (bookNode100_2135 room) (by decide : 10≤17)),⟨(liftBudget (bookNode100_2211 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_2237 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_2142 room) (by decide : 11≤17)),⟨(liftBudget (bookNode100_2207 room) (by decide : 11≤17)),⟨(liftBudget (bookNode100_2338 room) (by decide : 9≤17)),True.intro⟩⟩⟩⟩⟩⟩
private theorem room4_3_3 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 17 (tr a (2,6)) (tr a (-2,5)) (tr a (0,3)) := by
  exact checkedAfter91 (u:=(2,6)) (t:=(-2,5)) (b:=(0,3)) (children:=[(-1,2),(-1,3),(0,2),(0,4),(1,3),(1,4)]) room (by decide) ⟨(liftBudget (bookNode100_2211 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_2237 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_2234 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_2343 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_2338 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_2348 room) (by decide : 9≤17)),True.intro⟩⟩⟩⟩⟩⟩
private theorem room4_3_4 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 17 (tr a (2,6)) (tr a (-2,5)) (tr a (0,4)) := by
  exact checkedAfter91 (u:=(2,6)) (t:=(-2,5)) (b:=(0,4)) (children:=[(-1,3),(1,3),(1,4)]) room (by decide) ⟨(liftBudget (bookNode100_2237 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_2338 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_2348 room) (by decide : 9≤17)),True.intro⟩⟩⟩
private theorem room4_4_0 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 17 (tr a (3,6)) (tr a (-2,5)) (tr a (0,0)) := by
  exact checkedAfter91 (u:=(3,6)) (t:=(-2,5)) (b:=(0,0)) (children:=[(-1,0),(-1,1),(0,1),(1,0),(1,1)]) room (by decide) ⟨(liftBudget (bookNode100_2354 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_2370 room) (by decide : 11≤17)),⟨(liftBudget (bookNode100_2388 room) (by decide : 13≤17)),⟨(liftBudget (bookNode100_2391 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_2396 room) (by decide : 9≤17)),True.intro⟩⟩⟩⟩⟩
private theorem room4_4_1 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 17 (tr a (3,6)) (tr a (-2,5)) (tr a (0,1)) := by
  exact checkedAfter91 (u:=(3,6)) (t:=(-2,5)) (b:=(0,1)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1)]) room (by decide) ⟨(liftBudget (bookNode100_2354 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_2370 room) (by decide : 11≤17)),⟨(liftBudget (bookNode100_2403 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_2404 room) (by decide : 10≤17)),⟨(liftBudget (bookNode100_2427 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_2391 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_2396 room) (by decide : 9≤17)),True.intro⟩⟩⟩⟩⟩⟩⟩
private theorem room4_4_2 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 17 (tr a (3,6)) (tr a (-2,5)) (tr a (0,2)) := by
  exact checkedAfter91 (u:=(3,6)) (t:=(-2,5)) (b:=(0,2)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(1,1),(1,3)]) room (by decide) ⟨(liftBudget (bookNode100_2370 room) (by decide : 11≤17)),⟨(liftBudget (bookNode100_2403 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_2435 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_2388 room) (by decide : 13≤17)),⟨(liftBudget (bookNode100_2396 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_2446 room) (by decide : 9≤17)),True.intro⟩⟩⟩⟩⟩⟩
private theorem room4_4_3 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 17 (tr a (3,6)) (tr a (-2,5)) (tr a (0,3)) := by
  exact checkedAfter91 (u:=(3,6)) (t:=(-2,5)) (b:=(0,3)) (children:=[(-1,2),(-1,3),(0,2),(0,4),(1,3),(1,4)]) room (by decide) ⟨(liftBudget (bookNode100_2403 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_2435 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_2427 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_2447 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_2446 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_2453 room) (by decide : 9≤17)),True.intro⟩⟩⟩⟩⟩⟩
private theorem room4_4_4 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 17 (tr a (3,6)) (tr a (-2,5)) (tr a (0,4)) := by
  exact checkedAfter91 (u:=(3,6)) (t:=(-2,5)) (b:=(0,4)) (children:=[(-1,3),(1,3),(1,4)]) room (by decide) ⟨(liftBudget (bookNode100_2435 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_2446 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_2453 room) (by decide : 9≤17)),True.intro⟩⟩⟩
theorem westDock4_100 {n : ℕ} {a i y : ℤ} (room : Room91 n a ⟨-4,8,14⟩)
    (dx : -1≤i ∧ i≤3) (byy : 0≤y ∧ y≤4) : After n 17 (tr a (i,6)) (tr a (-2,5)) (tr a (0,y)) := by
  have xi : i=-1 ∨ i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  have yi : y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=4 := by omega
  rcases xi with rfl|rfl|rfl|rfl|rfl <;> rcases yi with rfl|rfl|rfl|rfl|rfl
  · exact room4_0_0 room
  · exact room4_0_1 room
  · exact room4_0_2 room
  · exact room4_0_3 room
  · exact room4_0_4 room
  · exact room4_1_0 room
  · exact room4_1_1 room
  · exact room4_1_2 room
  · exact room4_1_3 room
  · exact room4_1_4 room
  · exact room4_2_0 room
  · exact room4_2_1 room
  · exact room4_2_2 room
  · exact room4_2_3 room
  · exact room4_2_4 room
  · exact room4_3_0 room
  · exact room4_3_1 room
  · exact room4_3_2 room
  · exact room4_3_3 room
  · exact room4_3_4 room
  · exact room4_4_0 room
  · exact room4_4_1 room
  · exact room4_4_2 room
  · exact room4_4_3 room
  · exact room4_4_4 room

#print axioms westDock4_100
end OMA.S_oeis_a225551.SolUpper100
