import U104Foot0700
import U104Foot0701
import U104Foot0702
import U104Foot0800
import U104Foot0801
import U104Foot0900
import U104Foot0901
import U104Foot0902
import U91Graph19
import U92Plan03
import U93Rows0701
import U93Rows0800
import U93Rows0801
import U93Rows0900
import U93Rows0901
import U93Rows0902
import U94Finish
import U95Root
import U96Foot0800
import U96Foot0801
import U96Foot0900
import U96Foot0901
import U96Foot0902
import U96Zone

namespace OMA.S_oeis_a225551.SolUpper104
open SolUpper96 KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat104_397 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,7⟩) :
    Win n 10 (tr a (-1,7)) (tr a (-5,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(-5,5)) (children:=[(-1,0),(-1,2),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_398 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_556 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_596 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_413 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_415 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_436 fit),
    True.intro⟩

theorem seat104_821 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 10 (tr a (-2,7)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(2,5)) (children:=[(-1,0),(-1,1),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_822 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_823 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_830 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_765 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_848 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_864 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_780 fit),
    True.intro⟩

theorem seat104_868 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 10 (tr a (-3,7)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(1,5)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_830 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_869 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_765 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_848 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_780 fit),
    True.intro⟩

theorem seat104_970 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 10 (tr a (-2,7)) (tr a (3,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(3,5)) (children:=[(-1,0),(-1,2),(0,0),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_971 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_974 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_975 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_976 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_977 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_932 fit),
    True.intro⟩

theorem seat104_989 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 10 (tr a (-3,7)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(2,5)) (children:=[(-1,0),(-1,1),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_975 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_990 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_976 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_932 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_991 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_994 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_929 fit),
    True.intro⟩

theorem seat104_1038 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 10 (tr a (-4,7)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-5,6)) (t:=(1,5)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_976 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_977 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_932 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_991 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_929 fit),
    True.intro⟩

theorem seat104_1261 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,7⟩) :
    Win n 10 (tr a (-2,7)) (tr a (4,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(4,6)) (children:=[(-1,0),(-1,2),(0,0),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1262 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1264 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1265 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1267 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1268 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1269 fit),
    True.intro⟩

theorem seat104_1270 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 10 (tr a (-2,7)) (tr a (4,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_794 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_798 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1146 fit),
    True.intro⟩

theorem seat104_1271 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 10 (tr a (-3,7)) (tr a (3,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(3,6)) (children:=[(-1,0),(-1,1),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1265 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1272 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1267 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1269 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1273 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1274 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1275 fit),
    True.intro⟩

theorem seat104_1276 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 10 (tr a (-4,7)) (tr a (2,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-5,6)) (t:=(2,6)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1267 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1268 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1269 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1273 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1275 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1277 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1278 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1279 fit),
    True.intro⟩

theorem seat104_1294 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 10 (tr a (-2,7)) (tr a (3,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(3,6)) (children:=[(-1,0),(-1,1),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1295 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1296 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1298 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1299 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1300 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1301 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1144 fit),
    True.intro⟩

theorem seat104_1303 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 10 (tr a (-2,7)) (tr a (3,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1304 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1319 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1056 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1323 fit),
    True.intro⟩

theorem seat104_1324 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 10 (tr a (-3,7)) (tr a (2,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(2,6)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1298 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1325 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1299 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1300 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1144 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1326 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1327 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1146 fit),
    True.intro⟩

theorem seat104_1330 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 10 (tr a (-4,7)) (tr a (1,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-5,6)) (t:=(1,6)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1300 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1301 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1144 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1326 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1146 fit),
    True.intro⟩

theorem seat104_1331 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 10 (tr a (-4,7)) (tr a (1,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(1,6)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1332 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1333 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_307 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1335 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_310 fit),
    True.intro⟩

theorem seat104_1352 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 10 (tr a (-3,7)) (tr a (2,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1056 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1076 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1168 fit),
    True.intro⟩

theorem seat104_1365 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 10 (tr a (-1,6)) (tr a (5,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(1,2)) (children:=[(-1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1366 fit),
    True.intro⟩

theorem seat104_1757 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 10 (tr a (-2,6)) (tr a (-5,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(-5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_209 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_225 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_598 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_805 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_806 fit),
    True.intro⟩

theorem seat104_1777 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,6⟩) :
    Win n 10 (tr a (-3,6)) (tr a (-4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(-5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_477 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_281 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_838 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_559 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_573 fit),
    True.intro⟩

theorem seat104_1842 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,7⟩) :
    Win n 10 (tr a (-2,7)) (tr a (-4,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_638 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1632 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_656 fit),
    True.intro⟩

theorem seat104_1158 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,7⟩) :
    Win n 10 (tr a (-5,7)) (tr a (-6,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_947 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1394 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_952 fit),
    True.intro⟩

theorem seat104_1159 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 10 (tr a (-5,7)) (tr a (-6,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_954 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_955 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_956 fit),
    True.intro⟩

theorem seat104_1859 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,6,6⟩) :
    Win n 10 (tr a (-1,6)) (tr a (-5,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(-5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_527 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_683 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_599 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_603 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_609 fit),
    True.intro⟩

theorem seat104_1860 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,6⟩) :
    Win n 10 (tr a (-1,6)) (tr a (-5,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(1,2)) (children:=[(-1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1366 fit),
    True.intro⟩

theorem seat104_1867 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,6⟩) :
    Win n 10 (tr a (-1,6)) (tr a (3,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(1,2)) (children:=[(-1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1366 fit),
    True.intro⟩

theorem seat104_1871 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 10 (tr a (0,6)) (tr a (5,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(0,5)) (t:=(5,2)) (children:=[(-1,3),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_1872 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_1873 fit),
    True.intro⟩

theorem seat104_1874 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,6⟩) :
    Win n 10 (tr a (-1,6)) (tr a (-6,2)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(-4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1031 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1902 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_209 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_598 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_599 fit),
    True.intro⟩

theorem seat104_1875 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,6⟩) :
    Win n 10 (tr a (-1,6)) (tr a (-6,2)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-1,6)) (t:=(1,2)) (children:=[(-1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1366 fit),
    True.intro⟩

theorem seat104_1924 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 10 (tr a (-2,7)) (tr a (2,0)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(2,0)) (children:=[(-1,1),(-1,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1925 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1936 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_2005 fit),
    True.intro⟩

theorem seat104_1945 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 10 (tr a (-5,7)) (tr a (-2,0)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-5,6)) (t:=(-2,0)) (children:=[(-1,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1946 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1947 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1948 fit),
    True.intro⟩

theorem seat104_1949 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 10 (tr a (-5,7)) (tr a (-2,0)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_954 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_955 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_956 fit),
    True.intro⟩

theorem seat104_1952 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,7⟩) :
    Win n 10 (tr a (-3,7)) (tr a (5,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(5,4)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1953 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1954 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1964 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1965 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1966 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1967 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1968 fit),
    True.intro⟩

theorem seat104_1969 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,7⟩) :
    Win n 10 (tr a (-3,7)) (tr a (5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(5,4)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1954 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1964 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1970 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1971 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1977 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1967 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1968 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1978 fit),
    True.intro⟩

theorem seat104_1979 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 10 (tr a (-3,7)) (tr a (5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1964 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1970 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1966 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1968 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1978 fit),
    True.intro⟩

theorem seat104_1980 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 10 (tr a (-4,7)) (tr a (4,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-5,6)) (t:=(4,4)) (children:=[(-1,0),(-1,1),(-1,2),(0,2),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1965 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1971 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1966 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1968 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1981 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1982 fit),
    True.intro⟩

theorem seat104_1983 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 10 (tr a (-4,7)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1779 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1780 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1781 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1791 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1821 fit),
    True.intro⟩

theorem seat104_1984 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 10 (tr a (-5,7)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1225 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1229 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1897 fit),
    True.intro⟩

theorem seat104_1985 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,7⟩) :
    Win n 10 (tr a (-5,7)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-5,6)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1781 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1986 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1791 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2016 fit),
    True.intro⟩

theorem seat104_2028 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,7⟩) :
    Win n 10 (tr a (-4,7)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2029 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2031 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1225 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2032 fit),
    True.intro⟩

theorem seat104_2036 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 10 (tr a (-5,8)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_954 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_955 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_956 fit),
    True.intro⟩

theorem seat104_2045 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,7⟩) :
    Win n 10 (tr a (-1,7)) (tr a (5,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(5,4)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2046 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2047 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2052 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1421 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1707 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2053 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1429 fit),
    True.intro⟩

theorem seat104_2054 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,7⟩) :
    Win n 10 (tr a (-1,7)) (tr a (5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(5,4)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2047 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2052 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2055 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1422 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1708 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2053 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1429 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2056 fit),
    True.intro⟩

theorem seat104_2057 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,7⟩) :
    Win n 10 (tr a (-1,7)) (tr a (5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(0,6)) (t:=(5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2058 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3499 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2060 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_796 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_767 fit),
    True.intro⟩

theorem seat104_2070 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 10 (tr a (-3,8)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_879 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_880 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_881 fit),
    True.intro⟩

theorem seat104_2075 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,7⟩) :
    Win n 10 (tr a (-1,7)) (tr a (5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(0,6)) (t:=(5,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1850 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1782 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2078 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2079 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2080 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1235 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1236 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1247 fit),
    True.intro⟩

theorem seat104_2081 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,7,7⟩) :
    Win n 10 (tr a (-1,7)) (tr a (5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1355 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_881 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_882 fit),
    True.intro⟩

theorem seat104_2083 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,7⟩) :
    Win n 10 (tr a (-1,7)) (tr a (6,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1724 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1581 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1730 fit),
    True.intro⟩

theorem seat104_2084 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,7⟩) :
    Win n 10 (tr a (-1,7)) (tr a (6,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-1,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_516 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_539 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_541 fit),
    True.intro⟩

theorem seat104_2098 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,7⟩) :
    Win n 10 (tr a (-3,7)) (tr a (5,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1685 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1687 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1162 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1688 fit),
    True.intro⟩

theorem seat104_2105 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 10 (tr a (-4,7)) (tr a (4,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-4,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1162 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1168 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1280 fit),
    True.intro⟩

theorem seat104_2108 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 10 (tr a (-3,6)) (tr a (5,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(5,5)) (children:=[(-1,3),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_2109 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat104_2110 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_59 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_60 fit),
    True.intro⟩

theorem seat104_2103 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,6⟩) :
    Win n 10 (tr a (-4,6)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1429 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2056 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1710 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_2114 fit),
    True.intro⟩

theorem seat104_2131 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 10 (tr a (-2,7)) (tr a (5,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-3,6)) (t:=(5,4)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2132 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2086 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2094 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1666 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1779 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2096 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1781 fit),
    True.intro⟩

theorem seat104_2134 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 10 (tr a (-4,8)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_954 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_955 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_956 fit),
    True.intro⟩

theorem seat104_2190 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 10 (tr a (0,7)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(0,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_453 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1838 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1056 fit),
    True.intro⟩

theorem seat104_2466 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,8⟩) :
    Win n 10 (tr a (-1,8)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-2,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_613 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1032 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2467 fit),
    True.intro⟩

theorem seat104_3388 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,7⟩) :
    Win n 10 (tr a (0,7)) (tr a (5,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(1,6)) (t:=(5,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1866 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1867 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_3391 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1589 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1321 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_3393 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1330 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2312 fit),
    True.intro⟩

theorem seat104_3394 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,7⟩) :
    Win n 10 (tr a (0,7)) (tr a (5,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(1,6)) (t:=(5,3)) (children:=[(-1,1),(-1,2),(0,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1867 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_3391 fit),
    link91 (d:=0) (m:=true) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1320 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1330 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2312 fit),
    True.intro⟩

theorem seat104_2794 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 10 (tr a (0,7)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(1,6)) (t:=(4,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_598 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_599 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_209 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_1031 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1902 fit),
    True.intro⟩

theorem seat104_2529 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 10 (tr a (-3,7)) (tr a (4,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1056 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1076 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1168 fit),
    True.intro⟩

theorem seat104_2530 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 10 (tr a (-5,7)) (tr a (2,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1225 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1229 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1897 fit),
    True.intro⟩

theorem seat104_2848 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,6⟩) :
    Win n 10 (tr a (-5,6)) (tr a (-4,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-5,6)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_977 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_932 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_994 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_342 fit),
    True.intro⟩

theorem seat104_2819 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 10 (tr a (-3,7)) (tr a (2,0)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(2,0)) (children:=[(-1,1),(-1,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2818 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2806 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2820 fit),
    True.intro⟩

theorem seat104_2853 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,7⟩) :
    Win n 10 (tr a (-3,7)) (tr a (2,0)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-3,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_670 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_671 fit),
    True.intro⟩

theorem seat104_2859 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,7⟩) :
    Win n 10 (tr a (-4,7)) (tr a (5,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-5,6)) (t:=(5,4)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2860 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2861 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2867 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2868 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2869 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2870 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2871 fit),
    True.intro⟩

theorem seat104_2658 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,7⟩) :
    Win n 10 (tr a (-4,7)) (tr a (5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(5,4)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1954 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1964 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1970 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1971 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1977 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1967 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1968 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1978 fit),
    True.intro⟩

theorem seat104_2659 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 10 (tr a (-4,7)) (tr a (5,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-4,6)) (t:=(5,4)) (children:=[(-1,2),(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1964 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1970 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1966 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1968 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1978 fit),
    True.intro⟩

theorem seat104_2872 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 10 (tr a (-5,7)) (tr a (4,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=9) (u:=(-5,6)) (t:=(4,4)) (children:=[(-1,0),(-1,1),(-1,2),(0,2),(1,0),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1965 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1971 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1966 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1968 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1981 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1982 fit),
    True.intro⟩

theorem seat104_2873 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 10 (tr a (-5,7)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_954 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_955 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_956 fit),
    True.intro⟩

theorem seat104_2665 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,7⟩) :
    Win n 10 (tr a (-6,7)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-6,7)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1700 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1701 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_1704 fit),
    True.intro⟩

theorem seat104_2666 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,7⟩) :
    Win n 10 (tr a (-6,7)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(-5,6)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1781 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_1986 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat96_1791 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat104_2016 fit),
    True.intro⟩

theorem seat104_2660 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,7⟩) :
    Win n 10 (tr a (-5,7)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=9) (u:=(-5,7)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2661 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2662 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2663 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat104_2664 fit),
    True.intro⟩

#print axioms seat104_2660

end OMA.S_oeis_a225551.SolUpper104
