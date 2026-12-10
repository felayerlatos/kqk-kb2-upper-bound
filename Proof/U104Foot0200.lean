import U91HighGraph00
import U91HighGraph01
import U94Finish
import U95Root
import U96Zone

namespace OMA.S_oeis_a225551.SolUpper104
open SolUpper96 KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat104_1396 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,6⟩) :
    Win n 2 (tr a (0,3)) (tr a (3,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(3,6)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_169 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_170 fit),
    True.intro⟩

theorem seat104_1376 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,6⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-3,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(-3,6)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_170 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_169 fit),
    True.intro⟩

theorem seat104_1379 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,6⟩) :
    Win n 2 (tr a (-1,2)) (tr a (1,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_3 fit),
    True.intro⟩

#print axioms seat104_1379

end OMA.S_oeis_a225551.SolUpper104
