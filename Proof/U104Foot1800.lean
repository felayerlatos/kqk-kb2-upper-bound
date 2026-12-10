import U104Foot1600
import U104Foot1700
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

theorem seat104_3781 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,10,10⟩) :
    Win n 18 (tr a (-1,10)) (tr a (-2,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=17) (u:=(-1,10)) (t:=(-2,3)) (children:=[(-1,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,10,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3782 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3802 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3810 fit),
    True.intro⟩

theorem seat104_3693 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,11,10⟩) :
    Win n 18 (tr a (0,10)) (tr a (1,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=17) (u:=(0,10)) (t:=(-5,3)) (children:=[(-1,4),(-1,5),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3694 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3766 fit),
    link91 (d:=0) (m:=true) (c:=⟨-10,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3767 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3769 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,10,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3777 fit),
    True.intro⟩

theorem seat104_3377 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,10⟩) :
    Win n 18 (tr a (-1,10)) (tr a (-5,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=17) (u:=(-1,10)) (t:=(-5,3)) (children:=[(-1,4),(-1,5),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,10,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3293 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3300 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,10,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3318 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3323 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3360 fit),
    True.intro⟩

theorem seat104_3292 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,10,10⟩) :
    Win n 18 (tr a (-1,10)) (tr a (1,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=17) (u:=(-1,10)) (t:=(-5,3)) (children:=[(-1,4),(-1,5),(0,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,10,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3293 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3300 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,10,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3318 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3323 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3360 fit),
    True.intro⟩

#print axioms seat104_3292

end OMA.S_oeis_a225551.SolUpper104
