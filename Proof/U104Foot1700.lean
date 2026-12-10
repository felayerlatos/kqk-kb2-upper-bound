import U104Foot1400
import U104Foot1401
import U104Foot1500
import U104Foot1600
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

theorem seat104_0 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,11,10⟩) :
    Win n 17 (tr a (0,10)) (tr a (1,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=16) (u:=(1,9)) (t:=(1,8)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1443 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1560 fit),
    link91 (d:=0) (m:=true) (c:=⟨-11,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1718 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2179 fit),
    True.intro⟩

theorem seat104_3608 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,10⟩) :
    Win n 17 (tr a (-1,10)) (tr a (-2,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(-2,8)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(0,5),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1718 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2418 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2179 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1560 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3609 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3616 fit),
    True.intro⟩

theorem seat104_3810 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,10⟩) :
    Win n 17 (tr a (-2,10)) (tr a (-3,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(-2,10)) (t:=(-3,6)) (children:=[(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3361 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3321 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3362 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3365 fit),
    True.intro⟩

theorem seat104_3767 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,10⟩) :
    Win n 17 (tr a (0,10)) (tr a (5,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(0,10)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3118 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3768 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3170 fit),
    True.intro⟩

theorem seat104_3769 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,10⟩) :
    Win n 17 (tr a (-1,10)) (tr a (-6,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(2,3)) (children:=[(-1,4),(-1,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3770 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3775 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3776 fit),
    True.intro⟩

theorem seat104_3777 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,10⟩) :
    Win n 17 (tr a (-1,10)) (tr a (-6,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(-3,6)) (children:=[(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3778 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3118 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3779 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3780 fit),
    True.intro⟩

theorem seat104_3178 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,10,10⟩) :
    Win n 17 (tr a (0,10)) (tr a (2,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=16) (u:=(-1,9)) (t:=(2,8)) (children:=[(-1,3),(-1,4),(0,3),(0,5),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2595 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3179 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2580 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2589 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3180 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3194 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3195 fit),
    True.intro⟩

theorem seat104_3369 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,9,10⟩) :
    Win n 17 (tr a (-1,10)) (tr a (1,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(1,8)) (children:=[(-1,3),(-1,4),(-1,5),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2580 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2588 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2589 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3180 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3195 fit),
    True.intro⟩

theorem seat104_2749 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,10,10⟩) :
    Win n 17 (tr a (-1,10)) (tr a (-4,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=16) (u:=(-2,9)) (t:=(-4,7)) (children:=[(-1,3),(-1,5),(0,5),(1,3),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2750 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2825 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2826 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2835 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3015 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3019 fit),
    True.intro⟩

theorem seat104_3318 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,10,10⟩) :
    Win n 17 (tr a (-1,10)) (tr a (-5,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(-1,10)) (t:=(-2,6)) (children:=[(-1,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3319 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3321 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3322 fit),
    True.intro⟩

theorem seat104_3323 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,10⟩) :
    Win n 17 (tr a (-2,10)) (tr a (-6,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=16) (u:=(-2,10)) (t:=(2,3)) (children:=[(-1,4),(-1,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3324 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3358 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3359 fit),
    True.intro⟩

theorem seat104_3360 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,10⟩) :
    Win n 17 (tr a (-2,10)) (tr a (-6,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=16) (u:=(-2,10)) (t:=(-3,6)) (children:=[(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3361 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,9,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3321 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3362 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3365 fit),
    True.intro⟩

theorem seat104_3253 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,10⟩) :
    Win n 17 (tr a (0,10)) (tr a (2,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=16) (u:=(0,10)) (t:=(2,3)) (children:=[(-1,4),(-1,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3254 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,10,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3261 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat104_3288 fit),
    True.intro⟩

theorem seat104_3465 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,10,10⟩) :
    Win n 17 (tr a (0,10)) (tr a (4,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=16) (u:=(1,9)) (t:=(4,7)) (children:=[(-1,3),(-1,4),(-1,5),(0,5),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3466 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3467 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-11,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3468 fit),
    link91 (d:=0) (m:=true) (c:=⟨-10,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3469 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3470 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3471 fit),
    True.intro⟩

#print axioms seat104_3465

end OMA.S_oeis_a225551.SolUpper104
