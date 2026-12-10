import U104Foot1202
import U104Foot1300
import U104Foot1301
import U104Foot1302
import U104Foot1400
import U104Foot1401
import U94Finish
import U95Root
import U96Foot1200
import U96Zone

namespace OMA.S_oeis_a225551.SolUpper104
open SolUpper96 KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat104_3489 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,9⟩) :
    Win n 15 (tr a (-3,9)) (tr a (2,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(2,7)) (children:=[(-1,2),(-1,3),(0,2),(0,4),(1,2),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3074 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3082 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3083 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2578 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3084 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3085 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1137 fit),
    True.intro⟩

theorem seat104_3490 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,9⟩) :
    Win n 15 (tr a (-4,9)) (tr a (1,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-3,8)) (t:=(1,7)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3083 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3087 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_2578 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat104_3084 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat96_1137 fit),
    True.intro⟩

theorem seat104_3500 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (1,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(-2,6)) (children:=[(-1,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2463 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2476 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3160 fit),
    True.intro⟩

theorem seat104_3677 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,9⟩) :
    Win n 15 (tr a (-4,9)) (tr a (1,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-4,9)) (t:=(-2,6)) (children:=[(-1,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_2985 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3010 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3011 fit),
    True.intro⟩

theorem seat104_3692 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,10,9⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-6,3)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_875 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_1918 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,9,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3186 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat104_3187 fit),
    True.intro⟩

#print axioms seat104_3692

end OMA.S_oeis_a225551.SolUpper104
