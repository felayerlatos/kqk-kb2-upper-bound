import U93Table
import U94Feet0700

namespace OMA.S_oeis_a225551.SolUpper94
open KnightRun StraightTurn SolLower45 SolUpper91 SolUpper92 SolUpper93
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

theorem seat94_4 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 8 (tr a (-1,5)) (tr a (-5,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4968 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2764 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4969 fit),
    True.intro⟩

theorem seat94_5 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,8⟩) :
    Win n 8 (tr a (-1,5)) (tr a (-5,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_103 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_108 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1268 fit),
    True.intro⟩

theorem seat94_10 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,6⟩) :
    Win n 8 (tr a (-1,6)) (tr a (1,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(1,1)) (children:=[(-1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat94_9 fit),
    True.intro⟩

theorem seat94_14 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,8⟩) :
    Win n 8 (tr a (0,6)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_103 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat92_108 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1268 fit),
    True.intro⟩

theorem seat94_19 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,6⟩) :
    Win n 8 (tr a (0,6)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_201 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat92_200 fit),
    True.intro⟩

theorem seat94_31 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,5⟩) :
    Win n 8 (tr a (0,5)) (tr a (2,0)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(1,1)) (children:=[(-1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat94_9 fit),
    True.intro⟩

theorem seat94_42 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,5⟩) :
    Win n 8 (tr a (-1,5)) (tr a (-4,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4968 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2764 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4969 fit),
    True.intro⟩

theorem seat94_43 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,5⟩) :
    Win n 8 (tr a (-1,5)) (tr a (-4,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(1,1)) (children:=[(-1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_196 fit),
    True.intro⟩

#print axioms seat94_43

end OMA.S_oeis_a225551.SolUpper94
