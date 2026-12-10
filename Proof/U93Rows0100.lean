import U92Receivers

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_105 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,7⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat93_108 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,9⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat93_111 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,8⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat93_130 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,5⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat93_178 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,8⟩) :
    Win n 1 (tr a (-1,2)) (tr a (2,8)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat93_212 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,6⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat93_326 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,10⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat93_713 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,11⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat93_1102 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,12⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,12)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat93_1470 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,9⟩) :
    Win n 1 (tr a (-1,2)) (tr a (2,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat93_1530 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,2,9⟩) :
    Win n 1 (tr a (-1,2)) (tr a (-7,9)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat93_1732 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,13⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,13)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat93_2844 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,10⟩) :
    Win n 1 (tr a (-1,2)) (tr a (2,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat93_2946 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,10⟩) :
    Win n 1 (tr a (-1,2)) (tr a (-8,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat93_4851 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,11⟩) :
    Win n 1 (tr a (-1,2)) (tr a (2,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat93_4981 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,11⟩) :
    Win n 1 (tr a (-1,2)) (tr a (-9,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat93_5243 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,15⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,15)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat93_5248 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,2,14⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,14)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat93_5355 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,10,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (10,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat93_5356 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,1,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (-12,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

#print axioms seat93_5356

end OMA.S_oeis_a225551.SolUpper93
