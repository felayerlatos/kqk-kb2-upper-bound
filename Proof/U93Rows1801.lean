import U92Receivers
import U93Rows1400
import U93Rows1402
import U93Rows1500
import U93Rows1501
import U93Rows1502
import U93Rows1600
import U93Rows1601
import U93Rows1602
import U93Rows1700
import U93Rows1701

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_5142 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,13⟩) :
    Win n 18 (tr a (-2,11)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-2,11)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5110 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5111 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5141 fit),
    True.intro⟩

theorem seat93_5143 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,11,13⟩) :
    Win n 18 (tr a (-2,11)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-1,10)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4830 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4831 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4836 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4841 fit),
    True.intro⟩

theorem seat93_5179 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 18 (tr a (-4,11)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-4,11)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5173 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5174 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5178 fit),
    True.intro⟩

theorem seat93_5183 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,9,13⟩) :
    Win n 18 (tr a (-5,11)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-4,10)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4679 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4680 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4772 fit),
    True.intro⟩

theorem seat93_5194 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,13⟩) :
    Win n 18 (tr a (-1,11)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-1,11)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5188 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5189 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5193 fit),
    True.intro⟩

theorem seat93_5195 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,11,13⟩) :
    Win n 18 (tr a (-1,11)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-1,10)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4830 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4831 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4836 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4841 fit),
    True.intro⟩

theorem seat93_5200 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,13⟩) :
    Win n 18 (tr a (-3,11)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-3,11)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5196 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5197 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5199 fit),
    True.intro⟩

theorem seat93_5206 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,8,13⟩) :
    Win n 18 (tr a (-4,11)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,10)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5203 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_5204 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5205 fit),
    True.intro⟩

theorem seat93_5211 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,10,13⟩) :
    Win n 18 (tr a (-4,11)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-4,11)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5173 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5174 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5178 fit),
    True.intro⟩

theorem seat93_5212 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,13⟩) :
    Win n 18 (tr a (-4,11)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,10)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3115 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3118 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3147 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3148 fit),
    True.intro⟩

theorem seat93_5347 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,8,15⟩) :
    Win n 18 (tr a (-6,11)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-5,10)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5213 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3148 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5346 fit),
    True.intro⟩

theorem seat93_5349 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,13⟩) :
    Win n 18 (tr a (-3,10)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,10)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3115 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3118 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3147 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3148 fit),
    True.intro⟩

theorem seat93_5507 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,8,15⟩) :
    Win n 18 (tr a (-5,11)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=17) (u:=(-5,11)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5487 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5491 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5506 fit),
    True.intro⟩

theorem seat93_5573 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,9,13⟩) :
    Win n 18 (tr a (-5,11)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-5,11)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5541 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5542 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5572 fit),
    True.intro⟩

theorem seat93_5581 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,9,13⟩) :
    Win n 18 (tr a (-5,11)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-5,11)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5541 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5542 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5572 fit),
    True.intro⟩

theorem seat93_5582 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 18 (tr a (-5,11)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-4,10)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3177 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3178 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3247 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3248 fit),
    True.intro⟩

theorem seat93_5648 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,7,15⟩) :
    Win n 18 (tr a (-7,11)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-6,10)) (t:=(1,9)) (children:=[(-1,6),(-1,8),(0,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5583 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3248 fit),
    link91 (d:=0) (m:=false) (c:=⟨-16,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5647 fit),
    True.intro⟩

theorem seat93_5745 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,8,15⟩) :
    Win n 18 (tr a (-7,11)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=17) (u:=(-7,11)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5713 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5714 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5744 fit),
    True.intro⟩

theorem seat93_5749 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,8,15⟩) :
    Win n 18 (tr a (-7,11)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-6,10)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5746 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5747 fit),
    link91 (d:=0) (m:=false) (c:=⟨-15,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3467 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5748 fit),
    True.intro⟩

theorem seat93_5944 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-17,6,15⟩) :
    Win n 18 (tr a (-9,11)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=17) (u:=(-9,11)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5837 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-16,7,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5843 fit),
    link91 (d:=1) (m:=false) (c:=⟨-16,5,15⟩) g (by decide) (by decide) (fun _ fit=>seat93_5943 fit),
    True.intro⟩

theorem seat93_5968 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,11,13⟩) :
    Win n 18 (tr a (-1,11)) (tr a (1,11)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-1,10)) (t:=(1,11)) (children:=[(-1,7),(-1,8),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4995 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5007 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_5002 fit),
    True.intro⟩

theorem seat93_6036 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,11,13⟩) :
    Win n 18 (tr a (-1,11)) (tr a (4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-1,10)) (t:=(4,9)) (children:=[(-1,6),(-1,7),(-1,8),(0,6),(0,8),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6031 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6032 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6033 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6034 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6035 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3164 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3166 fit),
    True.intro⟩

theorem seat93_6038 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,11,13⟩) :
    Win n 18 (tr a (-1,11)) (tr a (4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-1,10)) (t:=(4,9)) (children:=[(-1,7),(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6032 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6033 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6037 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3164 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3166 fit),
    True.intro⟩

theorem seat93_6041 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,13⟩) :
    Win n 18 (tr a (-3,11)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,10)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4836 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6039 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6040 fit),
    True.intro⟩

theorem seat93_6043 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,9,13⟩) :
    Win n 18 (tr a (-1,10)) (tr a (5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-1,10)) (t:=(1,6)) (children:=[(-1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5004 fit),
    True.intro⟩

theorem seat93_6050 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,11,13⟩) :
    Win n 18 (tr a (-2,11)) (tr a (4,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-1,10)) (t:=(4,9)) (children:=[(-1,6),(-1,7),(-1,8),(0,6),(0,8),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,11,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6031 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6032 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6033 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6034 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6035 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3164 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3166 fit),
    True.intro⟩

theorem seat93_6051 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,11,13⟩) :
    Win n 18 (tr a (-2,11)) (tr a (4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-1,10)) (t:=(4,9)) (children:=[(-1,7),(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,12,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6032 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,10,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6033 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6037 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3164 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3166 fit),
    True.intro⟩

theorem seat93_6052 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,10,13⟩) :
    Win n 18 (tr a (-3,11)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-3,11)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5196 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5197 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5199 fit),
    True.intro⟩

theorem seat93_6053 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,8,13⟩) :
    Win n 18 (tr a (-4,11)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,10)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3164 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3166 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3170 fit),
    True.intro⟩

theorem seat93_6057 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,9,13⟩) :
    Win n 18 (tr a (-3,11)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,10)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,10,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_6037 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6035 fit),
    link91 (d:=0) (m:=false) (c:=⟨-13,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3164 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6056 fit),
    True.intro⟩

theorem seat93_6058 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,9,13⟩) :
    Win n 18 (tr a (-5,11)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-5,11)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5541 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5542 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_5572 fit),
    True.intro⟩

theorem seat93_6088 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,11⟩) :
    Win n 18 (tr a (-2,8)) (tr a (4,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,8)) (t:=(3,10)) (children:=[(0,8),(1,9)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_664 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_529 fit),
    True.intro⟩

theorem seat93_6090 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,11⟩) :
    Win n 18 (tr a (-3,8)) (tr a (3,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_935 fit),
    True.intro⟩

theorem seat93_6093 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,11⟩) :
    Win n 18 (tr a (-5,7)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-5,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3729 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3730 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3773 fit),
    True.intro⟩

theorem seat93_6097 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,8,11⟩) :
    Win n 18 (tr a (-5,7)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-5,7)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3729 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3730 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3773 fit),
    True.intro⟩

theorem seat93_6151 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,11⟩) :
    Win n 18 (tr a (-7,7)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-7,7)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6098 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6099 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6150 fit),
    True.intro⟩

theorem seat93_6157 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,7,11⟩) :
    Win n 18 (tr a (-7,7)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-7,7)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6098 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6099 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6150 fit),
    True.intro⟩

theorem seat93_6253 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,6,11⟩) :
    Win n 18 (tr a (-9,7)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=17) (u:=(-9,7)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6158 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6159 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6252 fit),
    True.intro⟩

theorem seat93_6273 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 18 (tr a (-2,9)) (tr a (6,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,9)) (t:=(1,11)) (children:=[(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1562 fit),
    True.intro⟩

theorem seat93_6278 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,12⟩) :
    Win n 18 (tr a (-3,9)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,9)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3117 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6276 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1653 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6277 fit),
    True.intro⟩

theorem seat93_6284 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,10⟩) :
    Win n 18 (tr a (-4,8)) (tr a (2,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_935 fit),
    True.intro⟩

theorem seat93_6295 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,10⟩) :
    Win n 18 (tr a (-4,6)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-4,6)) (t:=(3,9)) (children:=[(-1,7),(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3797 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_433 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3798 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3799 fit),
    True.intro⟩

theorem seat93_6297 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,10⟩) :
    Win n 18 (tr a (-5,6)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-5,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3798 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4266 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4284 fit),
    True.intro⟩

theorem seat93_6300 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,9⟩) :
    Win n 18 (tr a (-7,5)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-7,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3801 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3802 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3891 fit),
    True.intro⟩

theorem seat93_6305 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,9⟩) :
    Win n 18 (tr a (-9,5)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=17) (u:=(-9,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3896 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3897 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4019 fit),
    True.intro⟩

theorem seat93_6486 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,5,9⟩) :
    Win n 18 (tr a (-11,5)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=17) (u:=(-11,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6330 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6423 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6485 fit),
    True.intro⟩

theorem seat93_6493 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,9⟩) :
    Win n 18 (tr a (-9,5)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=17) (u:=(-9,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3896 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3897 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4019 fit),
    True.intro⟩

theorem seat93_6498 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,5,9⟩) :
    Win n 18 (tr a (-11,5)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=17) (u:=(-11,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6330 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6423 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6485 fit),
    True.intro⟩

theorem seat93_6602 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,4,9⟩) :
    Win n 18 (tr a (-13,5)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=17) (u:=(-13,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6499 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6500 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_6601 fit),
    True.intro⟩

theorem seat93_6620 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,11⟩) :
    Win n 18 (tr a (-2,5)) (tr a (5,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,6)) (t:=(5,9)) (children:=[(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6619 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_139 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3797 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_433 fit),
    True.intro⟩

theorem seat93_6627 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,10⟩) :
    Win n 18 (tr a (-3,8)) (tr a (-8,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4141 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_885 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_283 fit),
    True.intro⟩

theorem seat93_6628 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,10⟩) :
    Win n 18 (tr a (-3,8)) (tr a (-8,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_935 fit),
    True.intro⟩

theorem seat93_6638 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,11⟩) :
    Win n 18 (tr a (-2,9)) (tr a (-8,11)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,9)) (t:=(1,11)) (children:=[(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1562 fit),
    True.intro⟩

theorem seat93_6681 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,11⟩) :
    Win n 18 (tr a (-4,7)) (tr a (-6,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-4,7)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6677 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_681 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6680 fit),
    True.intro⟩

theorem seat93_6753 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 18 (tr a (-4,8)) (tr a (-5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-4,8)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2609 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_529 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2610 fit),
    True.intro⟩

theorem seat93_6778 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,12⟩) :
    Win n 18 (tr a (-5,8)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-5,8)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2616 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2617 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2713 fit),
    True.intro⟩

theorem seat93_6799 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,7,12⟩) :
    Win n 18 (tr a (-7,8)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-7,8)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6779 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6780 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_6798 fit),
    True.intro⟩

theorem seat93_6819 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,10⟩) :
    Win n 18 (tr a (-7,6)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-7,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4286 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4287 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4301 fit),
    True.intro⟩

theorem seat93_6835 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,6,10⟩) :
    Win n 18 (tr a (-9,6)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=17) (u:=(-9,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6820 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6821 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6834 fit),
    True.intro⟩

theorem seat93_6839 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,10⟩) :
    Win n 18 (tr a (-7,6)) (tr a (3,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=17) (u:=(-7,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4286 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4287 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4301 fit),
    True.intro⟩

theorem seat93_6844 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,6,10⟩) :
    Win n 18 (tr a (-9,6)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=17) (u:=(-9,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6820 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6821 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_6834 fit),
    True.intro⟩

theorem seat93_6918 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-16,5,10⟩) :
    Win n 18 (tr a (-11,6)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=17) (u:=(-11,6)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6855 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-15,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6896 fit),
    link91 (d:=1) (m:=false) (c:=⟨-15,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_6917 fit),
    True.intro⟩

theorem seat93_6944 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,10⟩) :
    Win n 18 (tr a (-3,6)) (tr a (5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,6)) (t:=(4,9)) (children:=[(-1,7),(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_139 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4426 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3797 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3798 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4266 fit),
    True.intro⟩

theorem seat93_6995 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,7⟩) :
    Win n 18 (tr a (-10,3)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=17) (u:=(-9,2)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6961 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6965 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_6994 fit),
    True.intro⟩

theorem seat93_7001 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,8⟩) :
    Win n 18 (tr a (-9,4)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=17) (u:=(-9,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4432 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4433 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4503 fit),
    True.intro⟩

theorem seat93_7035 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,8⟩) :
    Win n 18 (tr a (-9,4)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=17) (u:=(-9,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4432 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4433 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4503 fit),
    True.intro⟩

theorem seat93_7052 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,8⟩) :
    Win n 18 (tr a (-11,4)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=17) (u:=(-11,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7036 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7037 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7051 fit),
    True.intro⟩

theorem seat93_7055 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,8⟩) :
    Win n 18 (tr a (-11,4)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=17) (u:=(-11,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7036 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7037 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7051 fit),
    True.intro⟩

theorem seat93_7120 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,4,8⟩) :
    Win n 18 (tr a (-13,4)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=17) (u:=(-13,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7056 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7057 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_7119 fit),
    True.intro⟩

theorem seat93_7127 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,8⟩) :
    Win n 18 (tr a (-11,4)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=17) (u:=(-11,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7036 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7037 fit),
    link91 (d:=1) (m:=false) (c:=⟨-14,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_7051 fit),
    True.intro⟩

theorem seat93_7173 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,6⟩) :
    Win n 18 (tr a (-12,3)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=17) (u:=(-11,2)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_7132 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_7136 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_7172 fit),
    True.intro⟩

theorem seat93_7190 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,9⟩) :
    Win n 18 (tr a (-1,5)) (tr a (-3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(0,6)) (t:=(-3,9)) (children:=[(-1,8),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_645 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_661 fit),
    True.intro⟩

theorem seat93_7195 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,9⟩) :
    Win n 18 (tr a (-1,5)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(0,6)) (t:=(3,9)) (children:=[(-1,8),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_661 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_645 fit),
    True.intro⟩

theorem seat93_7206 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,10⟩) :
    Win n 18 (tr a (-1,6)) (tr a (-3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-1,6)) (t:=(-2,9)) (children:=[(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7205 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_655 fit),
    True.intro⟩

theorem seat93_7218 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,10⟩) :
    Win n 18 (tr a (-2,6)) (tr a (-4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,6)) (t:=(-3,9)) (children:=[(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7212 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7205 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7216 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7217 fit),
    True.intro⟩

theorem seat93_7223 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 18 (tr a (-1,6)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,7)) (t:=(1,10)) (children:=[(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_659 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_660 fit),
    True.intro⟩

theorem seat93_7235 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 18 (tr a (-3,5)) (tr a (3,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,6)) (t:=(3,9)) (children:=[(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_350 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_351 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_152 fit),
    True.intro⟩

theorem seat93_7264 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,12⟩) :
    Win n 18 (tr a (-3,8)) (tr a (-3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(-2,9)) (children:=[(-1,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7261 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7262 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_7263 fit),
    True.intro⟩

theorem seat93_7265 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,10⟩) :
    Win n 18 (tr a (-3,8)) (tr a (-3,10)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-3,8)) (t:=(2,10)) (children:=[(-1,8),(-1,9),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_664 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_516 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_935 fit),
    True.intro⟩

theorem seat93_7270 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,11⟩) :
    Win n 18 (tr a (-3,7)) (tr a (-4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,7)) (t:=(-3,9)) (children:=[(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7267 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7210 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7268 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_7269 fit),
    True.intro⟩

theorem seat93_7275 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,8,11⟩) :
    Win n 18 (tr a (-4,7)) (tr a (-5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-4,7)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6677 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_681 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_6680 fit),
    True.intro⟩

theorem seat93_7288 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,12⟩) :
    Win n 18 (tr a (-2,9)) (tr a (1,12)) (tr a (0,9)) := by
  apply checkedMove91 (k:=17) (u:=(-2,9)) (t:=(1,11)) (children:=[(0,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-11,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1562 fit),
    True.intro⟩

theorem seat93_7295 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 18 (tr a (-4,9)) (tr a (-3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-4,9)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2274 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2275 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2287 fit),
    True.intro⟩

theorem seat93_7301 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 18 (tr a (-4,8)) (tr a (-4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-4,8)) (t:=(1,10)) (children:=[(-1,7),(-1,9),(0,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2609 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat92_529 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2610 fit),
    True.intro⟩

theorem seat93_7328 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,10⟩) :
    Win n 18 (tr a (-5,6)) (tr a (1,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-5,6)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3798 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4266 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4284 fit),
    True.intro⟩

theorem seat93_7371 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,8,11⟩) :
    Win n 18 (tr a (0,5)) (tr a (2,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(0,6)) (t:=(2,9)) (children:=[(-1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_763 fit),
    True.intro⟩

theorem seat93_7379 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,9,11⟩) :
    Win n 18 (tr a (-2,5)) (tr a (-4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,6)) (t:=(-4,9)) (children:=[(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_763 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4152 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4156 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_4157 fit),
    True.intro⟩

theorem seat93_7386 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,9⟩) :
    Win n 18 (tr a (0,5)) (tr a (4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(0,6)) (t:=(4,9)) (children:=[(-1,8),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4136 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_653 fit),
    True.intro⟩

theorem seat93_7401 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,9⟩) :
    Win n 18 (tr a (-2,5)) (tr a (4,9)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,6)) (t:=(4,9)) (children:=[(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_4094 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2311 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2313 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3698 fit),
    True.intro⟩

theorem seat93_7418 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,10⟩) :
    Win n 18 (tr a (-3,6)) (tr a (-5,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-3,6)) (t:=(-4,9)) (children:=[(-1,7),(-1,8),(0,7),(1,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7205 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_655 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7216 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_7416 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_7417 fit),
    True.intro⟩

theorem seat93_7438 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,10⟩) :
    Win n 18 (tr a (-2,6)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,6)) (t:=(3,9)) (children:=[(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_350 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_351 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_152 fit),
    True.intro⟩

#print axioms seat93_7438

end OMA.S_oeis_a225551.SolUpper93
