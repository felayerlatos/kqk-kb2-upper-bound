import U91Graph10

namespace OMA.S_oeis_a225551.SolUpper91
open KnightRun StraightTurn
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

theorem seat91_1100 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,4⟩) :
    Win n 3 (tr a (0,3)) (tr a (5,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(5,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1099 fit),
    True.intro⟩

theorem seat91_1101 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 4 (tr a (-1,3)) (tr a (4,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1095 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1096 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1097 fit),
    True.intro⟩

theorem seat91_1102 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,4⟩) :
    Win n 5 (tr a (0,4)) (tr a (5,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(5,4)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1094 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1098 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1100 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1101 fit),
    True.intro⟩

theorem seat91_1103 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,11⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(-9,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_1104 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,1,11⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-8,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,11)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat91_1103 fit),
    True.intro⟩

theorem seat91_1105 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,7⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(-5,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_1106 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,7⟩) :
    Win n 2 (tr a (-1,2)) (tr a (6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,7)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1105 fit),
    True.intro⟩

theorem seat91_1107 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,9,11⟩) :
    Win n 3 (tr a (-1,3)) (tr a (7,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(7,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat91_1104 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1106 fit),
    True.intro⟩

theorem seat91_1108 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,8⟩) :
    Win n 4 (tr a (-1,3)) (tr a (7,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,8)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_974 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_978 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_980 fit),
    True.intro⟩

theorem seat91_1109 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,7,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (7,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_1110 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,1,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (-9,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_1111 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (-8,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(-8,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,7,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1109 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,1,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1110 fit),
    True.intro⟩

theorem seat91_1112 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,6,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (6,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(6,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,1,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_972 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,5,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_971 fit),
    True.intro⟩

theorem seat91_1113 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,8,3⟩) :
    Win n 3 (tr a (0,3)) (tr a (8,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(7,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1111 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,6,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1112 fit),
    True.intro⟩

theorem seat91_1114 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,9⟩) :
    Win n 2 (tr a (-1,2)) (tr a (8,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,9)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1042 fit),
    True.intro⟩

theorem seat91_1115 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,13⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,13)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(-11,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_1116 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,1,13⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-10,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,13)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,2,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1115 fit),
    True.intro⟩

theorem seat91_1117 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,13⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-9,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-9,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1114 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,1,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1116 fit),
    True.intro⟩

theorem seat91_1118 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,8,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (8,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(8,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,1,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1110 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,7,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1109 fit),
    True.intro⟩

theorem seat91_1119 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,9,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (9,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_1120 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,1,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (-11,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_1121 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (-10,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(-10,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,9,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1119 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,1,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1120 fit),
    True.intro⟩

theorem seat91_1122 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,12)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-9,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,8,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1118 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1121 fit),
    True.intro⟩

theorem seat91_1123 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,1,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (-10,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_1124 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,8,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (8,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(0,1)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_1125 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,9,3⟩) :
    Win n 2 (tr a (0,3)) (tr a (9,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(9,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,1,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1123 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,8,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1124 fit),
    True.intro⟩

theorem seat91_1126 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,12⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,12)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-9,1)) (children:=[(-1,0),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,8,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1118 fit),
    link91 (d:=0) (m:=true) (c:=⟨-2,9,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1125 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1121 fit),
    True.intro⟩

theorem seat91_1127 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,12⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,12)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(-10,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_1128 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,1,12⟩) :
    Win n 2 (tr a (-1,3)) (tr a (1,12)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,12)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,12⟩) g (by decide) (by decide) (fun _ fit=>seat91_1127 fit),
    True.intro⟩

theorem seat91_1129 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,2,12⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-9,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,12)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat91_1122 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat91_1126 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,1,12⟩) g (by decide) (by decide) (fun _ fit=>seat91_1128 fit),
    True.intro⟩

theorem seat91_1130 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,13⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-8,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-8,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,9,11⟩) g (by decide) (by decide) (fun _ fit=>seat91_1107 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1108 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,8,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1113 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1117 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,12⟩) g (by decide) (by decide) (fun _ fit=>seat91_1129 fit),
    True.intro⟩

theorem seat91_1131 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,8⟩) :
    Win n 2 (tr a (-1,2)) (tr a (7,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,8)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_979 fit),
    True.intro⟩

theorem seat91_1132 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,1,12⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-9,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,12)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,12⟩) g (by decide) (by decide) (fun _ fit=>seat91_1127 fit),
    True.intro⟩

theorem seat91_1133 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,12⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-8,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-8,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1131 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,1,12⟩) g (by decide) (by decide) (fun _ fit=>seat91_1132 fit),
    True.intro⟩

theorem seat91_1134 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,7,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (7,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(7,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,1,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1037 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,6,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1036 fit),
    True.intro⟩

theorem seat91_1135 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (-9,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(-9,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,8,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1124 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,1,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1123 fit),
    True.intro⟩

theorem seat91_1136 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,11⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-8,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,7,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1134 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1135 fit),
    True.intro⟩

theorem seat91_1137 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,8,3⟩) :
    Win n 2 (tr a (0,3)) (tr a (8,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(8,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,1,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1110 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,7,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1109 fit),
    True.intro⟩

theorem seat91_1138 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,11⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,11)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-8,1)) (children:=[(-1,0),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,7,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1134 fit),
    link91 (d:=0) (m:=true) (c:=⟨-2,8,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1137 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1135 fit),
    True.intro⟩

theorem seat91_1139 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,1,11⟩) :
    Win n 2 (tr a (-1,3)) (tr a (1,11)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,11)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat91_1103 fit),
    True.intro⟩

theorem seat91_1140 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,2,11⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-8,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,11)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat91_1136 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat91_1138 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat91_1139 fit),
    True.intro⟩

theorem seat91_1141 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,7,3⟩) :
    Win n 3 (tr a (0,3)) (tr a (7,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(7,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1111 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,6,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1112 fit),
    True.intro⟩

theorem seat91_1142 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,2,10⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(-8,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_1143 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,1,10⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-7,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,10)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat91_1142 fit),
    True.intro⟩

theorem seat91_1144 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,6⟩) :
    Win n 1 (tr a (0,2)) (tr a (2,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(0,2)) (t:=(-4,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_1145 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 2 (tr a (-1,2)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,6)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1144 fit),
    True.intro⟩

theorem seat91_1146 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,8,10⟩) :
    Win n 3 (tr a (-1,3)) (tr a (6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(6,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat91_1143 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1145 fit),
    True.intro⟩

theorem seat91_1147 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,8,7⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(8,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1135 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,7,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1134 fit),
    True.intro⟩

theorem seat91_1148 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,4,3⟩) :
    Win n 2 (tr a (0,3)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,1,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_968 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_969 fit),
    True.intro⟩

theorem seat91_1149 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,3⟩) :
    Win n 2 (tr a (-1,3)) (tr a (-5,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(-5,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_976 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_975 fit),
    True.intro⟩

theorem seat91_1150 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,7⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-4,1)) (children:=[(-1,0),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1023 fit),
    link91 (d:=0) (m:=true) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1148 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1149 fit),
    True.intro⟩

theorem seat91_1151 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,7⟩) :
    Win n 2 (tr a (-1,3)) (tr a (1,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,7)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1105 fit),
    True.intro⟩

theorem seat91_1152 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,7⟩) :
    Win n 4 (tr a (-1,3)) (tr a (6,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,7)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1147 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1150 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1151 fit),
    True.intro⟩

theorem seat91_1153 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,9,12⟩) :
    Win n 5 (tr a (0,4)) (tr a (7,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(7,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat91_1133 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,2,11⟩) g (by decide) (by decide) (fun _ fit=>seat91_1140 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,7,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1141 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat91_1146 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1152 fit),
    True.intro⟩

theorem seat91_1154 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,11⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-7,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-7,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1106 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,1,11⟩) g (by decide) (by decide) (fun _ fit=>seat91_1104 fit),
    True.intro⟩

theorem seat91_1155 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,10⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-7,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,6,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1112 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1111 fit),
    True.intro⟩

theorem seat91_1156 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,7,3⟩) :
    Win n 2 (tr a (0,3)) (tr a (7,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(7,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,1,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1037 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,6,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1036 fit),
    True.intro⟩

theorem seat91_1157 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,10⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-7,1)) (children:=[(-1,0),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,6,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1112 fit),
    link91 (d:=0) (m:=true) (c:=⟨-2,7,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1156 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1111 fit),
    True.intro⟩

theorem seat91_1158 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,1,10⟩) :
    Win n 2 (tr a (-1,3)) (tr a (1,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,10)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat91_1142 fit),
    True.intro⟩

theorem seat91_1159 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,10⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-7,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,10)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat91_1155 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat91_1157 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat91_1158 fit),
    True.intro⟩

theorem seat91_1160 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,8,10⟩) :
    Win n 3 (tr a (0,3)) (tr a (6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(6,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,1,10⟩) g (by decide) (by decide) (fun _ fit=>seat91_1143 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1145 fit),
    True.intro⟩

theorem seat91_1161 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,1,9⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-6,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,9)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,2,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1042 fit),
    True.intro⟩

theorem seat91_1162 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,4,2⟩) :
    Win n 1 (tr a (-1,2)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=0) (u:=(-1,2)) (t:=(2,0)) (children:=[]) g (by decide) (by decide)
  exact True.intro

theorem seat91_1163 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,7,9⟩) :
    Win n 3 (tr a (-1,3)) (tr a (5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(5,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,1,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1161 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,4,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1162 fit),
    True.intro⟩

theorem seat91_1164 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,6⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1006 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1078 fit),
    True.intro⟩

theorem seat91_1165 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,6⟩) :
    Win n 3 (tr a (0,3)) (tr a (2,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-3,1)) (children:=[(-1,0),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1006 fit),
    link91 (d:=0) (m:=true) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_997 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1078 fit),
    True.intro⟩

theorem seat91_1166 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,6⟩) :
    Win n 2 (tr a (-1,3)) (tr a (1,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,6)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1144 fit),
    True.intro⟩

theorem seat91_1167 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 4 (tr a (-1,3)) (tr a (5,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,6)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1164 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1165 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1166 fit),
    True.intro⟩

theorem seat91_1168 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,8,11⟩) :
    Win n 5 (tr a (-1,4)) (tr a (6,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(6,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat91_1154 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat91_1159 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat91_1160 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1163 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1167 fit),
    True.intro⟩

theorem seat91_1169 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,9,13⟩) :
    Win n 6 (tr a (0,4)) (tr a (5,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(7,2)) (children:=[(-1,1),(0,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-10,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1130 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,9,12⟩) g (by decide) (by decide) (fun _ fit=>seat91_1153 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,8,11⟩) g (by decide) (by decide) (fun _ fit=>seat91_1168 fit),
    True.intro⟩

theorem seat91_1170 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-5,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-5,4)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-6,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1099 fit),
    True.intro⟩

theorem seat91_1171 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,4⟩) :
    Win n 4 (tr a (-1,3)) (tr a (-5,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1095 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1096 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1097 fit),
    True.intro⟩

theorem seat91_1172 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-1,3,4⟩) :
    Win n 2 (tr a (-1,3)) (tr a (3,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(3,4)) (children:=[(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_993 fit),
    True.intro⟩

theorem seat91_1173 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (4,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(4,4)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1170 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1171 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1172 fit),
    True.intro⟩

theorem seat91_1174 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 6 (tr a (-2,4)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-2,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1005 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1008 fit),
    True.intro⟩

theorem seat91_1175 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 6 (tr a (-2,4)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=5) (u:=(-2,3)) (t:=(3,4)) (children:=[(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1019 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1021 fit),
    True.intro⟩

theorem seat91_1176 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,13⟩) :
    Win n 7 (tr a (0,5)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(4,4)) (children:=[(-1,1),(-1,2),(0,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1102 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,9,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1169 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1173 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1174 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1175 fit),
    True.intro⟩

theorem seat91_1177 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 4 (tr a (0,4)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1095 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1096 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1097 fit),
    True.intro⟩

theorem seat91_1178 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 4 (tr a (-1,3)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(2,3)) (children:=[(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1046 fit),
    link91 (d:=0) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_984 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_990 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1047 fit),
    True.intro⟩

theorem seat91_1179 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,4⟩) :
    Win n 2 (tr a (-1,3)) (tr a (-3,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(0,2)) (t:=(-3,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_993 fit),
    True.intro⟩

theorem seat91_1180 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (-2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(0,3)) (t:=(-2,4)) (children:=[(-1,0),(-1,1),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1097 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1178 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,5,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1095 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1179 fit),
    True.intro⟩

theorem seat91_1181 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 6 (tr a (-1,5)) (tr a (-1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(-1,4)) (children:=[(0,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1177 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1180 fit),
    True.intro⟩

theorem seat91_1182 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,5⟩) :
    Win n 7 (tr a (0,5)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1181 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1181 fit),
    True.intro⟩

theorem seat91_1183 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,9⟩) :
    Win n 6 (tr a (-1,4)) (tr a (4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1049 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1050 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1055 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1057 fit),
    True.intro⟩

theorem seat91_1184 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 5 (tr a (-3,3)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_998 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1007 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_999 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1004 fit),
    True.intro⟩

theorem seat91_1185 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 6 (tr a (-3,4)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-2,3)) (t:=(2,4)) (children:=[(-1,0),(0,0),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1172 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1024 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1026 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1184 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1015 fit),
    True.intro⟩

theorem seat91_1186 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 5 (tr a (-3,4)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(2,4)) (children:=[(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1015 fit),
    True.intro⟩

theorem seat91_1187 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,9⟩) :
    Win n 7 (tr a (-1,5)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(3,4)) (children:=[(-1,1),(-1,2),(0,3),(1,1),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1173 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1183 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1175 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1185 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1186 fit),
    True.intro⟩

theorem seat91_1188 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,8⟩) :
    Win n 6 (tr a (-1,4)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-1,4)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_985 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_989 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_991 fit),
    True.intro⟩

theorem seat91_1189 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 5 (tr a (-3,4)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1007 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1000 fit),
    True.intro⟩

theorem seat91_1190 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,8⟩) :
    Win n 7 (tr a (-2,5)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,4)) (children:=[(-1,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1188 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1189 fit),
    True.intro⟩

theorem seat91_1191 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,13⟩) :
    Win n 8 (tr a (0,6)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1176 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1182 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1187 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1190 fit),
    True.intro⟩

theorem seat91_1192 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,9⟩) :
    Win n 7 (tr a (-1,5)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(3,4)) (children:=[(-1,2),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1183 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1174 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1186 fit),
    True.intro⟩

theorem seat91_1193 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 6 (tr a (-3,5)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,4)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1014 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1016 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1017 fit),
    True.intro⟩

theorem seat91_1194 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,9⟩) :
    Win n 8 (tr a (-1,6)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-2,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1187 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1192 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1193 fit),
    True.intro⟩

theorem seat91_1195 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,13⟩) :
    Win n 9 (tr a (-1,6)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(2,4)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1191 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1194 fit),
    True.intro⟩

theorem seat91_1196 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,9⟩) :
    Win n 7 (tr a (-1,5)) (tr a (2,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1058 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1059 fit),
    True.intro⟩

theorem seat91_1197 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,5⟩) :
    Win n 2 (tr a (-1,2)) (tr a (3,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_965 fit),
    True.intro⟩

theorem seat91_1198 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,5⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-4,5)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(-4,5)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1197 fit),
    True.intro⟩

theorem seat91_1199 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,5⟩) :
    Win n 4 (tr a (-1,4)) (tr a (3,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(3,5)) (children:=[(-1,0),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1198 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1079 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1081 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1086 fit),
    True.intro⟩

#print axioms seat91_1199

end OMA.S_oeis_a225551.SolUpper91
