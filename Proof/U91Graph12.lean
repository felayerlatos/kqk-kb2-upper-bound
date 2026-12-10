import U91Graph11

namespace OMA.S_oeis_a225551.SolUpper91
open KnightRun StraightTurn
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

theorem seat91_1200 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,5⟩) :
    Win n 7 (tr a (-1,5)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,5)) (children:=[(-1,1),(0,1),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1199 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1085 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1087 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1071 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1012 fit),
    True.intro⟩

theorem seat91_1201 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,5⟩) :
    Win n 7 (tr a (-2,5)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-3,4)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1085 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1068 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1087 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1012 fit),
    True.intro⟩

theorem seat91_1202 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,7⟩) :
    Win n 8 (tr a (-2,5)) (tr a (1,7)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-2,5)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1200 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1201 fit),
    True.intro⟩

theorem seat91_1203 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,8⟩) :
    Win n 8 (tr a (-3,5)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=7) (u:=(-2,4)) (t:=(1,6)) (children:=[(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1073 fit),
    True.intro⟩

theorem seat91_1204 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,8⟩) :
    Win n 9 (tr a (-2,5)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1203 fit),
    True.intro⟩

theorem seat91_1205 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,9⟩) :
    Win n 10 (tr a (-2,6)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(1,7)) (children:=[(-1,3),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1196 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1202 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1204 fit),
    True.intro⟩

theorem seat91_1206 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,13⟩) :
    Win n 11 (tr a (-2,6)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(1,7)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1195 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1205 fit),
    True.intro⟩

theorem seat91_1207 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,13⟩) :
    Win n 12 (tr a (-3,6)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,6)) (t:=(1,8)) (children:=[(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1206 fit),
    True.intro⟩

theorem seat91_1208 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,13⟩) :
    Win n 13 (tr a (-1,5)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,6)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1207 fit),
    True.intro⟩

theorem seat91_1209 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,9⟩) :
    Win n 10 (tr a (-2,5)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(1,7)) (children:=[(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1065 fit),
    True.intro⟩

theorem seat91_1210 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,13⟩) :
    Win n 14 (tr a (-2,5)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-2,5)) (t:=(1,8)) (children:=[(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1208 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1209 fit),
    True.intro⟩

theorem seat91_1211 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,13⟩) :
    Win n 12 (tr a (-2,6)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,6)) (t:=(1,8)) (children:=[(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1206 fit),
    True.intro⟩

theorem seat91_1212 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,13⟩) :
    Win n 13 (tr a (-3,6)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,6)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1207 fit),
    True.intro⟩

theorem seat91_1213 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,7,13⟩) :
    Win n 14 (tr a (-2,5)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,6)) (t:=(3,8)) (children:=[(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1211 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1212 fit),
    True.intro⟩

theorem seat91_1214 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,8⟩) :
    Win n 9 (tr a (-2,5)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1203 fit),
    True.intro⟩

theorem seat91_1215 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,13⟩) :
    Win n 13 (tr a (-2,5)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,6)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1207 fit),
    True.intro⟩

theorem seat91_1216 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,9⟩) :
    Win n 9 (tr a (-2,5)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(1,6)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1060 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1064 fit),
    True.intro⟩

theorem seat91_1217 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,8⟩) :
    Win n 9 (tr a (-2,5)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1203 fit),
    True.intro⟩

theorem seat91_1218 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,9⟩) :
    Win n 8 (tr a (-2,5)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-2,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1187 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1192 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1193 fit),
    True.intro⟩

theorem seat91_1219 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,8⟩) :
    Win n 9 (tr a (-2,5)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,4)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1074 fit),
    True.intro⟩

theorem seat91_1220 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,8⟩) :
    Win n 8 (tr a (-3,5)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-2,4)) (t:=(1,6)) (children:=[(-1,2),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1061 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1062 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1063 fit),
    True.intro⟩

theorem seat91_1221 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,9⟩) :
    Win n 10 (tr a (-3,5)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-3,5)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1218 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1219 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1220 fit),
    True.intro⟩

theorem seat91_1222 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,6⟩) :
    Win n 7 (tr a (-2,4)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,5)) (children:=[(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1012 fit),
    True.intro⟩

theorem seat91_1223 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,8⟩) :
    Win n 9 (tr a (-2,4)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,4)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1074 fit),
    True.intro⟩

theorem seat91_1224 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 8 (tr a (-3,4)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-3,4)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1068 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1070 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1071 fit),
    True.intro⟩

theorem seat91_1225 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,8⟩) :
    Win n 8 (tr a (-3,4)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=7) (u:=(-2,4)) (t:=(3,5)) (children:=[(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1010 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1077 fit),
    True.intro⟩

theorem seat91_1226 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 5 (tr a (-2,3)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=4) (u:=(-2,2)) (t:=(2,4)) (children:=[(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1020 fit),
    True.intro⟩

theorem seat91_1227 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,5⟩) :
    Win n 6 (tr a (-3,3)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,3)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1025 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1226 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1184 fit),
    True.intro⟩

theorem seat91_1228 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,5⟩) :
    Win n 7 (tr a (-3,3)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=6) (u:=(-2,3)) (t:=(2,5)) (children:=[(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1069 fit),
    True.intro⟩

theorem seat91_1229 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,5⟩) :
    Win n 6 (tr a (-4,3)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-4,3)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1027 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1021 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1028 fit),
    True.intro⟩

theorem seat91_1230 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,5⟩) :
    Win n 8 (tr a (-5,4)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-4,3)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1227 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1228 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1229 fit),
    True.intro⟩

theorem seat91_1231 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,8⟩) :
    Win n 9 (tr a (-4,4)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-4,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1224 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1225 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1230 fit),
    True.intro⟩

theorem seat91_1232 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,8⟩) :
    Win n 10 (tr a (-4,5)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-3,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1222 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1223 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1231 fit),
    True.intro⟩

theorem seat91_1233 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 11 (tr a (-3,5)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-3,5)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1216 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1217 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1221 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1232 fit),
    True.intro⟩

theorem seat91_1234 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,13⟩) :
    Win n 14 (tr a (-4,5)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-3,5)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1214 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1215 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1233 fit),
    True.intro⟩

theorem seat91_1235 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,6,13⟩) :
    Win n 15 (tr a (-4,4)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-3,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1210 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1213 fit),
    link91 (d:=1) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1234 fit),
    True.intro⟩

theorem seat91_1236 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,8⟩) :
    Win n 9 (tr a (-4,4)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-4,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1224 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1225 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1230 fit),
    True.intro⟩

theorem seat91_1237 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,8⟩) :
    Win n 9 (tr a (-2,5)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1203 fit),
    True.intro⟩

theorem seat91_1238 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,9⟩) :
    Win n 11 (tr a (-2,5)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,5)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1066 fit),
    True.intro⟩

theorem seat91_1239 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,6,8⟩) :
    Win n 10 (tr a (-3,5)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,4)) (t:=(3,6)) (children:=[(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1222 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1075 fit),
    True.intro⟩

theorem seat91_1240 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 10 (tr a (-5,5)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-4,4)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1072 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1075 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1089 fit),
    True.intro⟩

theorem seat91_1241 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,9⟩) :
    Win n 11 (tr a (-4,5)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-4,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1221 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1239 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1240 fit),
    True.intro⟩

theorem seat91_1242 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,9⟩) :
    Win n 12 (tr a (-4,4)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-3,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1237 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1238 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1241 fit),
    True.intro⟩

theorem seat91_1243 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,6⟩) :
    Win n 7 (tr a (-4,4)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-4,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1018 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1022 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1029 fit),
    True.intro⟩

theorem seat91_1244 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,8⟩) :
    Win n 10 (tr a (-4,4)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-3,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1222 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1223 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1231 fit),
    True.intro⟩

theorem seat91_1245 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 5 (tr a (-4,4)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-3,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1024 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1025 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1026 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1015 fit),
    True.intro⟩

theorem seat91_1246 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,5⟩) :
    Win n 7 (tr a (-4,4)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-4,4)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1185 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1186 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1245 fit),
    True.intro⟩

theorem seat91_1247 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,8⟩) :
    Win n 8 (tr a (-4,4)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=7) (u:=(-3,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1010 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1013 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1030 fit),
    True.intro⟩

theorem seat91_1248 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,3⟩) :
    Win n 2 (tr a (-3,3)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-2,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_969 fit),
    True.intro⟩

theorem seat91_1249 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 3 (tr a (-1,4)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-2,3)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_970 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1248 fit),
    True.intro⟩

theorem seat91_1250 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 4 (tr a (-2,4)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1249 fit),
    True.intro⟩

theorem seat91_1251 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,1,8⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-5,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,8)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_979 fit),
    True.intro⟩

theorem seat91_1252 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,4⟩) :
    Win n 2 (tr a (-1,2)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,4)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_982 fit),
    True.intro⟩

theorem seat91_1253 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,6,8⟩) :
    Win n 3 (tr a (0,3)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(4,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,1,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1251 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1252 fit),
    True.intro⟩

theorem seat91_1254 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,5,3⟩) :
    Win n 3 (tr a (0,3)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(5,1)) (children:=[(-1,0),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_973 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_977 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_970 fit),
    True.intro⟩

theorem seat91_1255 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,1,7⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,7)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1105 fit),
    True.intro⟩

theorem seat91_1256 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,5,7⟩) :
    Win n 3 (tr a (-1,3)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(3,2)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1255 fit),
    True.intro⟩

theorem seat91_1257 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,3,2⟩) :
    Win n 2 (tr a (-2,2)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-2,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_969 fit),
    True.intro⟩

theorem seat91_1258 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,2⟩) :
    Win n 3 (tr a (-3,2)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-3,2)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1257 fit),
    True.intro⟩

theorem seat91_1259 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 4 (tr a (-2,3)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(2,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1252 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1258 fit),
    True.intro⟩

theorem seat91_1260 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,8⟩) :
    Win n 5 (tr a (-2,4)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1253 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,5,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1254 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1256 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1259 fit),
    True.intro⟩

theorem seat91_1261 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 4 (tr a (-3,3)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(2,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1252 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,2⟩) g (by decide) (by decide) (fun _ fit=>seat91_1258 fit),
    True.intro⟩

theorem seat91_1262 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 5 (tr a (-4,4)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-4,3)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1261 fit),
    True.intro⟩

theorem seat91_1263 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,8⟩) :
    Win n 6 (tr a (-3,4)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-3,4)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1250 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1260 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1262 fit),
    True.intro⟩

theorem seat91_1264 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 3 (tr a (-2,4)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-2,3)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_970 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1248 fit),
    True.intro⟩

theorem seat91_1265 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 4 (tr a (-3,4)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1264 fit),
    True.intro⟩

theorem seat91_1266 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,4⟩) :
    Win n 5 (tr a (-3,4)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(2,3)) (children:=[(-1,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1048 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1056 fit),
    True.intro⟩

theorem seat91_1267 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 4 (tr a (-4,4)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,3)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1052 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1056 fit),
    True.intro⟩

theorem seat91_1268 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 6 (tr a (-4,4)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-4,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1265 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1266 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>seat91_1267 fit),
    True.intro⟩

theorem seat91_1269 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,3,8⟩) :
    Win n 8 (tr a (-5,4)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-4,4)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1263 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1076 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1268 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1030 fit),
    True.intro⟩

theorem seat91_1270 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 9 (tr a (-5,4)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,4)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1246 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1247 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1269 fit),
    True.intro⟩

theorem seat91_1271 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,8⟩) :
    Win n 11 (tr a (-5,4)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-5,4)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1243 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1244 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1270 fit),
    True.intro⟩

theorem seat91_1272 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,9⟩) :
    Win n 13 (tr a (-5,4)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-5,4)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1236 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1242 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1271 fit),
    True.intro⟩

theorem seat91_1273 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-15,5,13⟩) :
    Win n 16 (tr a (-5,4)) (tr a (4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=15) (u:=(-5,4)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1091 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-14,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1235 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1272 fit),
    True.intro⟩

theorem seat91_1274 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,8⟩) :
    Win n 10 (tr a (-3,4)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-3,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_1222 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1223 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1231 fit),
    True.intro⟩

theorem seat91_1275 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,9⟩) :
    Win n 11 (tr a (-3,5)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,5)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1066 fit),
    True.intro⟩

theorem seat91_1276 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,9⟩) :
    Win n 12 (tr a (-3,4)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,5)) (t:=(3,7)) (children:=[(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1237 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1275 fit),
    True.intro⟩

theorem seat91_1277 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,9⟩) :
    Win n 12 (tr a (-5,4)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,4)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1031 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1067 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1090 fit),
    True.intro⟩

theorem seat91_1278 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,9⟩) :
    Win n 13 (tr a (-4,4)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1274 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1276 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1277 fit),
    True.intro⟩

theorem seat91_1279 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,8⟩) :
    Win n 9 (tr a (-2,4)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,4)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1074 fit),
    True.intro⟩

theorem seat91_1280 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,9⟩) :
    Win n 12 (tr a (-2,4)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,5)) (t:=(3,7)) (children:=[(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1237 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1275 fit),
    True.intro⟩

theorem seat91_1281 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,7⟩) :
    Win n 7 (tr a (-2,4)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,5)) (children:=[(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1012 fit),
    True.intro⟩

theorem seat91_1282 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,9⟩) :
    Win n 11 (tr a (-2,4)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,5)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1066 fit),
    True.intro⟩

theorem seat91_1283 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,8⟩) :
    Win n 7 (tr a (-2,4)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_992 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1009 fit),
    True.intro⟩

theorem seat91_1284 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,5⟩) :
    Win n 7 (tr a (-2,4)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,5)) (children:=[(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1012 fit),
    True.intro⟩

theorem seat91_1285 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 9 (tr a (-3,4)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-3,4)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1283 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1284 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat91_1224 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1247 fit),
    True.intro⟩

theorem seat91_1286 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,9⟩) :
    Win n 12 (tr a (-4,4)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,4)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1281 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1282 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1285 fit),
    True.intro⟩

theorem seat91_1287 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,9⟩) :
    Win n 13 (tr a (-3,4)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-3,4)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat91_1279 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1280 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1286 fit),
    True.intro⟩

theorem seat91_1288 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,13⟩) :
    Win n 12 (tr a (-2,6)) (tr a (4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,6)) (t:=(1,8)) (children:=[(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-13,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1206 fit),
    True.intro⟩

theorem seat91_1289 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,13⟩) :
    Win n 11 (tr a (-2,6)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(1,7)) (children:=[(-1,4),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat91_1195 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1205 fit),
    True.intro⟩

theorem seat91_1290 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,9⟩) :
    Win n 10 (tr a (-3,6)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-2,5)) (t:=(1,7)) (children:=[(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1065 fit),
    True.intro⟩

theorem seat91_1291 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,9⟩) :
    Win n 11 (tr a (-2,6)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,7)) (children:=[(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-6,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat91_1290 fit),
    True.intro⟩

theorem seat91_1292 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,7⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-4,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_997 fit),
    True.intro⟩

theorem seat91_1293 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,7⟩) :
    Win n 3 (tr a (-1,3)) (tr a (-4,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_997 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1006 fit),
    True.intro⟩

theorem seat91_1294 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,7⟩) :
    Win n 3 (tr a (0,3)) (tr a (3,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(-3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1006 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1078 fit),
    True.intro⟩

theorem seat91_1295 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,7⟩) :
    Win n 2 (tr a (-1,2)) (tr a (-3,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_965 fit),
    True.intro⟩

theorem seat91_1296 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,1,7⟩) :
    Win n 2 (tr a (-1,2)) (tr a (1,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=1) (u:=(-1,2)) (t:=(1,3)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_965 fit),
    True.intro⟩

theorem seat91_1297 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,7⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,7)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,2)) (t:=(2,7)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1295 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1296 fit),
    True.intro⟩

theorem seat91_1298 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,7⟩) :
    Win n 3 (tr a (-1,3)) (tr a (2,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_997 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>seat91_1006 fit),
    True.intro⟩

theorem seat91_1299 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,7⟩) :
    Win n 4 (tr a (-1,4)) (tr a (3,7)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(0,3)) (t:=(3,7)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1292 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1293 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1294 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1297 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat91_1298 fit),
    True.intro⟩

#print axioms seat91_1299

end OMA.S_oeis_a225551.SolUpper91
