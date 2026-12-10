import U91HighGraph11

namespace OMA.S_oeis_a225551.SolUpper91
open KnightRun StraightTurn
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

theorem highSeat91_1200 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 14 (tr a (-1,5)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-2,6)) (t:=(3,8)) (children:=[(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_948 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_950 fit),
    True.intro⟩

theorem highSeat91_1201 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 15 (tr a (-2,5)) (tr a (4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,5)) (t:=(2,8)) (children:=[(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1200 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1188 fit),
    True.intro⟩

theorem highSeat91_1202 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,8⟩) :
    Win n 12 (tr a (-3,5)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-3,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_980 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_981 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_995 fit),
    True.intro⟩

theorem highSeat91_1203 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 13 (tr a (-2,6)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,6)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_949 fit),
    True.intro⟩

theorem highSeat91_1204 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,7⟩) :
    Win n 12 (tr a (-3,6)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,5)) (t:=(3,7)) (children:=[(0,6),(1,4),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_981 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_997 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_998 fit),
    True.intro⟩

theorem highSeat91_1205 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,7⟩) :
    Win n 12 (tr a (-3,6)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-2,5)) (t:=(3,7)) (children:=[(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_980 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_998 fit),
    True.intro⟩

theorem highSeat91_1206 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 12 (tr a (-5,6)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,5)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_997 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_998 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1013 fit),
    True.intro⟩

theorem highSeat91_1207 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 13 (tr a (-4,6)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1204 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1205 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1206 fit),
    True.intro⟩

theorem highSeat91_1208 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,8⟩) :
    Win n 14 (tr a (-4,5)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=13) (u:=(-3,6)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_948 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1203 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1207 fit),
    True.intro⟩

theorem highSeat91_1209 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,8,8⟩) :
    Win n 16 (tr a (-4,5)) (tr a (3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=15) (u:=(-3,5)) (t:=(3,8)) (children:=[(-1,6),(-1,7),(0,6),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1199 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1201 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1202 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1208 fit),
    True.intro⟩

theorem highSeat91_1210 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,8⟩) :
    Win n 11 (tr a (-4,5)) (tr a (2,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-4,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_987 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,7,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_991 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_994 fit),
    True.intro⟩

theorem highSeat91_1211 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 9 (tr a (-4,5)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-4,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_965 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_970 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_977 fit),
    True.intro⟩

theorem highSeat91_1212 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,7⟩) :
    Win n 12 (tr a (-4,5)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=11) (u:=(-3,5)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_980 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_981 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_995 fit),
    True.intro⟩

theorem highSeat91_1213 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,6⟩) :
    Win n 8 (tr a (-4,5)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-4,5)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1009 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1010 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1011 fit),
    True.intro⟩

theorem highSeat91_1214 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,6⟩) :
    Win n 10 (tr a (-4,5)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=9) (u:=(-3,5)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_956 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_958 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_978 fit),
    True.intro⟩

theorem highSeat91_1215 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 7 (tr a (-2,4)) (tr a (3,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,5)) (children:=[(-1,0),(-1,1),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1133 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1008 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1134 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_973 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1135 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_974 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_985 fit),
    True.intro⟩

theorem highSeat91_1216 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,4⟩) :
    Win n 3 (tr a (-1,4)) (tr a (4,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(4,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_785 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_787 fit),
    True.intro⟩

theorem highSeat91_1217 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 3 (tr a (-3,4)) (tr a (2,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-2,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_787 fit),
    True.intro⟩

theorem highSeat91_1218 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 4 (tr a (-2,4)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,4)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1216 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1217 fit),
    True.intro⟩

theorem highSeat91_1219 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,3⟩) :
    Win n 3 (tr a (0,3)) (tr a (4,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_766 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_770 fit),
    True.intro⟩

theorem highSeat91_1220 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,4,3⟩) :
    Win n 3 (tr a (0,3)) (tr a (4,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(3,1)) (children:=[(-1,0),(0,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_766 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_769 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_770 fit),
    True.intro⟩

theorem highSeat91_1221 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,3⟩) :
    Win n 3 (tr a (-1,3)) (tr a (3,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-1,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_769 fit),
    True.intro⟩

theorem highSeat91_1222 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,4⟩) :
    Win n 5 (tr a (-2,4)) (tr a (3,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1219 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,4,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1220 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1221 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1087 fit),
    True.intro⟩

theorem highSeat91_1223 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 4 (tr a (-3,3)) (tr a (2,2)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(2,2)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_924 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,2⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1086 fit),
    True.intro⟩

theorem highSeat91_1224 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 5 (tr a (-4,4)) (tr a (1,2)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-4,3)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1223 fit),
    True.intro⟩

theorem highSeat91_1225 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,5⟩) :
    Win n 6 (tr a (-3,4)) (tr a (2,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-3,4)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1218 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1222 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1224 fit),
    True.intro⟩

theorem highSeat91_1226 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 3 (tr a (-2,4)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-2,3)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,4,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_860 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1111 fit),
    True.intro⟩

theorem highSeat91_1227 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 4 (tr a (-3,4)) (tr a (2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1226 fit),
    True.intro⟩

theorem highSeat91_1228 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 5 (tr a (-3,4)) (tr a (2,3)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(2,3)) (children:=[(-1,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_797 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_798 fit),
    True.intro⟩

theorem highSeat91_1229 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 4 (tr a (-4,4)) (tr a (1,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-3,3)) (t:=(1,3)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_789 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_798 fit),
    True.intro⟩

theorem highSeat91_1230 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,5⟩) :
    Win n 6 (tr a (-4,4)) (tr a (1,5)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(-4,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1227 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1228 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1229 fit),
    True.intro⟩

theorem highSeat91_1231 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 6 (tr a (-3,4)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-3,4)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_879 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_881 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_888 fit),
    True.intro⟩

theorem highSeat91_1232 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 5 (tr a (-2,3)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_845 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_878 fit),
    True.intro⟩

theorem highSeat91_1233 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,4⟩) :
    Win n 4 (tr a (-3,2)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(1,4)) (children:=[(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_847 fit),
    True.intro⟩

theorem highSeat91_1234 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 5 (tr a (-3,3)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=4) (u:=(-2,2)) (t:=(2,4)) (children:=[(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1233 fit),
    True.intro⟩

theorem highSeat91_1235 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,4⟩) :
    Win n 6 (tr a (-3,4)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=5) (u:=(-2,3)) (t:=(3,4)) (children:=[(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1232 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1234 fit),
    True.intro⟩

theorem highSeat91_1236 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,2,4⟩) :
    Win n 3 (tr a (-2,3)) (tr a (2,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(-2,3)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,3,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_787 fit),
    True.intro⟩

theorem highSeat91_1237 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 4 (tr a (-2,3)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-2,3)) (t:=(1,3)) (children:=[(-1,0),(0,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_802 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_803 fit),
    True.intro⟩

theorem highSeat91_1238 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,1,4⟩) :
    Win n 4 (tr a (-3,3)) (tr a (1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-2,2)) (t:=(1,4)) (children:=[(-1,0),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_836 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_847 fit),
    True.intro⟩

theorem highSeat91_1239 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,4⟩) :
    Win n 5 (tr a (-3,3)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-3,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1236 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1237 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1238 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_880 fit),
    True.intro⟩

theorem highSeat91_1240 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 5 (tr a (-4,3)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-3,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1236 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1237 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1238 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_880 fit),
    True.intro⟩

theorem highSeat91_1241 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,1,4⟩) :
    Win n 6 (tr a (-5,4)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-4,3)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1239 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1234 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1240 fit),
    True.intro⟩

theorem highSeat91_1242 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,5⟩) :
    Win n 7 (tr a (-4,4)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-4,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1231 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1235 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1241 fit),
    True.intro⟩

theorem highSeat91_1243 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,5⟩) :
    Win n 8 (tr a (-4,5)) (tr a (2,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-3,4)) (t:=(2,5)) (children:=[(-1,1),(-1,3),(0,1),(1,1),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1215 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_966 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1225 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1230 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_976 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1242 fit),
    True.intro⟩

theorem highSeat91_1244 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,5⟩) :
    Win n 7 (tr a (-2,4)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(2,5)) (children:=[(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_975 fit),
    True.intro⟩

theorem highSeat91_1245 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,5⟩) :
    Win n 8 (tr a (-4,5)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=7) (u:=(-3,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_966 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1244 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1242 fit),
    True.intro⟩

theorem highSeat91_1246 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,5⟩) :
    Win n 8 (tr a (-5,5)) (tr a (1,5)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-4,4)) (t:=(1,5)) (children:=[(-1,1),(-1,2),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1225 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_971 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1230 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1242 fit),
    True.intro⟩

theorem highSeat91_1247 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,3,6⟩) :
    Win n 9 (tr a (-5,5)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(-5,5)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1243 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1245 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1246 fit),
    True.intro⟩

theorem highSeat91_1248 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 11 (tr a (-5,5)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-5,5)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1213 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1214 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1247 fit),
    True.intro⟩

theorem highSeat91_1249 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 13 (tr a (-5,5)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-5,5)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1211 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,7,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1212 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1248 fit),
    True.intro⟩

theorem highSeat91_1250 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,8⟩) :
    Win n 15 (tr a (-6,5)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-5,5)) (t:=(1,8)) (children:=[(-1,5),(-1,7),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1210 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1208 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1249 fit),
    True.intro⟩

theorem highSeat91_1251 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,9⟩) :
    Win n 17 (tr a (-5,5)) (tr a (1,9)) (tr a (0,7)) := by
  apply checkedMove91 (k:=16) (u:=(-5,5)) (t:=(2,8)) (children:=[(-1,6),(-1,7),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1198 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1209 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1250 fit),
    True.intro⟩

theorem highSeat91_1252 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-14,8,10⟩) :
    Win n 19 (tr a (-4,5)) (tr a (3,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=18) (u:=(-4,5)) (t:=(2,9)) (children:=[(-1,7),(-1,8),(1,7)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1016 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-13,8,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1197 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1251 fit),
    True.intro⟩

theorem highSeat91_1253 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,8,10⟩) :
    Win n 18 (tr a (-2,6)) (tr a (4,10)) (tr a (0,8)) := by
  apply checkedMove91 (k:=17) (u:=(-2,6)) (t:=(3,9)) (children:=[(-1,8),(0,7),(1,8)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,8,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1194 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,6,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1195 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,7,9⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1196 fit),
    True.intro⟩

theorem highSeat91_1254 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 6 (tr a (-1,5)) (tr a (-1,4)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(-1,4)) (children:=[(0,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_867 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_864 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_865 fit),
    True.intro⟩

theorem highSeat91_1255 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 7 (tr a (0,5)) (tr a (2,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,0),(-1,1),(-1,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1254 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_866 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_868 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1254 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_866 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_868 fit),
    True.intro⟩

theorem highSeat91_1256 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 7 (tr a (0,5)) (tr a (2,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,1),(-1,2),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_866 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_868 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_866 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_868 fit),
    True.intro⟩

theorem highSeat91_1257 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 7 (tr a (0,5)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_868 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_868 fit),
    True.intro⟩

theorem highSeat91_1258 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,4⟩) :
    Win n 3 (tr a (0,4)) (tr a (3,1)) (tr a (0,0)) := by
  apply checkedMove91 (k:=2) (u:=(0,3)) (t:=(3,1)) (children:=[(-1,0),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_766 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,2,3⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_770 fit),
    True.intro⟩

theorem highSeat91_1259 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,2,6⟩) :
    Win n 4 (tr a (-1,4)) (tr a (2,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=3) (u:=(-1,4)) (t:=(2,1)) (children:=[(-1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1258 fit),
    True.intro⟩

theorem highSeat91_1260 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,6⟩) :
    Win n 5 (tr a (-2,4)) (tr a (1,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(-2,4)) (t:=(1,2)) (children:=[(-1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1057 fit),
    True.intro⟩

theorem highSeat91_1261 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-2,2,4⟩) :
    Win n 5 (tr a (-1,4)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-1,3)) (t:=(2,4)) (children:=[(-1,0),(0,0),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-1,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_877 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_844 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_846 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_878 fit),
    link91 (d:=1) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_848 fit),
    True.intro⟩

theorem highSeat91_1262 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,4⟩) :
    Win n 5 (tr a (-2,4)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=4) (u:=(-2,3)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_844 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_845 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_846 fit),
    link91 (d:=0) (m:=false) (c:=⟨-2,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_848 fit),
    True.intro⟩

theorem highSeat91_1263 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,1,6⟩) :
    Win n 6 (tr a (-2,4)) (tr a (1,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=5) (u:=(-2,4)) (t:=(1,4)) (children:=[(-1,1),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1261 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1262 fit),
    True.intro⟩

theorem highSeat91_1264 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,4,6⟩) :
    Win n 7 (tr a (-1,5)) (tr a (1,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(-2,4)) (t:=(1,6)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1259 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_910 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_911 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1260 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,1,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1263 fit),
    True.intro⟩

theorem highSeat91_1265 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,5,6⟩) :
    Win n 8 (tr a (-1,5)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(1,5)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-3,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_952 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_953 fit),
    True.intro⟩

theorem highSeat91_1266 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 9 (tr a (0,6)) (tr a (1,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(-1,5)) (t:=(1,6)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1255 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1256 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1257 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1264 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1265 fit),
    True.intro⟩

theorem highSeat91_1267 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,6⟩) :
    Win n 9 (tr a (0,6)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(0,6)) (t:=(0,5)) (children:=[(-1,3),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1033 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1033 fit),
    True.intro⟩

theorem highSeat91_1268 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,3,8⟩) :
    Win n 7 (tr a (-1,5)) (tr a (1,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(1,6)) (children:=[(-1,1),(-1,2),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_921 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,4,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_937 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_938 fit),
    True.intro⟩

theorem highSeat91_1269 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,6⟩) :
    Win n 5 (tr a (0,4)) (tr a (3,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,0),(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_775 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_775 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_778 fit),
    True.intro⟩

theorem highSeat91_1270 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-3,3,6⟩) :
    Win n 5 (tr a (0,4)) (tr a (3,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=4) (u:=(0,4)) (t:=(0,3)) (children:=[(-1,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_778 fit),
    True.intro⟩

theorem highSeat91_1271 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,2,4⟩) :
    Win n 6 (tr a (-2,4)) (tr a (-2,3)) (tr a (0,0)) := by
  apply checkedMove91 (k:=5) (u:=(-2,4)) (t:=(2,3)) (children:=[(-1,1),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_794 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_918 fit),
    link91 (d:=1) (m:=false) (c:=⟨-3,1,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_807 fit),
    True.intro⟩

theorem highSeat91_1272 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,3,6⟩) :
    Win n 7 (tr a (-1,4)) (tr a (-4,6)) (tr a (0,0)) := by
  apply checkedMove91 (k:=6) (u:=(-1,4)) (t:=(-1,3)) (children:=[(0,1),(1,0)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-1,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1271 fit),
    True.intro⟩

theorem highSeat91_1273 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 8 (tr a (-1,5)) (tr a (-3,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=7) (u:=(0,4)) (t:=(-3,6)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1259 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_910 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_911 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1269 fit),
    link91 (d:=0) (m:=true) (c:=⟨-3,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1270 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1272 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_905 fit),
    True.intro⟩

theorem highSeat91_1274 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,6⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-3,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(-3,6)) (children:=[(-1,1),(-1,2),(0,1),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_910 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_911 fit),
    link91 (d:=0) (m:=true) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_906 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_905 fit),
    True.intro⟩

theorem highSeat91_1275 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-2,6)) (tr a (0,2)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(-2,6)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1264 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1268 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1265 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1255 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1257 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1273 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1274 fit),
    True.intro⟩

theorem highSeat91_1276 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,8⟩) :
    Win n 9 (tr a (-1,6)) (tr a (-2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=8) (u:=(0,5)) (t:=(-2,6)) (children:=[(-1,2),(-1,3),(0,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1268 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1265 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1256 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1274 fit),
    True.intro⟩

theorem highSeat91_1277 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,8⟩) :
    Win n 10 (tr a (-1,7)) (tr a (-1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(0,6)) (t:=(-1,6)) (children:=[(0,2),(0,4),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1266 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1267 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1275 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1276 fit),
    True.intro⟩

theorem highSeat91_1278 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 8 (tr a (0,6)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1256 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1257 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,3,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1268 fit),
    True.intro⟩

theorem highSeat91_1279 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,7,8⟩) :
    Win n 10 (tr a (-1,7)) (tr a (-1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(0,6)) (t:=(-1,6)) (children:=[(0,3),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1278 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1276 fit),
    True.intro⟩

theorem highSeat91_1280 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,8⟩) :
    Win n 11 (tr a (0,7)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(0,6)) (children:=[(-1,3),(-1,4),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1277 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1279 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1277 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1279 fit),
    True.intro⟩

theorem highSeat91_1281 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,8⟩) :
    Win n 11 (tr a (0,7)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(0,7)) (t:=(0,6)) (children:=[(-1,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1279 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1279 fit),
    True.intro⟩

theorem highSeat91_1282 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 10 (tr a (0,6)) (tr a (4,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=9) (u:=(0,6)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1275 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1276 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1266 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1267 fit),
    True.intro⟩

theorem highSeat91_1283 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 10 (tr a (0,6)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(0,6)) (t:=(1,6)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1276 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1278 fit),
    True.intro⟩

theorem highSeat91_1284 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 11 (tr a (-1,7)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=10) (u:=(-1,6)) (t:=(3,6)) (children:=[(-1,3),(-1,4),(1,3),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1282 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1283 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1177 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1178 fit),
    True.intro⟩

theorem highSeat91_1285 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,8⟩) :
    Win n 11 (tr a (-2,7)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(2,6)) (children:=[(-1,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1165 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1166 fit),
    True.intro⟩

theorem highSeat91_1286 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,8⟩) :
    Win n 12 (tr a (0,8)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1280 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1281 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1284 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1285 fit),
    True.intro⟩

theorem highSeat91_1287 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,6⟩) :
    Win n 9 (tr a (-1,6)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=8) (u:=(-1,6)) (t:=(2,4)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_886 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_890 fit),
    True.intro⟩

theorem highSeat91_1288 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,6⟩) :
    Win n 9 (tr a (-3,6)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=8) (u:=(-2,5)) (t:=(2,6)) (children:=[(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-5,5,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_957 fit),
    True.intro⟩

theorem highSeat91_1289 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,7,8⟩) :
    Win n 11 (tr a (-1,7)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=10) (u:=(-2,6)) (t:=(3,6)) (children:=[(-1,4),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1287 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1175 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,6,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1288 fit),
    True.intro⟩

theorem highSeat91_1290 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 10 (tr a (-3,7)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=9) (u:=(-2,6)) (t:=(1,6)) (children:=[(-1,3),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_944 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_945 fit),
    True.intro⟩

theorem highSeat91_1291 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1284 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1289 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1290 fit),
    True.intro⟩

theorem highSeat91_1292 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,9⟩) :
    Win n 13 (tr a (-1,8)) (tr a (2,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(2,6)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1286 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,6,8⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1291 fit),
    True.intro⟩

theorem highSeat91_1293 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,5⟩) :
    Win n 7 (tr a (0,5)) (tr a (2,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,0),(-1,1),(-1,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1254 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_866 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_868 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1254 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_866 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_868 fit),
    True.intro⟩

theorem highSeat91_1294 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,5⟩) :
    Win n 7 (tr a (0,5)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(0,5)) (t:=(0,4)) (children:=[(-1,2),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_868 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_868 fit),
    True.intro⟩

theorem highSeat91_1295 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,4,5⟩) :
    Win n 6 (tr a (-1,5)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=5) (u:=(0,4)) (t:=(1,4)) (children:=[(-1,0),(-1,1),(0,0),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_864 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-2,2,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_865 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_862 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,4⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_863 fit),
    True.intro⟩

theorem highSeat91_1296 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 8 (tr a (-1,5)) (tr a (-3,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(-1,5)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1293 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1294 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1295 fit),
    True.intro⟩

theorem highSeat91_1297 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,2,8⟩) :
    Win n 7 (tr a (-1,5)) (tr a (-3,8)) (tr a (0,3)) := by
  apply checkedMove91 (k:=6) (u:=(-1,5)) (t:=(2,3)) (children:=[(-1,2),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_800 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_808 fit),
    True.intro⟩

theorem highSeat91_1298 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-5,5,8⟩) :
    Win n 8 (tr a (0,5)) (tr a (2,8)) (tr a (0,2)) := by
  apply checkedMove91 (k:=7) (u:=(0,5)) (t:=(-1,5)) (children:=[(0,1),(0,3),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=true) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1025 fit),
    link91 (d:=0) (m:=true) (c:=⟨-5,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1026 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1029 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1030 fit),
    True.intro⟩

theorem highSeat91_1299 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-4,6,8⟩) :
    Win n 7 (tr a (0,4)) (tr a (2,8)) (tr a (0,1)) := by
  apply checkedMove91 (k:=6) (u:=(0,4)) (t:=(2,5)) (children:=[(-1,0),(-1,1),(0,0),(0,2),(1,0),(1,1),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1028 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-3,2,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_818 fit),
    link91 (d:=0) (m:=false) (c:=⟨-4,6,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1023 fit),
    link91 (d:=0) (m:=false) (c:=⟨-3,3,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_852 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1024 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,5,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_835 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,1,5⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_850 fit),
    True.intro⟩

#print axioms highSeat91_1299

end OMA.S_oeis_a225551.SolUpper91
