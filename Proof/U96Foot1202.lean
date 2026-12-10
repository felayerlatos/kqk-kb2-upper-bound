import U92Plan03
import U93Rows1000
import U93Rows1100
import U94Finish
import U95Root
import U96Foot0902
import U96Foot1000
import U96Foot1001
import U96Foot1002
import U96Foot1100
import U96Foot1101
import U96Foot1102

namespace OMA.S_oeis_a225551.SolUpper96
open KnightRun StraightTurn SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper95
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 27000000

theorem seat96_1928 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,7⟩) :
    Win n 12 (tr a (-2,7)) (tr a (-1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-1,6)) (t:=(-1,7)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1929 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1937 fit),
    link91 (d:=0) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1938 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1939 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1944 fit),
    True.intro⟩

theorem seat96_1957 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 12 (tr a (-3,7)) (tr a (-2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(-2,5)) (children:=[(-1,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1584 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1585 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1586 fit),
    True.intro⟩

theorem seat96_1951 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,9⟩) :
    Win n 12 (tr a (0,7)) (tr a (4,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1952 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1233 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1227 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_650 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_730 fit),
    True.intro⟩

theorem seat96_1142 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,8⟩) :
    Win n 12 (tr a (-4,8)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-5,7)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1134 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1442 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1143 fit),
    True.intro⟩

theorem seat96_1955 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,9⟩) :
    Win n 12 (tr a (-3,7)) (tr a (1,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_754 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1002 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1003 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1004 fit),
    True.intro⟩

theorem seat96_1850 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 12 (tr a (-2,7)) (tr a (-2,2)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_314 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_303 fit),
    True.intro⟩

theorem seat96_2047 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,7⟩) :
    Win n 12 (tr a (0,7)) (tr a (5,1)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(-2,1)) (children:=[(-1,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_805 fit),
    link91 (d:=1) (m:=false) (c:=⟨-4,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1246 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1264 fit),
    True.intro⟩

theorem seat96_2058 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,7⟩) :
    Win n 12 (tr a (-2,7)) (tr a (3,1)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1226 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1229 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_951 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1266 fit),
    True.intro⟩

theorem seat96_2059 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (3,1)) (tr a (0,3)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(3,1)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(1,2),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1503 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1506 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1493 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1502 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1500 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1488 fit),
    True.intro⟩

theorem seat96_2060 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,8⟩) :
    Win n 12 (tr a (-1,8)) (tr a (3,1)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(3,1)) (children:=[(-1,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,8,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1493 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1488 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1492 fit),
    True.intro⟩

theorem seat96_2062 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,7⟩) :
    Win n 12 (tr a (-3,7)) (tr a (2,1)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-3,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_951 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_750 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,1,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_953 fit),
    True.intro⟩

theorem seat96_2063 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,7⟩) :
    Win n 12 (tr a (-4,7)) (tr a (1,1)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1017 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1266 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1019 fit),
    True.intro⟩

theorem seat96_2064 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,7⟩) :
    Win n 12 (tr a (-4,7)) (tr a (1,1)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1147 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_586 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1115 fit),
    True.intro⟩

theorem seat96_2068 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,7⟩) :
    Win n 12 (tr a (-1,7)) (tr a (-4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=11) (u:=(-1,7)) (t:=(0,0)) (children:=[(-1,2),(-1,3),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,6,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1214 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,7,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1216 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2069 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_2070 fit),
    True.intro⟩

theorem seat96_2074 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,7⟩) :
    Win n 12 (tr a (0,7)) (tr a (4,4)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(0,7)) (t:=(4,5)) (children:=[(-1,4),(0,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1233 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1228 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_730 fit),
    True.intro⟩

theorem seat96_2075 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,7⟩) :
    Win n 12 (tr a (-2,7)) (tr a (2,4)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-2,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_314 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1149 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_303 fit),
    True.intro⟩

theorem seat96_2130 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,2,9⟩) :
    Win n 12 (tr a (-5,7)) (tr a (1,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=11) (u:=(-5,7)) (t:=(1,6)) (children:=[(-1,3),(-1,5),(0,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1134 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_1442 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1143 fit),
    True.intro⟩

theorem seat96_2129 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,5,7⟩) :
    Win n 12 (tr a (-4,7)) (tr a (1,3)) (tr a (0,5)) := by
  apply checkedMove91 (k:=11) (u:=(-4,7)) (t:=(1,7)) (children:=[(-1,4),(-1,6),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1147 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_586 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,7⟩) g (by decide) (by decide) (fun _ fit=>seat96_1115 fit),
    True.intro⟩

#print axioms seat96_2129

end OMA.S_oeis_a225551.SolUpper96
