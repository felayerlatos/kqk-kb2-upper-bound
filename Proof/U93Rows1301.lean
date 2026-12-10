import U92Receivers
import U93Rows1001
import U93Rows1002
import U93Rows1003
import U93Rows1100
import U93Rows1101
import U93Rows1102
import U93Rows1200
import U93Rows1201
import U93Rows1202

namespace OMA.S_oeis_a225551.SolUpper93
open KnightRun StraightTurn SolUpper91 SolUpper92
open EdgeBridge (tr After)
set_option linter.unnecessarySeqFocus false

theorem seat93_2835 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 13 (tr a (-3,8)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_280 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_504 fit),
    True.intro⟩

theorem seat93_2917 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,6,10⟩) :
    Win n 13 (tr a (-1,8)) (tr a (2,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(2,10)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2901 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2902 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2911 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2915 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2916 fit),
    True.intro⟩

theorem seat93_2918 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,10⟩) :
    Win n 13 (tr a (0,8)) (tr a (3,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(0,7)) (children:=[(-1,4),(-1,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_778 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1545 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1545 fit),
    True.intro⟩

theorem seat93_2957 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,7,10⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-4,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(-4,10)) (children:=[(-1,4),(-1,5),(0,4),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2919 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2920 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2921 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2956 fit),
    True.intro⟩

theorem seat93_2960 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,7,10⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-2,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(-2,10)) (children:=[(-1,4),(-1,5),(0,4),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2915 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2916 fit),
    link91 (d:=0) (m:=true) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2911 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2901 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2902 fit),
    True.intro⟩

theorem seat93_2961 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,5,10⟩) :
    Win n 13 (tr a (-1,8)) (tr a (-2,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(2,6)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_465 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_466 fit),
    True.intro⟩

theorem seat93_2966 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,6,10⟩) :
    Win n 13 (tr a (0,8)) (tr a (1,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,7)) (t:=(1,10)) (children:=[(-1,4),(-1,5),(0,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2962 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2964 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2965 fit),
    True.intro⟩

theorem seat93_2997 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,9,13⟩) :
    Win n 13 (tr a (-1,9)) (tr a (-3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-1,9)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2987 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2995 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2996 fit),
    True.intro⟩

theorem seat93_3018 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,13⟩) :
    Win n 13 (tr a (-2,9)) (tr a (-4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-2,9)) (t:=(-3,4)) (children:=[(-1,3),(0,2),(1,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2998 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,8,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2995 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3016 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3017 fit),
    True.intro⟩

theorem seat93_3021 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,13⟩) :
    Win n 13 (tr a (-2,9)) (tr a (-4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(-4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1211 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1212 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2254 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3019 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3020 fit),
    True.intro⟩

theorem seat93_3029 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,12⟩) :
    Win n 13 (tr a (-1,9)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3027 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_465 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3028 fit),
    True.intro⟩

theorem seat93_3038 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,9⟩) :
    Win n 13 (tr a (0,8)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(0,7)) (children:=[(-1,4),(-1,5),(1,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_778 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1545 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,7,9⟩) g (by decide) (by decide) (fun _ fit=>seat92_778 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1545 fit),
    True.intro⟩

theorem seat93_3039 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,8,8⟩) :
    Win n 13 (tr a (0,8)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(0,7)) (children:=[(-1,5),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1545 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,7,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_1545 fit),
    True.intro⟩

theorem seat93_3044 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,9,12⟩) :
    Win n 13 (tr a (-1,9)) (tr a (-3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(-3,5)) (children:=[(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2256 fit),
    link91 (d:=0) (m:=true) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1211 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2254 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2255 fit),
    True.intro⟩

theorem seat93_3077 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,13⟩) :
    Win n 13 (tr a (-1,9)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-1,9)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3065 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3075 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3076 fit),
    True.intro⟩

theorem seat93_3078 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,12⟩) :
    Win n 13 (tr a (-1,9)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2254 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2255 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1211 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2256 fit),
    True.intro⟩

theorem seat93_3101 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,7,13⟩) :
    Win n 13 (tr a (0,9)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(0,9)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3098 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-6,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3099 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3100 fit),
    True.intro⟩

theorem seat93_3102 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,12⟩) :
    Win n 13 (tr a (0,9)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-7,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2254 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2255 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1211 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2256 fit),
    True.intro⟩

theorem seat93_3109 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 13 (tr a (-2,9)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-2,8)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3106 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3107 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3108 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3040 fit),
    True.intro⟩

theorem seat93_3129 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,13⟩) :
    Win n 13 (tr a (-2,9)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-2,9)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3124 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3125 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3128 fit),
    True.intro⟩

theorem seat93_3135 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,6,12⟩) :
    Win n 13 (tr a (-2,9)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-1,8)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3130 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,7,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3133 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1077 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3134 fit),
    True.intro⟩

theorem seat93_3144 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,13⟩) :
    Win n 13 (tr a (-4,9)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3142 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2831 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3143 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2265 fit),
    True.intro⟩

theorem seat93_3155 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 13 (tr a (-1,9)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-2,8)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3106 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3107 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3108 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3040 fit),
    True.intro⟩

theorem seat93_3161 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 13 (tr a (-3,9)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-2,8)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3106 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3107 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3108 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3040 fit),
    True.intro⟩

theorem seat93_3194 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-3,9)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-3,9)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3189 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3192 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3193 fit),
    True.intro⟩

theorem seat93_3198 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 13 (tr a (-3,9)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-2,8)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3195 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3196 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1227 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3197 fit),
    True.intro⟩

theorem seat93_3244 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,13⟩) :
    Win n 13 (tr a (-5,9)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-4,8)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3205 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3206 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3243 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1257 fit),
    True.intro⟩

theorem seat93_3328 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,13⟩) :
    Win n 13 (tr a (-3,9)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-3,9)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3312 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3326 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1863 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3327 fit),
    True.intro⟩

theorem seat93_3331 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,6,13⟩) :
    Win n 13 (tr a (-3,9)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-2,8)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3329 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3330 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1885 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1171 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1173 fit),
    True.intro⟩

theorem seat93_3335 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,12⟩) :
    Win n 13 (tr a (-6,9)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-5,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2091 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2092 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2098 fit),
    True.intro⟩

theorem seat93_3367 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,13⟩) :
    Win n 13 (tr a (-2,10)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-2,10)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,8,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3353 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3359 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3366 fit),
    True.intro⟩

theorem seat93_3377 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 13 (tr a (-2,10)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-1,9)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3368 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3375 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3124 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3376 fit),
    True.intro⟩

theorem seat93_3393 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,13⟩) :
    Win n 13 (tr a (-4,10)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-4,10)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3378 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3379 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3392 fit),
    True.intro⟩

theorem seat93_3395 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,13⟩) :
    Win n 13 (tr a (-1,9)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-1,9)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3368 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3375 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3124 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3376 fit),
    True.intro⟩

theorem seat93_3414 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,8,12⟩) :
    Win n 13 (tr a (-1,9)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(0,8)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=true) (c:=⟨-8,8,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3412 fit),
    link91 (d:=(-1)) (m:=true) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3413 fit),
    link91 (d:=0) (m:=false) (c:=⟨-8,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3130 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1077 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1078 fit),
    True.intro⟩

theorem seat93_3424 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-5,10)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-4,9)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3417 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3415 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3423 fit),
    True.intro⟩

theorem seat93_3428 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 13 (tr a (-4,9)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1140 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,6,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_1156 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1206 fit),
    True.intro⟩

theorem seat93_3430 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-4,9)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-4,9)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1863 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1877 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1883 fit),
    True.intro⟩

theorem seat93_3443 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 13 (tr a (-5,9)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-5,9)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3431 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3441 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2058 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3442 fit),
    True.intro⟩

theorem seat93_3465 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,6,13⟩) :
    Win n 13 (tr a (-6,9)) (tr a (1,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-5,8)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3449 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1770 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3464 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_1333 fit),
    True.intro⟩

theorem seat93_3495 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 13 (tr a (-4,9)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-4,9)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3482 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3486 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3493 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3494 fit),
    True.intro⟩

theorem seat93_3504 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,13⟩) :
    Win n 13 (tr a (-4,9)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-3,8)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3496 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3497 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3503 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1283 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1285 fit),
    True.intro⟩

theorem seat93_3507 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-5,9)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-5,9)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3493 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3505 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3506 fit),
    True.intro⟩

theorem seat93_3513 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,13⟩) :
    Win n 13 (tr a (-5,9)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-4,8)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3503 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3511 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1283 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3512 fit),
    True.intro⟩

theorem seat93_3521 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,12⟩) :
    Win n 13 (tr a (-7,9)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-6,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2619 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2624 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2634 fit),
    True.intro⟩

theorem seat93_3525 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,13⟩) :
    Win n 13 (tr a (-4,10)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-4,10)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3378 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3379 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3392 fit),
    True.intro⟩

theorem seat93_3526 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,6,13⟩) :
    Win n 13 (tr a (-4,10)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-3,9)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3312 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,7,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3326 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1863 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3327 fit),
    True.intro⟩

theorem seat93_3539 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,13⟩) :
    Win n 13 (tr a (-6,10)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-6,10)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3527 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3528 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3538 fit),
    True.intro⟩

theorem seat93_3547 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-7,10)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-6,9)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3542 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3332 fit),
    link91 (d:=0) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3546 fit),
    True.intro⟩

theorem seat93_3550 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-6,9)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-6,9)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2058 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2059 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2066 fit),
    True.intro⟩

theorem seat93_3554 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,13⟩) :
    Win n 13 (tr a (-7,9)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-7,9)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3551 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3552 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2160 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3553 fit),
    True.intro⟩

theorem seat93_3561 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,13⟩) :
    Win n 13 (tr a (-6,10)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-6,10)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3527 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3528 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3538 fit),
    True.intro⟩

theorem seat93_3562 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 13 (tr a (-6,10)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-5,9)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3431 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3441 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2058 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3442 fit),
    True.intro⟩

theorem seat93_3584 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,13⟩) :
    Win n 13 (tr a (-8,10)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-8,10)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3563 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3564 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3583 fit),
    True.intro⟩

theorem seat93_3586 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,6,13⟩) :
    Win n 13 (tr a (-5,9)) (tr a (4,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-5,9)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3431 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3441 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2058 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3442 fit),
    True.intro⟩

theorem seat93_3589 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,13⟩) :
    Win n 13 (tr a (-5,9)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-4,8)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3587 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3588 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1809 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1814 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2100 fit),
    True.intro⟩

theorem seat93_3590 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,12⟩) :
    Win n 13 (tr a (-7,9)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-6,8)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1814 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2100 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2108 fit),
    True.intro⟩

theorem seat93_3592 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,4,13⟩) :
    Win n 13 (tr a (-8,10)) (tr a (3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-8,10)) (t:=(2,3)) (children:=[(-1,1),(-1,2),(1,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3563 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3564 fit),
    link91 (d:=1) (m:=false) (c:=⟨-12,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3583 fit),
    True.intro⟩

theorem seat93_3593 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-13,5,13⟩) :
    Win n 13 (tr a (-8,10)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-7,9)) (t:=(3,4)) (children:=[(-1,2),(-1,3),(0,2),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3551 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-12,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3552 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2160 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3553 fit),
    True.intro⟩

theorem seat93_3600 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,13⟩) :
    Win n 13 (tr a (-10,10)) (tr a (1,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=12) (u:=(-9,9)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3594 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3553 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3599 fit),
    True.intro⟩

theorem seat93_3604 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,7,13⟩) :
    Win n 13 (tr a (-4,8)) (tr a (5,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-4,8)) (t:=(4,5)) (children:=[(-1,3),(-1,4),(0,3),(1,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3587 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3588 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_1809 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1814 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2100 fit),
    True.intro⟩

theorem seat93_3605 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 13 (tr a (-4,8)) (tr a (5,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-4,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1262 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1267 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1325 fit),
    True.intro⟩

theorem seat93_3609 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-8,9)) (tr a (2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-8,9)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2160 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2167 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2179 fit),
    True.intro⟩

theorem seat93_3620 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-8,9)) (tr a (4,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-8,9)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2160 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,5,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2167 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2179 fit),
    True.intro⟩

theorem seat93_3632 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,12⟩) :
    Win n 13 (tr a (-10,9)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,8)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3622 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,3,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3623 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3631 fit),
    True.intro⟩

theorem seat93_3699 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,3,8⟩) :
    Win n 13 (tr a (-4,6)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,6)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_363 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_322 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_179 fit),
    True.intro⟩

theorem seat93_3704 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,10⟩) :
    Win n 13 (tr a (-6,6)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-6,6)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_787 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_817 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_976 fit),
    True.intro⟩

theorem seat93_3718 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,10⟩) :
    Win n 13 (tr a (-8,6)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3705 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3706 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3717 fit),
    True.intro⟩

theorem seat93_3731 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,11⟩) :
    Win n 13 (tr a (-4,7)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,7)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_754 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_755 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_756 fit),
    True.intro⟩

theorem seat93_3732 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,11⟩) :
    Win n 13 (tr a (-6,7)) (tr a (1,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-6,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2110 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2111 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2145 fit),
    True.intro⟩

theorem seat93_3734 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,11⟩) :
    Win n 13 (tr a (-4,7)) (tr a (3,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-4,7)) (t:=(2,7)) (children:=[(-1,5),(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_754 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_755 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_756 fit),
    True.intro⟩

theorem seat93_3738 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,11⟩) :
    Win n 13 (tr a (-5,7)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-5,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2622 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3736 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3737 fit),
    True.intro⟩

theorem seat93_3741 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,11⟩) :
    Win n 13 (tr a (-6,7)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-6,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2110 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2111 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2145 fit),
    True.intro⟩

theorem seat93_3754 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,11⟩) :
    Win n 13 (tr a (-8,7)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3749 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3750 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3753 fit),
    True.intro⟩

theorem seat93_3758 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,11⟩) :
    Win n 13 (tr a (-6,7)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-6,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2110 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2111 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2145 fit),
    True.intro⟩

theorem seat93_3763 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,4,11⟩) :
    Win n 13 (tr a (-8,7)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,7)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3749 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3750 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3753 fit),
    True.intro⟩

theorem seat93_3769 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,10⟩) :
    Win n 13 (tr a (-10,7)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,6)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3764 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_3765 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3768 fit),
    True.intro⟩

theorem seat93_3795 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 13 (tr a (-2,6)) (tr a (4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,6)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_113 fit),
    True.intro⟩

theorem seat93_3805 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,9⟩) :
    Win n 13 (tr a (-8,5)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,5)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2435 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_2436 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2472 fit),
    True.intro⟩

theorem seat93_3828 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,6⟩) :
    Win n 13 (tr a (-6,3)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-6,3)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3823 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3826 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3827 fit),
    True.intro⟩

theorem seat93_3886 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,6⟩) :
    Win n 13 (tr a (-8,3)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3855 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3856 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3885 fit),
    True.intro⟩

theorem seat93_3888 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,8⟩) :
    Win n 13 (tr a (-9,4)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,4)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_2507 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2578 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_2589 fit),
    True.intro⟩

theorem seat93_3913 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 13 (tr a (-8,4)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3900 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3904 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3912 fit),
    True.intro⟩

theorem seat93_3914 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,7⟩) :
    Win n 13 (tr a (-6,3)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-6,3)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3823 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3826 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_3827 fit),
    True.intro⟩

theorem seat93_3922 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,5⟩) :
    Win n 13 (tr a (-8,3)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3855 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3856 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3885 fit),
    True.intro⟩

theorem seat93_3992 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,5⟩) :
    Win n 13 (tr a (-10,3)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,2)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3936 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3980 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3991 fit),
    True.intro⟩

theorem seat93_4005 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 13 (tr a (-8,4)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3900 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3904 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3912 fit),
    True.intro⟩

theorem seat93_4016 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,3,8⟩) :
    Win n 13 (tr a (-9,4)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,4)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4002 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4006 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4015 fit),
    True.intro⟩

theorem seat93_4050 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,7⟩) :
    Win n 13 (tr a (-1,4)) (tr a (-3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,5)) (t:=(-3,7)) (children:=[(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4040 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4048 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4049 fit),
    True.intro⟩

theorem seat93_4089 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 13 (tr a (-2,7)) (tr a (4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_280 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_504 fit),
    True.intro⟩

theorem seat93_4090 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 13 (tr a (-2,7)) (tr a (4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_195 fit),
    True.intro⟩

theorem seat93_4126 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,4,9⟩) :
    Win n 13 (tr a (-2,5)) (tr a (-1,9)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,5)) (t:=(-3,7)) (children:=[(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4040 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4048 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat93_4049 fit),
    True.intro⟩

theorem seat93_4129 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,8⟩) :
    Win n 13 (tr a (-2,7)) (tr a (-4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(1,8)) (children:=[(-1,5),(0,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_280 fit),
    link91 (d:=0) (m:=false) (c:=⟨-7,5,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_504 fit),
    True.intro⟩

theorem seat93_4130 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 13 (tr a (-2,7)) (tr a (-4,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,7)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_195 fit),
    True.intro⟩

theorem seat93_4153 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,4,8⟩) :
    Win n 13 (tr a (-2,6)) (tr a (-3,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=12) (u:=(-2,6)) (t:=(2,8)) (children:=[(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=1) (m:=false) (c:=⟨-7,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat92_113 fit),
    True.intro⟩

theorem seat93_4269 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,10⟩) :
    Win n 13 (tr a (-6,6)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-6,6)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_787 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,9⟩) g (by decide) (by decide) (fun _ fit=>seat93_817 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_976 fit),
    True.intro⟩

theorem seat93_4274 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,10⟩) :
    Win n 13 (tr a (-8,6)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3705 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3706 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3717 fit),
    True.intro⟩

theorem seat93_4280 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 13 (tr a (-10,6)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,5)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4275 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4276 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4279 fit),
    True.intro⟩

theorem seat93_4290 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,4,10⟩) :
    Win n 13 (tr a (-8,6)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,3,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3705 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3706 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3717 fit),
    True.intro⟩

theorem seat93_4295 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,5,6⟩) :
    Win n 13 (tr a (-6,4)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-6,4)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>highSeat91_1638 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4294 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat91_436 fit),
    True.intro⟩

theorem seat93_4296 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 13 (tr a (-8,4)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3900 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3904 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3912 fit),
    True.intro⟩

theorem seat93_4298 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,8⟩) :
    Win n 13 (tr a (-9,5)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,5)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,2,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4275 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4276 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_4279 fit),
    True.intro⟩

theorem seat93_4341 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,8⟩) :
    Win n 13 (tr a (-3,5)) (tr a (4,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-3,5)) (t:=(3,7)) (children:=[(-1,5),(-1,6),(0,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_76 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_78 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_89 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_95 fit),
    True.intro⟩

theorem seat93_4348 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 13 (tr a (-8,4)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3900 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3904 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3912 fit),
    True.intro⟩

theorem seat93_4367 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,5⟩) :
    Win n 13 (tr a (-10,4)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,3)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4349 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4363 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4366 fit),
    True.intro⟩

theorem seat93_4374 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,8⟩) :
    Win n 13 (tr a (-8,4)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,4)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,3,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3900 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,8⟩) g (by decide) (by decide) (fun _ fit=>seat93_3904 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3912 fit),
    True.intro⟩

theorem seat93_4384 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,6⟩) :
    Win n 13 (tr a (-6,2)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-6,2)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4378 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4382 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4383 fit),
    True.intro⟩

theorem seat93_4390 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,6⟩) :
    Win n 13 (tr a (-8,2)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4385 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4386 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4389 fit),
    True.intro⟩

theorem seat93_4392 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,6⟩) :
    Win n 13 (tr a (-9,3)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,3)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4349 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4363 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4366 fit),
    True.intro⟩

theorem seat93_4434 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,7⟩) :
    Win n 13 (tr a (-8,3)) (tr a (2,7)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3855 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3856 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3885 fit),
    True.intro⟩

theorem seat93_4435 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,7⟩) :
    Win n 13 (tr a (-6,2)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-6,2)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4378 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-6,3,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4382 fit),
    link91 (d:=1) (m:=false) (c:=⟨-8,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4383 fit),
    True.intro⟩

theorem seat93_4438 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,5,7⟩) :
    Win n 13 (tr a (-2,4)) (tr a (5,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,4)) (t:=(2,7)) (children:=[(-1,6),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_542 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,2,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_121 fit),
    True.intro⟩

theorem seat93_4445 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,5⟩) :
    Win n 13 (tr a (-8,2)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4385 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4386 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4389 fit),
    True.intro⟩

theorem seat93_4476 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,3,5⟩) :
    Win n 13 (tr a (-10,2)) (tr a (1,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,1)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4455 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4471 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4475 fit),
    True.intro⟩

theorem seat93_4489 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,5⟩) :
    Win n 13 (tr a (-8,3)) (tr a (4,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3855 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3856 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3885 fit),
    True.intro⟩

theorem seat93_4500 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,5⟩) :
    Win n 13 (tr a (-9,3)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,3)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4486 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4490 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,2,4⟩) g (by decide) (by decide) (fun _ fit=>seat93_4499 fit),
    True.intro⟩

theorem seat93_4512 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-7,5,8⟩) :
    Win n 13 (tr a (-2,5)) (tr a (5,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=12) (u:=(-2,5)) (t:=(4,7)) (children:=[(0,5),(1,5),(1,6)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=0) (m:=false) (c:=⟨-7,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_76 fit),
    link91 (d:=1) (m:=false) (c:=⟨-6,3,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_89 fit),
    link91 (d:=1) (m:=false) (c:=⟨-5,4,7⟩) g (by decide) (by decide) (fun _ fit=>seat92_191 fit),
    True.intro⟩

theorem seat93_4519 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,4,6⟩) :
    Win n 13 (tr a (-8,3)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,3)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3855 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3856 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3885 fit),
    True.intro⟩

theorem seat93_4530 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-6,6,6⟩) :
    Win n 13 (tr a (-6,1)) (tr a (3,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-5,2)) (t:=(3,6)) (children:=[(-1,4),(-1,5),(0,4),(1,5)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-4,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4523 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-5,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4528 fit),
    link91 (d:=0) (m:=false) (c:=⟨-6,4,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4378 fit),
    link91 (d:=1) (m:=false) (c:=⟨-7,5,6⟩) g (by decide) (by decide) (fun _ fit=>seat93_4529 fit),
    True.intro⟩

theorem seat93_4536 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-8,4,6⟩) :
    Win n 13 (tr a (-8,1)) (tr a (1,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,1)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4531 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4532 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4535 fit),
    True.intro⟩

theorem seat93_4538 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,6⟩) :
    Win n 13 (tr a (-9,2)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,2)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3936 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3980 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_3991 fit),
    True.intro⟩

theorem seat93_4550 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,5⟩) :
    Win n 13 (tr a (-9,3)) (tr a (2,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4385 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4386 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4389 fit),
    True.intro⟩

theorem seat93_4554 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,4,6⟩) :
    Win n 13 (tr a (-8,2)) (tr a (3,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-8,2)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-7,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4385 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4386 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4389 fit),
    True.intro⟩

theorem seat93_4558 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-9,3,6⟩) :
    Win n 13 (tr a (-9,1)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,1)) (t:=(1,5)) (children:=[(-1,2),(-1,4),(0,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,2,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4455 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-8,4,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4471 fit),
    link91 (d:=0) (m:=false) (c:=⟨-9,3,5⟩) g (by decide) (by decide) (fun _ fit=>seat93_4475 fit),
    True.intro⟩

theorem seat93_4587 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,7,13⟩) :
    Win n 13 (tr a (-4,8)) (tr a (4,6)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-4,8)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_3503 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_3511 fit),
    link91 (d:=0) (m:=false) (c:=⟨-10,5,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1283 fit),
    link91 (d:=1) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_3512 fit),
    True.intro⟩

theorem seat93_4588 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-10,7,12⟩) :
    Win n 13 (tr a (-4,8)) (tr a (4,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-4,8)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1262 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_1267 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_1325 fit),
    True.intro⟩

theorem seat93_4589 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-11,5,11⟩) :
    Win n 13 (tr a (-6,8)) (tr a (2,6)) (tr a (0,5)) := by
  apply checkedMove91 (k:=12) (u:=(-5,7)) (t:=(2,6)) (children:=[(-1,4),(-1,5),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-9,6,11⟩) g (by decide) (by decide) (fun _ fit=>seat93_2622 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-10,5,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3736 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_3737 fit),
    True.intro⟩

theorem seat93_4605 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-7,9)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-7,9)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4597 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4598 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4604 fit),
    True.intro⟩

theorem seat93_4606 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,5,13⟩) :
    Win n 13 (tr a (-7,9)) (tr a (3,5)) (tr a (0,4)) := by
  apply checkedMove91 (k:=12) (u:=(-6,8)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_2015 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,6,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2016 fit),
    link91 (d:=0) (m:=false) (c:=⟨-11,5,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_2033 fit),
    link91 (d:=1) (m:=false) (c:=⟨-10,4,10⟩) g (by decide) (by decide) (fun _ fit=>seat93_2045 fit),
    True.intro⟩

theorem seat93_4642 {n : ℕ} {a : ℤ} (g : Room91 n a ⟨-12,3,13⟩) :
    Win n 13 (tr a (-9,9)) (tr a (3,5)) (tr a (0,3)) := by
  apply checkedMove91 (k:=12) (u:=(-9,9)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)]) g (by decide) (by decide)
  exact ⟨
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4630 fit),
    link91 (d:=(-1)) (m:=false) (c:=⟨-11,4,13⟩) g (by decide) (by decide) (fun _ fit=>seat93_4636 fit),
    link91 (d:=1) (m:=false) (c:=⟨-11,2,12⟩) g (by decide) (by decide) (fun _ fit=>seat93_4641 fit),
    True.intro⟩

#print axioms seat93_4642

end OMA.S_oeis_a225551.SolUpper93
