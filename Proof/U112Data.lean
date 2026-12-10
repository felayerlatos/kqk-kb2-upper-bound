import U112Curtain

namespace OMA.S_oeis_a225551.SolUpper112
open SolUpper110 SolUpper111
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def recutAfter112 : P → Plan112 0 := branches112 [((-1,-1),.land .north 761),((-1,0),.land .north 716),((0,-1),.land .north 567),((0,1),.land .north 456),((1,0),.land .north 313),((1,1),.land .north 255)]
def latePlan112 : Plan112 2 := .step (-1,5) (1,-2) (branches112 [((-1,-1),.step (-2,4) (1,-2) (branches112 [((-2,-1),.land .north 586),((-2,0),.land .north 543),((0,0),.land .north 151)])),((-1,1),.land .north 537),((0,1),.land .north 331)])
def curtainData112 (j : ℤ) (d : P) : P → Plan112 1 :=
  match j,d with
  | -1,(-1,0) =>
    branches112 [((-2,0),.land .west 1066),((-2,1),.land .west 1022),((0,1),.land .west 1013)]
  | -1,(-1,1) =>
    branches112 [((-2,0),.land .west 1065),((-2,2),.land .west 939),((-1,2),.land .west 931)]
  | -1,(0,1) =>
    branches112 [((-1,0),.land .west 1061),((-1,2),.land .west 932),((0,2),.land .west 924)]
  | -1,(1,0) =>
    branches112 [((0,0),.step (-1,4) (3,-1) (branches112 [((-1,0),.land .west 1020),((-1,1),.land .west 935),((0,1),.land .west 927),((1,0),.land .west 1011)])),((0,1),.step (-1,5) (1,-1) (branches112 [((-1,0),.land .west 1061),((-1,2),.land .west 932),((0,2),.land .west 924)])),((2,1),.step (0,4) (3,-1) (branches112 [((1,0),.land .west 1014),((1,2),.land .west 788),((2,2),.land .west 783)]))]
  | -1,(1,1) =>
    branches112 [((0,0),.land .west 1059),((0,2),.land .west 925),((1,2),.land .west 921)]
  | 0,(-1,0) =>
    branches112 [((-2,0),.land .west 1071),((-2,1),.land .west 1030),((0,1),.land .west 1016)]
  | 0,(-1,1) =>
    branches112 [((-2,0),.land .west 1070),((-2,2),.land .west 949),((-1,2),.land .west 938)]
  | 0,(0,1) =>
    branches112 [((-1,0),.land .west 1065),((-1,2),.land .west 939),((0,2),.land .west 931)]
  | 0,(1,0) =>
    branches112 [((0,0),.land .west 1062),((0,1),.land .west 1017),((2,1),.land .west 1010)]
  | 0,(1,1) =>
    branches112 [((0,0),.land .west 1061),((0,2),.land .west 932),((1,2),.land .west 924)]
  | 1,(-1,0) =>
    branches112 [((-2,0),.land .west 1075),((-2,1),.land .west 1038),((0,1),.land .west 1021)]
  | 1,(-1,1) =>
    branches112 [((-2,0),.land .west 1074),((-2,2),.land .west 964),((-1,2),.land .west 948)]
  | 1,(0,1) =>
    branches112 [((-1,0),.land .west 1070),((-1,2),.land .west 949),((0,2),.land .west 938)]
  | 1,(1,0) =>
    branches112 [((0,0),.land .west 1066),((0,1),.land .west 1022),((2,1),.land .west 1013)]
  | 1,(1,1) =>
    branches112 [((0,0),.land .west 1065),((0,2),.land .west 939),((1,2),.land .west 931)]
  | _,_ => branches112 []
def seamRows112 : List (ℤ × ℤ × Plan112 3) := [
  ⟨-1,1,.step (-1,5) (1,-2) (branches112 [((-1,-1),.step (-2,4) (1,-2) (branches112 [((-2,-1),.land .north 586),((-2,0),.land .north 543),((0,0),.land .north 151)])),((-1,1),.land .north 537),((0,1),.land .north 331)])⟩,
  ⟨-1,2,.step (-1,5) (2,-1) (branches112 [((-1,0),.land .north 586),((-1,1),.land .north 543),((1,1),.land .north 151)])⟩,
  ⟨-1,3,.step (-1,4) (3,4) (branches112 [((-1,-1),.land .north 594),((-1,1),.land .north 500),((0,-1),.land .north 389),((1,-1),.land .north 191),((1,0),.land .north 159),((1,1),.land .north 129)])⟩,
  ⟨-1,5,.step (0,4) (5,4) (branches112 [((-1,-1),.step (0,4) (-2,-3) (branches112 [((-1,0),.land .north 720),((0,-2),.step (-1,3) (-2,-3) (branches112 [((-1,-1),.land .north 527),((1,-2),.land .north 176),((1,-1),.land .north 144)])),((0,0),.land .north 521)])),((-1,0),.step (0,4) (-2,-3) (branches112 [((-1,-1),.land .north 764),((-1,1),.land .north 664),((0,0),.land .north 521),((0,1),.land .north 460)])),((-1,1),.step (0,4) (0,-1) (branches112 [((-2,0),.land .west 1032),((-2,2),.land .west 814),((-1,2),.land .west 799)])),((0,1),.land .north 504),((1,-1),.step (0,4) (-1,-2) (branches112 [((0,0),.land .north 527),((2,-1),.land .north 176),((2,0),.land .north 144)])),((1,1),.step (1,3) (5,4) (branches112 [((0,0),.land .north 698),((0,1),.land .north 641),((2,0),.land .north 294)]))])⟩,
  ⟨-1,6,.step (-1,4) (6,4) (branches112 [((-1,-1),.step (-1,4) (-1,-3) (branches112 [((-2,-1),.land .north 768),((-2,0),.land .north 726),((0,-1),.land .north 373),((0,0),.land .north 326)])),((-1,0),.step (-1,4) (0,-2) (branches112 [((-2,-1),.land .north 771),((-2,1),.land .north 675),((-1,1),.land .north 475)])),((-1,1),.step (-1,4) (0,-2) (branches112 [((-2,1),.land .north 675),((-2,2),.land .north 619),((-1,0),.land .north 532),((-1,2),.land .north 420)])),((0,-1),.step (-1,4) (-1,-3) (branches112 [((0,0),.land .north 326),((1,-2),.step (0,3) (-1,-3) (branches112 [((0,-1),.land .north 527),((2,-2),.land .north 176),((2,-1),.land .north 144)])),((1,0),.step (-1,4) (2,-3) (branches112 [((0,0),.land .north 338),((0,1),.land .north 283),((1,-1),.land .north 184),((1,1),.land .north 120)]))])),((0,1),.step (-1,4) (1,-1) (branches112 [((-1,0),.land .north 538),((-1,2),.land .north 425),((0,2),.land .north 223)])),((1,0),.step (-1,4) (3,1) (branches112 [((0,-1),.land .north 387),((0,0),.land .north 345),((2,-1),.land .north 73)])),((1,1),.step (-1,4) (2,4) (branches112 [((0,0),.land .north 341),((0,1),.land .north 287),((1,0),.land .north 154),((1,2),.land .north 97)]))])⟩,
  ⟨-1,7,.step (-1,5) (2,-1) (branches112 [((-1,0),.land .north 586),((-1,1),.land .north 543),((1,1),.land .north 151)])⟩,
  ⟨-1,8,.step (-1,5) (3,-1) (branches112 [((-1,0),.land .north 591),((-1,1),.step (-1,5) (0,-1) (branches112 [((-2,0),.land .west 1065),((-2,2),.land .west 939),((-1,2),.land .west 931)])),((0,1),.land .north 343),((1,0),.land .north 188)])⟩,
  ⟨0,1,.step (0,5) (1,-2) (branches112 [((-1,-1),.step (-1,4) (1,-2) (branches112 [((-2,-1),.land .north 776),((-2,0),.land .north 735),((0,0),.land .north 332)])),((-1,1),.land .north 730),((0,1),.land .north 531)])⟩,
  ⟨0,2,.step (0,5) (2,-1) (branches112 [((-1,0),.land .north 776),((-1,1),.land .north 735),((1,1),.land .north 332)])⟩,
  ⟨0,3,.step (0,5) (-2,-1) (branches112 [((-1,1),.land .north 721),((1,0),.land .north 366),((1,1),.land .north 316)])⟩,
  ⟨0,5,.step (0,5) (-1,-2) (branches112 [((0,1),.land .north 526),((1,-1),.step (0,4) (-1,-2) (branches112 [((0,0),.land .north 527),((2,-1),.land .north 176),((2,0),.land .north 144)])),((1,1),.land .north 322)])⟩,
  ⟨0,6,.step (0,5) (0,-2) (branches112 [((-1,0),.land .north 768),((-1,1),.land .north 726),((1,0),.land .north 373),((1,1),.land .north 326)])⟩,
  ⟨0,7,.step (0,5) (2,-1) (branches112 [((-1,0),.land .north 776),((-1,1),.land .north 735),((1,1),.land .north 332)])⟩,
  ⟨0,8,.step (0,5) (3,-1) (branches112 [((-1,0),.land .west 1067),((-1,1),.land .west 1023),((0,1),.land .north 543),((1,0),.land .north 381)])⟩,
  ⟨1,3,.step (1,5) (-2,-1) (branches112 [((-1,1),.land .north 884),((1,0),.land .north 564),((1,1),.land .north 515)])⟩,
  ⟨1,5,.step (1,5) (-1,-2) (branches112 [((0,1),.land .north 720),((1,-1),.step (0,4) (-1,-2) (branches112 [((0,0),.land .north 527),((2,-1),.land .north 176),((2,0),.land .north 144)])),((1,1),.land .north 521)])⟩,
  ⟨1,6,.step (1,5) (0,-2) (branches112 [((-1,0),.step (0,4) (0,-2) (branches112 [((-2,-1),.land .west 1070),((-2,1),.land .west 949),((-1,1),.land .north 672)])),((-1,1),.step (1,4) (0,-2) (branches112 [((-2,1),.land .west 964),((-2,2),.land .west 838),((-1,0),.land .west 1029),((-1,2),.land .west 811)])),((1,0),.land .north 574),((1,1),.land .north 526)])⟩,
  ⟨1,7,.step (1,5) (2,-1) (branches112 [((-1,0),.land .west 1071),((-1,1),.land .west 1030),((1,1),.land .north 532)])⟩,
  ⟨1,8,.step (1,5) (3,-1) (branches112 [((-1,0),.land .west 1072),((-1,1),.land .west 1031),((0,1),.land .north 735),((1,0),.land .north 581)])⟩]

def seamPairs112 : List (ℤ × ℤ) := seamRows112.map (fun p=>(p.1,p.2.1))

def checkSeam112 : Bool :=
  seamRows112.all fun z => audit112 3 8 (2*z.2.1-6)
    (z.1,5) (z.2.1,4) zero110 z.2.2

def checkCurtain112 : Bool :=
  ([-1,0,1]:List ℤ).all fun j => first112.all fun d =>
    checkMenu112 (j,5) (settle112 d) d
      (fun f=>audit112 1 (-2) 9 (j,5) (settle112 d) f (curtainData112 j d f))

def checkAll112 : Bool :=
  checkMenu112 (0,4) (-3,3) zero110 (fun f=>audit112 0 6 (-1) (0,4) (-3,3) f (recutAfter112 f)) &&
  audit112 2 8 0 (-1,5) (1,4) zero110 latePlan112 &&
  checkCurtain112 && checkSeam112

/-- The native computation checks only the new short bridges against
the already-proved upper111 axis book. No database is regenerated. -/
theorem packed112 : checkAll112=true := by native_decide

theorem verifiedRecut112 :
    checkMenu112 (0,4) (-3,3) zero110
      (fun f=>audit112 0 6 (-1) (0,4) (-3,3) f (recutAfter112 f))=true := by
  have h := packed112
  simp only [checkAll112,Bool.and_eq_true] at h
  exact h.1.1.1

theorem verifiedLate112 : audit112 2 8 0 (-1,5) (1,4) zero110 latePlan112=true := by
  have h := packed112
  simp only [checkAll112,Bool.and_eq_true] at h
  exact h.1.1.2

theorem verifiedCurtain112 {j : ℤ} (lag : j∈([-1,0,1]:List ℤ)) {d : P} (f : d∈first112) :
    checkMenu112 (j,5) (settle112 d) d
      (fun z=>audit112 1 (-2) 9 (j,5) (settle112 d) z (curtainData112 j d z))=true := by
  have h := packed112
  simp only [checkAll112,Bool.and_eq_true] at h
  have check := h.1.2
  unfold checkCurtain112 at check
  exact List.all_eq_true.mp (List.all_eq_true.mp check j lag) d f

theorem verifiedSeam112 {j c : ℤ} (h : (j,c)∈seamPairs112) :
    ∃ z : Plan112 3, audit112 3 8 (2*c-6) (j,5) (c,4) zero110 z=true := by
  obtain ⟨⟨aj,ac,z⟩,loc,eq⟩ := List.mem_map.mp h
  have checked := packed112
  simp only [checkAll112,Bool.and_eq_true] at checked
  have k := List.all_eq_true.mp (show checkSeam112=true from checked.2) (aj,ac,z) loc
  simp only [Prod.mk.injEq] at eq
  rcases eq with ⟨rfl,rfl⟩
  exact ⟨z,k⟩

#print axioms packed112
#print axioms verifiedSeam112
end OMA.S_oeis_a225551.SolUpper112
