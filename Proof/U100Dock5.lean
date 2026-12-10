import U100Book5Part00
import U100Book5Part01
import U100Book5Part02
import U100Book5Part03
import U96Top

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper96
open EdgeBridge (After tr)
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

private theorem room5_0_0 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (-1,7)) (tr a (-2,6)) (tr a (0,0)) := by
  exact checkedAfter91 (u:=(-1,7)) (t:=(-2,6)) (b:=(0,0)) (children:=[(-1,0),(-1,1),(0,1),(1,0),(1,1)]) room (by decide) ⟨(liftBudget (bookNode100_2455 room) (by decide : 14≤18)),⟨(liftBudget (bookNode100_2476 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_2525 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_2530 room) (by decide : 9≤18)),⟨(liftBudget (bookNode100_2647 room) (by decide : 16≤18)),True.intro⟩⟩⟩⟩⟩
private theorem room5_0_1 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (-1,7)) (tr a (-2,6)) (tr a (0,1)) := by
  exact checkedAfter91 (u:=(-1,7)) (t:=(-2,6)) (b:=(0,1)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) room (by decide) ⟨(liftBudget (bookNode100_2455 room) (by decide : 14≤18)),⟨(liftBudget (bookNode100_2476 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_2712 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_2713 room) (by decide : 8≤18)),⟨(liftBudget (bookNode100_2740 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_2530 room) (by decide : 9≤18)),⟨(liftBudget (bookNode100_2647 room) (by decide : 16≤18)),⟨(bookNode100_2859 room),True.intro⟩⟩⟩⟩⟩⟩⟩⟩
private theorem room5_0_2 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (-1,7)) (tr a (-2,6)) (tr a (0,2)) := by
  exact checkedAfter91 (u:=(-1,7)) (t:=(-2,6)) (b:=(0,2)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3),(1,1),(1,2)]) room (by decide) ⟨(liftBudget (bookNode100_2476 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_2712 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_2869 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_2525 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_3082 room) (by decide : 11≤18)),⟨(liftBudget (bookNode100_2647 room) (by decide : 16≤18)),⟨(bookNode100_2859 room),True.intro⟩⟩⟩⟩⟩⟩⟩
private theorem room5_0_3 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (-1,7)) (tr a (-2,6)) (tr a (0,3)) := by
  exact checkedAfter91 (u:=(-1,7)) (t:=(-2,6)) (b:=(0,3)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(1,2),(1,4)]) room (by decide) ⟨(liftBudget (bookNode100_2712 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_2869 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_3083 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_2740 room) (by decide : 10≤18)),⟨(bookNode100_2859 room),⟨(liftBudget (bookNode100_3295 room) (by decide : 12≤18)),True.intro⟩⟩⟩⟩⟩⟩
private theorem room5_0_4 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (-1,7)) (tr a (-2,6)) (tr a (0,4)) := by
  exact checkedAfter91 (u:=(-1,7)) (t:=(-2,6)) (b:=(0,4)) (children:=[(-1,3),(-1,4),(0,3),(0,5),(1,4),(1,5)]) room (by decide) ⟨(liftBudget (bookNode100_2869 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_3083 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_3082 room) (by decide : 11≤18)),⟨(liftBudget (bookNode100_3360 room) (by decide : 17≤18)),⟨(liftBudget (bookNode100_3295 room) (by decide : 12≤18)),⟨(liftBudget (bookNode100_3759 room) (by decide : 14≤18)),True.intro⟩⟩⟩⟩⟩⟩
private theorem room5_0_5 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (-1,7)) (tr a (-2,6)) (tr a (0,5)) := by
  exact checkedAfter91 (u:=(-1,7)) (t:=(-2,6)) (b:=(0,5)) (children:=[(-1,4),(1,4),(1,5)]) room (by decide) ⟨(liftBudget (bookNode100_3083 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_3295 room) (by decide : 12≤18)),⟨(liftBudget (bookNode100_3759 room) (by decide : 14≤18)),True.intro⟩⟩⟩
private theorem room5_1_0 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (0,7)) (tr a (-2,6)) (tr a (0,0)) := by
  exact checkedAfter91 (u:=(0,7)) (t:=(-2,6)) (b:=(0,0)) (children:=[(-1,0),(-1,1),(0,1),(1,0),(1,1)]) room (by decide) ⟨(liftBudget (bookNode100_3761 room) (by decide : 9≤18)),⟨(liftBudget (bookNode100_3766 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_3776 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_3778 room) (by decide : 9≤18)),⟨(liftBudget (bookNode100_3802 room) (by decide : 17≤18)),True.intro⟩⟩⟩⟩⟩
private theorem room5_1_1 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (0,7)) (tr a (-2,6)) (tr a (0,1)) := by
  exact checkedAfter91 (u:=(0,7)) (t:=(-2,6)) (b:=(0,1)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) room (by decide) ⟨(liftBudget (bookNode100_3761 room) (by decide : 9≤18)),⟨(liftBudget (bookNode100_3766 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_3844 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_3845 room) (by decide : 8≤18)),⟨(liftBudget (bookNode100_3849 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_3778 room) (by decide : 9≤18)),⟨(liftBudget (bookNode100_3802 room) (by decide : 17≤18)),⟨(liftBudget (bookNode100_3862 room) (by decide : 10≤18)),True.intro⟩⟩⟩⟩⟩⟩⟩⟩
private theorem room5_1_2 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (0,7)) (tr a (-2,6)) (tr a (0,2)) := by
  exact checkedAfter91 (u:=(0,7)) (t:=(-2,6)) (b:=(0,2)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3),(1,1),(1,2)]) room (by decide) ⟨(liftBudget (bookNode100_3766 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_3844 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_3863 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_3776 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_3887 room) (by decide : 11≤18)),⟨(liftBudget (bookNode100_3802 room) (by decide : 17≤18)),⟨(liftBudget (bookNode100_3862 room) (by decide : 10≤18)),True.intro⟩⟩⟩⟩⟩⟩⟩
private theorem room5_1_3 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (0,7)) (tr a (-2,6)) (tr a (0,3)) := by
  exact checkedAfter91 (u:=(0,7)) (t:=(-2,6)) (b:=(0,3)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(1,2),(1,4)]) room (by decide) ⟨(liftBudget (bookNode100_3844 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_3863 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_3888 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_3849 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_3862 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_3924 room) (by decide : 12≤18)),True.intro⟩⟩⟩⟩⟩⟩
private theorem room5_1_4 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (0,7)) (tr a (-2,6)) (tr a (0,4)) := by
  exact checkedAfter91 (u:=(0,7)) (t:=(-2,6)) (b:=(0,4)) (children:=[(-1,3),(-1,4),(0,3),(0,5),(1,4),(1,5)]) room (by decide) ⟨(liftBudget (bookNode100_3863 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_3888 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_3887 room) (by decide : 11≤18)),⟨(liftBudget (bookNode100_3926 room) (by decide : 16≤18)),⟨(liftBudget (bookNode100_3924 room) (by decide : 12≤18)),⟨(liftBudget (bookNode100_3997 room) (by decide : 17≤18)),True.intro⟩⟩⟩⟩⟩⟩
private theorem room5_1_5 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (0,7)) (tr a (-2,6)) (tr a (0,5)) := by
  exact checkedAfter91 (u:=(0,7)) (t:=(-2,6)) (b:=(0,5)) (children:=[(-1,4),(1,4),(1,5)]) room (by decide) ⟨(liftBudget (bookNode100_3888 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_3924 room) (by decide : 12≤18)),⟨(liftBudget (bookNode100_3997 room) (by decide : 17≤18)),True.intro⟩⟩⟩
private theorem room5_2_0 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (1,7)) (tr a (-2,6)) (tr a (0,0)) := by
  exact checkedAfter91 (u:=(1,7)) (t:=(-2,6)) (b:=(0,0)) (children:=[(-1,0),(-1,1),(0,1),(1,0),(1,1)]) room (by decide) ⟨(liftBudget (bookNode100_3999 room) (by decide : 9≤18)),⟨(liftBudget (bookNode100_4004 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_4014 room) (by decide : 14≤18)),⟨(liftBudget (bookNode100_4016 room) (by decide : 9≤18)),⟨(liftBudget (bookNode100_4102 room) (by decide : 12≤18)),True.intro⟩⟩⟩⟩⟩
private theorem room5_2_1 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (1,7)) (tr a (-2,6)) (tr a (0,1)) := by
  exact checkedAfter91 (u:=(1,7)) (t:=(-2,6)) (b:=(0,1)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) room (by decide) ⟨(liftBudget (bookNode100_3999 room) (by decide : 9≤18)),⟨(liftBudget (bookNode100_4004 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_4109 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_4110 room) (by decide : 7≤18)),⟨(liftBudget (bookNode100_4152 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_4016 room) (by decide : 9≤18)),⟨(liftBudget (bookNode100_4102 room) (by decide : 12≤18)),⟨(liftBudget (bookNode100_4155 room) (by decide : 10≤18)),True.intro⟩⟩⟩⟩⟩⟩⟩⟩
private theorem room5_2_2 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (1,7)) (tr a (-2,6)) (tr a (0,2)) := by
  exact checkedAfter91 (u:=(1,7)) (t:=(-2,6)) (b:=(0,2)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3),(1,1),(1,2)]) room (by decide) ⟨(liftBudget (bookNode100_4004 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_4109 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_4156 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_4014 room) (by decide : 14≤18)),⟨(liftBudget (bookNode100_4262 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_4102 room) (by decide : 12≤18)),⟨(liftBudget (bookNode100_4155 room) (by decide : 10≤18)),True.intro⟩⟩⟩⟩⟩⟩⟩
private theorem room5_2_3 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (1,7)) (tr a (-2,6)) (tr a (0,3)) := by
  exact checkedAfter91 (u:=(1,7)) (t:=(-2,6)) (b:=(0,3)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(1,2),(1,4)]) room (by decide) ⟨(liftBudget (bookNode100_4109 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_4156 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_4264 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_4152 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_4155 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_4299 room) (by decide : 11≤18)),True.intro⟩⟩⟩⟩⟩⟩
private theorem room5_2_4 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (1,7)) (tr a (-2,6)) (tr a (0,4)) := by
  exact checkedAfter91 (u:=(1,7)) (t:=(-2,6)) (b:=(0,4)) (children:=[(-1,3),(-1,4),(0,3),(0,5),(1,4),(1,5)]) room (by decide) ⟨(liftBudget (bookNode100_4156 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_4264 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_4262 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_4363 room) (by decide : 11≤18)),⟨(liftBudget (bookNode100_4299 room) (by decide : 11≤18)),⟨(liftBudget (bookNode100_4441 room) (by decide : 11≤18)),True.intro⟩⟩⟩⟩⟩⟩
private theorem room5_2_5 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (1,7)) (tr a (-2,6)) (tr a (0,5)) := by
  exact checkedAfter91 (u:=(1,7)) (t:=(-2,6)) (b:=(0,5)) (children:=[(-1,4),(1,4),(1,5)]) room (by decide) ⟨(liftBudget (bookNode100_4264 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_4299 room) (by decide : 11≤18)),⟨(liftBudget (bookNode100_4441 room) (by decide : 11≤18)),True.intro⟩⟩⟩
private theorem room5_3_0 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (2,7)) (tr a (-2,6)) (tr a (0,0)) := by
  exact checkedAfter91 (u:=(2,7)) (t:=(-2,6)) (b:=(0,0)) (children:=[(-1,0),(-1,1),(0,1),(1,0),(1,1)]) room (by decide) ⟨(liftBudget (bookNode100_4443 room) (by decide : 9≤18)),⟨(liftBudget (bookNode100_4448 room) (by decide : 10≤18)),⟨(bookNode100_4495 room),⟨(liftBudget (bookNode100_4497 room) (by decide : 8≤18)),⟨(liftBudget (bookNode100_4505 room) (by decide : 12≤18)),True.intro⟩⟩⟩⟩⟩
private theorem room5_3_1 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (2,7)) (tr a (-2,6)) (tr a (0,1)) := by
  exact checkedAfter91 (u:=(2,7)) (t:=(-2,6)) (b:=(0,1)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) room (by decide) ⟨(liftBudget (bookNode100_4443 room) (by decide : 9≤18)),⟨(liftBudget (bookNode100_4448 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_4607 room) (by decide : 15≤18)),⟨(liftBudget (bookNode100_4608 room) (by decide : 7≤18)),⟨(bookNode100_4618 room),⟨(liftBudget (bookNode100_4497 room) (by decide : 8≤18)),⟨(liftBudget (bookNode100_4505 room) (by decide : 12≤18)),⟨(liftBudget (bookNode100_4770 room) (by decide : 16≤18)),True.intro⟩⟩⟩⟩⟩⟩⟩⟩
private theorem room5_3_2 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (2,7)) (tr a (-2,6)) (tr a (0,2)) := by
  exact checkedAfter91 (u:=(2,7)) (t:=(-2,6)) (b:=(0,2)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3),(1,1),(1,2)]) room (by decide) ⟨(liftBudget (bookNode100_4448 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_4607 room) (by decide : 15≤18)),⟨(liftBudget (bookNode100_4774 room) (by decide : 10≤18)),⟨(bookNode100_4495 room),⟨(liftBudget (bookNode100_4778 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_4505 room) (by decide : 12≤18)),⟨(liftBudget (bookNode100_4770 room) (by decide : 16≤18)),True.intro⟩⟩⟩⟩⟩⟩⟩
private theorem room5_3_3 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (2,7)) (tr a (-2,6)) (tr a (0,3)) := by
  exact checkedAfter91 (u:=(2,7)) (t:=(-2,6)) (b:=(0,3)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(1,2),(1,4)]) room (by decide) ⟨(liftBudget (bookNode100_4607 room) (by decide : 15≤18)),⟨(liftBudget (bookNode100_4774 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_4780 room) (by decide : 10≤18)),⟨(bookNode100_4618 room),⟨(liftBudget (bookNode100_4770 room) (by decide : 16≤18)),⟨(liftBudget (bookNode100_5005 room) (by decide : 11≤18)),True.intro⟩⟩⟩⟩⟩⟩
private theorem room5_3_4 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (2,7)) (tr a (-2,6)) (tr a (0,4)) := by
  exact checkedAfter91 (u:=(2,7)) (t:=(-2,6)) (b:=(0,4)) (children:=[(-1,3),(-1,4),(0,3),(0,5),(1,4),(1,5)]) room (by decide) ⟨(liftBudget (bookNode100_4774 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_4780 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_4778 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_5045 room) (by decide : 11≤18)),⟨(liftBudget (bookNode100_5005 room) (by decide : 11≤18)),⟨(liftBudget (bookNode100_5050 room) (by decide : 11≤18)),True.intro⟩⟩⟩⟩⟩⟩
private theorem room5_3_5 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (2,7)) (tr a (-2,6)) (tr a (0,5)) := by
  exact checkedAfter91 (u:=(2,7)) (t:=(-2,6)) (b:=(0,5)) (children:=[(-1,4),(1,4),(1,5)]) room (by decide) ⟨(liftBudget (bookNode100_4780 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_5005 room) (by decide : 11≤18)),⟨(liftBudget (bookNode100_5050 room) (by decide : 11≤18)),True.intro⟩⟩⟩
private theorem room5_4_0 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (3,7)) (tr a (-2,6)) (tr a (0,0)) := by
  exact checkedAfter91 (u:=(3,7)) (t:=(-2,6)) (b:=(0,0)) (children:=[(-1,0),(-1,1),(0,1),(1,0),(1,1)]) room (by decide) ⟨(liftBudget (bookNode100_5052 room) (by decide : 9≤18)),⟨(liftBudget (bookNode100_5057 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_5065 room) (by decide : 9≤18)),⟨(liftBudget (bookNode100_5067 room) (by decide : 8≤18)),⟨(liftBudget (bookNode100_5076 room) (by decide : 12≤18)),True.intro⟩⟩⟩⟩⟩
private theorem room5_4_1 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (3,7)) (tr a (-2,6)) (tr a (0,1)) := by
  exact checkedAfter91 (u:=(3,7)) (t:=(-2,6)) (b:=(0,1)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)]) room (by decide) ⟨(liftBudget (bookNode100_5052 room) (by decide : 9≤18)),⟨(liftBudget (bookNode100_5057 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_5085 room) (by decide : 11≤18)),⟨(liftBudget (bookNode100_5086 room) (by decide : 7≤18)),⟨(bookNode100_5100 room),⟨(liftBudget (bookNode100_5067 room) (by decide : 8≤18)),⟨(liftBudget (bookNode100_5076 room) (by decide : 12≤18)),⟨(liftBudget (bookNode100_5133 room) (by decide : 12≤18)),True.intro⟩⟩⟩⟩⟩⟩⟩⟩
private theorem room5_4_2 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (3,7)) (tr a (-2,6)) (tr a (0,2)) := by
  exact checkedAfter91 (u:=(3,7)) (t:=(-2,6)) (b:=(0,2)) (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3),(1,1),(1,2)]) room (by decide) ⟨(liftBudget (bookNode100_5057 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_5085 room) (by decide : 11≤18)),⟨(liftBudget (bookNode100_5137 room) (by decide : 11≤18)),⟨(liftBudget (bookNode100_5065 room) (by decide : 9≤18)),⟨(liftBudget (bookNode100_5141 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_5076 room) (by decide : 12≤18)),⟨(liftBudget (bookNode100_5133 room) (by decide : 12≤18)),True.intro⟩⟩⟩⟩⟩⟩⟩
private theorem room5_4_3 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (3,7)) (tr a (-2,6)) (tr a (0,3)) := by
  exact checkedAfter91 (u:=(3,7)) (t:=(-2,6)) (b:=(0,3)) (children:=[(-1,2),(-1,3),(-1,4),(0,2),(1,2),(1,4)]) room (by decide) ⟨(liftBudget (bookNode100_5085 room) (by decide : 11≤18)),⟨(liftBudget (bookNode100_5137 room) (by decide : 11≤18)),⟨(liftBudget (bookNode100_5149 room) (by decide : 10≤18)),⟨(bookNode100_5100 room),⟨(liftBudget (bookNode100_5133 room) (by decide : 12≤18)),⟨(liftBudget (bookNode100_5165 room) (by decide : 11≤18)),True.intro⟩⟩⟩⟩⟩⟩
private theorem room5_4_4 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (3,7)) (tr a (-2,6)) (tr a (0,4)) := by
  exact checkedAfter91 (u:=(3,7)) (t:=(-2,6)) (b:=(0,4)) (children:=[(-1,3),(-1,4),(0,3),(0,5),(1,4),(1,5)]) room (by decide) ⟨(liftBudget (bookNode100_5137 room) (by decide : 11≤18)),⟨(liftBudget (bookNode100_5149 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_5141 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_5166 room) (by decide : 11≤18)),⟨(liftBudget (bookNode100_5165 room) (by decide : 11≤18)),⟨(liftBudget (bookNode100_5172 room) (by decide : 11≤18)),True.intro⟩⟩⟩⟩⟩⟩
private theorem room5_4_5 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : After n 18 (tr a (3,7)) (tr a (-2,6)) (tr a (0,5)) := by
  exact checkedAfter91 (u:=(3,7)) (t:=(-2,6)) (b:=(0,5)) (children:=[(-1,4),(1,4),(1,5)]) room (by decide) ⟨(liftBudget (bookNode100_5149 room) (by decide : 10≤18)),⟨(liftBudget (bookNode100_5165 room) (by decide : 11≤18)),⟨(liftBudget (bookNode100_5172 room) (by decide : 11≤18)),True.intro⟩⟩⟩
theorem westDock5_100 {n : ℕ} {a i y : ℤ} (room : Room91 n a ⟨-4,8,14⟩)
    (dx : -1≤i ∧ i≤3) (byy : 0≤y ∧ y≤5) : After n 18 (tr a (i,7)) (tr a (-2,6)) (tr a (0,y)) := by
  have xi : i=-1 ∨ i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  have yi : y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5 := by omega
  rcases xi with rfl|rfl|rfl|rfl|rfl <;> rcases yi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact room5_0_0 room
  · exact room5_0_1 room
  · exact room5_0_2 room
  · exact room5_0_3 room
  · exact room5_0_4 room
  · exact room5_0_5 room
  · exact room5_1_0 room
  · exact room5_1_1 room
  · exact room5_1_2 room
  · exact room5_1_3 room
  · exact room5_1_4 room
  · exact room5_1_5 room
  · exact room5_2_0 room
  · exact room5_2_1 room
  · exact room5_2_2 room
  · exact room5_2_3 room
  · exact room5_2_4 room
  · exact room5_2_5 room
  · exact room5_3_0 room
  · exact room5_3_1 room
  · exact room5_3_2 room
  · exact room5_3_3 room
  · exact room5_3_4 room
  · exact room5_3_5 room
  · exact room5_4_0 room
  · exact room5_4_1 room
  · exact room5_4_2 room
  · exact room5_4_3 room
  · exact room5_4_4 room
  · exact room5_4_5 room

#print axioms westDock5_100
end OMA.S_oeis_a225551.SolUpper100
