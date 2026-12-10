module
public import SolLegacy04
@[expose] public section
namespace OMA.S_oeis_a225551.WestClock
open StraightTurn EvenWindow KnightRun SolCert
open EdgeBridge (After tr)
private theorem base0 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,4)) (tr a (2,0)) :=
  liftBudget (baseNode22 fit) (by decide : 7≤9)
private theorem base1 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,4)) (tr a (2,1)) :=
  liftBudget (baseNode58 fit) (by decide : 7≤9)
private theorem base2 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,4)) (tr a (2,2)) :=
  liftBudget (baseNode121 fit) (by decide : 8≤9)
private theorem base3 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,4)) (tr a (3,0)) :=
  liftBudget (baseNode122 fit) (by decide : 5≤9)
private theorem base4 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,4)) (tr a (3,1)) :=
  liftBudget (baseNode123 fit) (by decide : 7≤9)
private theorem base5 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,4)) (tr a (3,3)) :=
  liftBudget (baseNode145 fit) (by decide : 7≤9)
private theorem base6 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,4)) (tr a (4,0)) :=
  liftBudget (baseNode148 fit) (by decide : 5≤9)
private theorem base7 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,4)) (tr a (4,2)) :=
  liftBudget (baseNode163 fit) (by decide : 6≤9)
private theorem base8 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,4)) (tr a (4,3)) :=
  liftBudget (baseNode186 fit) (by decide : 7≤9)
private theorem base9 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,4)) (tr a (5,1)) :=
  liftBudget (baseNode187 fit) (by decide : 5≤9)
private theorem base10 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,4)) (tr a (5,2)) :=
  liftBudget (baseNode195 fit) (by decide : 6≤9)
private theorem base11 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,4)) (tr a (5,3)) :=
  liftBudget (baseNode201 fit) (by decide : 7≤9)
private theorem base12 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,4)) (tr a (6,0)) :=
  liftBudget (baseNode202 fit) (by decide : 2≤9)
private theorem base13 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,4)) (tr a (6,1)) :=
  liftBudget (baseNode211 fit) (by decide : 5≤9)
private theorem base14 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,4)) (tr a (6,2)) :=
  liftBudget (baseNode212 fit) (by decide : 4≤9)
private theorem base15 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,4)) (tr a (6,3)) :=
  liftBudget (baseNode213 fit) (by decide : 5≤9)
private theorem base16 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (2,0)) :=
  liftBudget (baseNode214 fit) (by decide : 7≤9)
private theorem base17 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (2,1)) :=
  liftBudget (baseNode215 fit) (by decide : 7≤9)
private theorem base18 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (2,2)) :=
  liftBudget (baseNode216 fit) (by decide : 8≤9)
private theorem base19 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (2,3)) :=
  baseNode276 fit
private theorem base20 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (3,0)) :=
  liftBudget (baseNode277 fit) (by decide : 5≤9)
private theorem base21 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (3,1)) :=
  liftBudget (baseNode278 fit) (by decide : 7≤9)
private theorem base22 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (3,2)) :=
  liftBudget (baseNode279 fit) (by decide : 8≤9)
private theorem base23 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (3,4)) :=
  baseNode367 fit
private theorem base24 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (4,0)) :=
  liftBudget (baseNode368 fit) (by decide : 5≤9)
private theorem base25 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (4,1)) :=
  liftBudget (baseNode373 fit) (by decide : 5≤9)
private theorem base26 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (4,3)) :=
  liftBudget (baseNode374 fit) (by decide : 7≤9)
private theorem base27 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (4,4)) :=
  baseNode428 fit
private theorem base28 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (5,0)) :=
  liftBudget (baseNode430 fit) (by decide : 4≤9)
private theorem base29 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (5,2)) :=
  liftBudget (baseNode431 fit) (by decide : 6≤9)
private theorem base30 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (5,3)) :=
  liftBudget (baseNode435 fit) (by decide : 8≤9)
private theorem base31 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (5,4)) :=
  baseNode453 fit
private theorem base32 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (6,1)) :=
  liftBudget (baseNode454 fit) (by decide : 4≤9)
private theorem base33 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (6,2)) :=
  liftBudget (baseNode455 fit) (by decide : 5≤9)
private theorem base34 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (6,3)) :=
  liftBudget (baseNode456 fit) (by decide : 7≤9)
private theorem base35 {n : ℕ} (a : ℤ) (fit : Fits n a baseBox) : Win n 9 (tr a (8,2)) (tr a (1,5)) (tr a (6,4)) :=
  baseNode477 fit
theorem openBase {n : ℕ} (a r f y : ℤ) (room : 1≤a ∧ a+10<n ∧ 11<n) (ro : r=4 ∨ r=5) (cell : 2≤f ∧ f≤6 ∧ 0≤y ∧ y<r ∧ f-1≠r-y) :
    Win n 9 (a+8,2) (a+1,r) (a+f,y) := by
  have fit : Fits n a baseBox := by simp [Fits,baseBox];omega
  obtain ⟨_,_,_,_,_⟩:=cell
  have ff : f=2 ∨ f=3 ∨ f=4 ∨ f=5 ∨ f=6 := by omega
  have yy : y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=4 := by omega
  rcases ro with rfl|rfl <;> rcases ff with rfl|rfl|rfl|rfl|rfl <;> rcases yy with rfl|rfl|rfl|rfl|rfl <;> first | omega | exact base0 a fit | exact base1 a fit | exact base2 a fit | exact base3 a fit | exact base4 a fit | exact base5 a fit | exact base6 a fit | exact base7 a fit | exact base8 a fit | exact base9 a fit | exact base10 a fit | exact base11 a fit | exact base12 a fit | exact base13 a fit | exact base14 a fit | exact base15 a fit | exact base16 a fit | exact base17 a fit | exact base18 a fit | exact base19 a fit | exact base20 a fit | exact base21 a fit | exact base22 a fit | exact base23 a fit | exact base24 a fit | exact base25 a fit | exact base26 a fit | exact base27 a fit | exact base28 a fit | exact base29 a fit | exact base30 a fit | exact base31 a fit | exact base32 a fit | exact base33 a fit | exact base34 a fit | exact base35 a fit
private theorem meet0 {n : ℕ} (a : ℤ) (fit : Fits n a meetBox) : After n 9 (tr a (0,2)) (tr a (0,4)) (tr a (-2,0)) :=
  fairAfter (k:=9) fit (0,2) (0,4) (-2,0) [(-3,0),(-2,1),(-1,0)] (by rfl) ⟨(liftBudget (meetNode5 fit) (by decide : 5≤9)),⟨(liftBudget (meetNode13 fit) (by decide : 5≤9)),⟨(liftBudget (meetNode15 fit) (by decide : 2≤9)),True.intro⟩⟩⟩
private theorem meet1 {n : ℕ} (a : ℤ) (fit : Fits n a meetBox) : After n 9 (tr a (0,2)) (tr a (0,4)) (tr a (-2,1)) :=
  fairAfter (k:=9) fit (0,2) (0,4) (-2,1) [(-3,0),(-3,2),(-2,0),(-1,0)] (by rfl) ⟨(liftBudget (meetNode5 fit) (by decide : 5≤9)),⟨(liftBudget (meetNode29 fit) (by decide : 6≤9)),⟨(liftBudget (meetNode32 fit) (by decide : 4≤9)),⟨(liftBudget (meetNode15 fit) (by decide : 2≤9)),True.intro⟩⟩⟩⟩
private theorem meet2 {n : ℕ} (a : ℤ) (fit : Fits n a meetBox) : After n 9 (tr a (0,2)) (tr a (0,4)) (tr a (-2,2)) :=
  fairAfter (k:=9) fit (0,2) (0,4) (-2,2) [(-3,2),(-3,3),(-2,1),(-2,3)] (by rfl) ⟨(liftBudget (meetNode29 fit) (by decide : 6≤9)),⟨(liftBudget (meetNode62 fit) (by decide : 7≤9)),⟨(liftBudget (meetNode13 fit) (by decide : 5≤9)),⟨(liftBudget (meetNode63 fit) (by decide : 5≤9)),True.intro⟩⟩⟩⟩
private theorem meet3 {n : ℕ} (a : ℤ) (fit : Fits n a meetBox) : After n 9 (tr a (0,2)) (tr a (0,4)) (tr a (-2,3)) :=
  fairAfter (k:=9) fit (0,2) (0,4) (-2,3) [(-3,2),(-3,3)] (by rfl) ⟨(liftBudget (meetNode29 fit) (by decide : 6≤9)),⟨(liftBudget (meetNode62 fit) (by decide : 7≤9)),True.intro⟩⟩
private theorem meet4 {n : ℕ} (a : ℤ) (fit : Fits n a meetBox) : After n 9 (tr a (0,2)) (tr a (0,4)) (tr a (-3,0)) :=
  fairAfter (k:=9) fit (0,2) (0,4) (-3,0) [(-4,1),(-2,0),(-2,1)] (by rfl) ⟨(liftBudget (meetNode69 fit) (by decide : 7≤9)),⟨(liftBudget (meetNode32 fit) (by decide : 4≤9)),⟨(liftBudget (meetNode13 fit) (by decide : 5≤9)),True.intro⟩⟩⟩
private theorem meet5 {n : ℕ} (a : ℤ) (fit : Fits n a meetBox) : After n 9 (tr a (0,2)) (tr a (0,4)) (tr a (-3,1)) :=
  fairAfter (k:=9) fit (0,2) (0,4) (-3,1) [(-4,1),(-4,2),(-3,0),(-3,2),(-2,0),(-2,1)] (by rfl) ⟨(liftBudget (meetNode69 fit) (by decide : 7≤9)),⟨(liftBudget (meetNode85 fit) (by decide : 6≤9)),⟨(liftBudget (meetNode5 fit) (by decide : 5≤9)),⟨(liftBudget (meetNode29 fit) (by decide : 6≤9)),⟨(liftBudget (meetNode32 fit) (by decide : 4≤9)),⟨(liftBudget (meetNode13 fit) (by decide : 5≤9)),True.intro⟩⟩⟩⟩⟩⟩
private theorem meet6 {n : ℕ} (a : ℤ) (fit : Fits n a meetBox) : After n 9 (tr a (0,2)) (tr a (0,4)) (tr a (-3,2)) :=
  fairAfter (k:=9) fit (0,2) (0,4) (-3,2) [(-4,1),(-4,2),(-4,3),(-3,3),(-2,1),(-2,3)] (by rfl) ⟨(liftBudget (meetNode69 fit) (by decide : 7≤9)),⟨(liftBudget (meetNode85 fit) (by decide : 6≤9)),⟨(liftBudget (meetNode111 fit) (by decide : 7≤9)),⟨(liftBudget (meetNode62 fit) (by decide : 7≤9)),⟨(liftBudget (meetNode13 fit) (by decide : 5≤9)),⟨(liftBudget (meetNode63 fit) (by decide : 5≤9)),True.intro⟩⟩⟩⟩⟩⟩
private theorem meet7 {n : ℕ} (a : ℤ) (fit : Fits n a meetBox) : After n 9 (tr a (0,2)) (tr a (0,4)) (tr a (-3,3)) :=
  fairAfter (k:=9) fit (0,2) (0,4) (-3,3) [(-4,2),(-4,3),(-3,2),(-2,3)] (by rfl) ⟨(liftBudget (meetNode85 fit) (by decide : 6≤9)),⟨(liftBudget (meetNode111 fit) (by decide : 7≤9)),⟨(liftBudget (meetNode29 fit) (by decide : 6≤9)),⟨(liftBudget (meetNode63 fit) (by decide : 5≤9)),True.intro⟩⟩⟩⟩
private theorem meet8 {n : ℕ} (a : ℤ) (fit : Fits n a meetBox) : After n 9 (tr a (0,2)) (tr a (0,5)) (tr a (-2,0)) :=
  fairAfter (k:=9) fit (0,2) (0,5) (-2,0) [(-3,0),(-3,1),(-2,1),(-1,0)] (by rfl) ⟨(liftBudget (meetNode114 fit) (by decide : 5≤9)),⟨(liftBudget (meetNode126 fit) (by decide : 7≤9)),⟨(liftBudget (meetNode130 fit) (by decide : 5≤9)),⟨(liftBudget (meetNode132 fit) (by decide : 2≤9)),True.intro⟩⟩⟩⟩
private theorem meet9 {n : ℕ} (a : ℤ) (fit : Fits n a meetBox) : After n 9 (tr a (0,2)) (tr a (0,5)) (tr a (-2,1)) :=
  fairAfter (k:=9) fit (0,2) (0,5) (-2,1) [(-3,0),(-3,1),(-2,0),(-2,2),(-1,0)] (by rfl) ⟨(liftBudget (meetNode114 fit) (by decide : 5≤9)),⟨(liftBudget (meetNode126 fit) (by decide : 7≤9)),⟨(liftBudget (meetNode133 fit) (by decide : 2≤9)),⟨(liftBudget (meetNode136 fit) (by decide : 6≤9)),⟨(liftBudget (meetNode132 fit) (by decide : 2≤9)),True.intro⟩⟩⟩⟩⟩
private theorem meet10 {n : ℕ} (a : ℤ) (fit : Fits n a meetBox) : After n 9 (tr a (0,2)) (tr a (0,5)) (tr a (-2,2)) :=
  fairAfter (k:=9) fit (0,2) (0,5) (-2,2) [(-3,1),(-3,3),(-2,1)] (by rfl) ⟨(liftBudget (meetNode126 fit) (by decide : 7≤9)),⟨(liftBudget (meetNode140 fit) (by decide : 8≤9)),⟨(liftBudget (meetNode130 fit) (by decide : 5≤9)),True.intro⟩⟩⟩
private theorem meet11 {n : ℕ} (a : ℤ) (fit : Fits n a meetBox) : After n 9 (tr a (0,2)) (tr a (0,5)) (tr a (-2,3)) :=
  fairAfter (k:=9) fit (0,2) (0,5) (-2,3) [(-3,3),(-3,4),(-2,2),(-2,4)] (by rfl) ⟨(liftBudget (meetNode140 fit) (by decide : 8≤9)),⟨(meetNode174 fit),⟨(liftBudget (meetNode136 fit) (by decide : 6≤9)),⟨(meetNode207 fit),True.intro⟩⟩⟩⟩
private theorem meet12 {n : ℕ} (a : ℤ) (fit : Fits n a meetBox) : After n 9 (tr a (0,2)) (tr a (0,5)) (tr a (-2,4)) :=
  fairAfter (k:=9) fit (0,2) (0,5) (-2,4) [(-3,3),(-3,4)] (by rfl) ⟨(liftBudget (meetNode140 fit) (by decide : 8≤9)),⟨(meetNode174 fit),True.intro⟩⟩
private theorem meet13 {n : ℕ} (a : ℤ) (fit : Fits n a meetBox) : After n 9 (tr a (0,2)) (tr a (0,5)) (tr a (-3,0)) :=
  fairAfter (k:=9) fit (0,2) (0,5) (-3,0) [(-4,0),(-3,1),(-2,0),(-2,1)] (by rfl) ⟨(liftBudget (meetNode210 fit) (by decide : 6≤9)),⟨(liftBudget (meetNode126 fit) (by decide : 7≤9)),⟨(liftBudget (meetNode133 fit) (by decide : 2≤9)),⟨(liftBudget (meetNode130 fit) (by decide : 5≤9)),True.intro⟩⟩⟩⟩
private theorem meet14 {n : ℕ} (a : ℤ) (fit : Fits n a meetBox) : After n 9 (tr a (0,2)) (tr a (0,5)) (tr a (-3,1)) :=
  fairAfter (k:=9) fit (0,2) (0,5) (-3,1) [(-4,0),(-4,2),(-3,0),(-2,0),(-2,1),(-2,2)] (by rfl) ⟨(liftBudget (meetNode210 fit) (by decide : 6≤9)),⟨(liftBudget (meetNode214 fit) (by decide : 8≤9)),⟨(liftBudget (meetNode114 fit) (by decide : 5≤9)),⟨(liftBudget (meetNode133 fit) (by decide : 2≤9)),⟨(liftBudget (meetNode130 fit) (by decide : 5≤9)),⟨(liftBudget (meetNode136 fit) (by decide : 6≤9)),True.intro⟩⟩⟩⟩⟩⟩
private theorem meet15 {n : ℕ} (a : ℤ) (fit : Fits n a meetBox) : After n 9 (tr a (0,2)) (tr a (0,5)) (tr a (-3,2)) :=
  fairAfter (k:=9) fit (0,2) (0,5) (-3,2) [(-4,2),(-4,3),(-3,1),(-3,3),(-2,1),(-2,2)] (by rfl) ⟨(liftBudget (meetNode214 fit) (by decide : 8≤9)),⟨(liftBudget (meetNode255 fit) (by decide : 8≤9)),⟨(liftBudget (meetNode126 fit) (by decide : 7≤9)),⟨(liftBudget (meetNode140 fit) (by decide : 8≤9)),⟨(liftBudget (meetNode130 fit) (by decide : 5≤9)),⟨(liftBudget (meetNode136 fit) (by decide : 6≤9)),True.intro⟩⟩⟩⟩⟩⟩
private theorem meet16 {n : ℕ} (a : ℤ) (fit : Fits n a meetBox) : After n 9 (tr a (0,2)) (tr a (0,5)) (tr a (-3,3)) :=
  fairAfter (k:=9) fit (0,2) (0,5) (-3,3) [(-4,2),(-4,3),(-4,4),(-3,4),(-2,2),(-2,4)] (by rfl) ⟨(liftBudget (meetNode214 fit) (by decide : 8≤9)),⟨(liftBudget (meetNode255 fit) (by decide : 8≤9)),⟨(meetNode329 fit),⟨(meetNode174 fit),⟨(liftBudget (meetNode136 fit) (by decide : 6≤9)),⟨(meetNode207 fit),True.intro⟩⟩⟩⟩⟩⟩
private theorem meet17 {n : ℕ} (a : ℤ) (fit : Fits n a meetBox) : After n 9 (tr a (0,2)) (tr a (0,5)) (tr a (-3,4)) :=
  fairAfter (k:=9) fit (0,2) (0,5) (-3,4) [(-4,3),(-4,4),(-3,3),(-2,4)] (by rfl) ⟨(liftBudget (meetNode255 fit) (by decide : 8≤9)),⟨(meetNode329 fit),⟨(liftBudget (meetNode140 fit) (by decide : 8≤9)),⟨(meetNode207 fit),True.intro⟩⟩⟩⟩
theorem openMeet {n : ℕ} (a r l y : ℤ) (room : 8≤a ∧ a+4<n ∧ 11<n) (ro : r=4 ∨ r=5) (lag : l= -2 ∨ l= -3) (row : 0≤y ∧ y<r) :
    After n 9 (a,2) (a,r) (a+l,y) := by
  have fit : Fits n a meetBox := by simp [Fits,meetBox];omega
  obtain ⟨_,_⟩:=row
  have yy : y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=4 := by omega
  rcases ro with rfl|rfl <;> rcases lag with rfl|rfl <;> rcases yy with rfl|rfl|rfl|rfl|rfl <;> first | omega | simpa [tr] using meet0 a fit | simpa [tr] using meet1 a fit | simpa [tr] using meet2 a fit | simpa [tr] using meet3 a fit | simpa [tr] using meet4 a fit | simpa [tr] using meet5 a fit | simpa [tr] using meet6 a fit | simpa [tr] using meet7 a fit | simpa [tr] using meet8 a fit | simpa [tr] using meet9 a fit | simpa [tr] using meet10 a fit | simpa [tr] using meet11 a fit | simpa [tr] using meet12 a fit | simpa [tr] using meet13 a fit | simpa [tr] using meet14 a fit | simpa [tr] using meet15 a fit | simpa [tr] using meet16 a fit | simpa [tr] using meet17 a fit
end OMA.S_oeis_a225551.WestClock
