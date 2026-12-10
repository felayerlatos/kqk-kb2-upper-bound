import PocketData
import Follow
namespace OMA.S_oeis_a225551.SouthSupport
open CornerFringe StraightTurn
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def Valid (a b : ℕ) := ∀ i, a ≤ i → i < b → leafOK row count i=true
private theorem rangeOK {a b : ℕ} (h : (List.range (b-a)).all (fun j => leafOK row count (a+j))=true) : Valid a b := by
  simp only [List.all_eq_true,List.mem_range] at h
  intro i lo hi
  have hh:=h (i-a) (by omega)
  rwa [show a+(i-a)=i by omega] at hh
private theorem both {a b c : ℕ} (l : Valid a b) (r : Valid b c) : Valid a c := by
  intro i lo hi
  by_cases p : i<b
  · exact l i lo p
  · exact r i (by omega) hi
private theorem block0 : Valid 0 32 := rangeOK (by decide +kernel)
private theorem block32 : Valid 32 64 := rangeOK (by decide +kernel)
private theorem block64 : Valid 64 96 := rangeOK (by decide +kernel)
private theorem block96 : Valid 96 128 := rangeOK (by decide +kernel)
private theorem block128 : Valid 128 160 := rangeOK (by decide +kernel)
private theorem block160 : Valid 160 192 := rangeOK (by decide +kernel)
private theorem block192 : Valid 192 224 := rangeOK (by decide +kernel)
private theorem block224 : Valid 224 256 := rangeOK (by decide +kernel)
private theorem block256 : Valid 256 288 := rangeOK (by decide +kernel)
private theorem block288 : Valid 288 320 := rangeOK (by decide +kernel)
private theorem block320 : Valid 320 352 := rangeOK (by decide +kernel)
private theorem block352 : Valid 352 384 := rangeOK (by decide +kernel)
private theorem block384 : Valid 384 416 := rangeOK (by decide +kernel)
private theorem block416 : Valid 416 448 := rangeOK (by decide +kernel)
private theorem block448 : Valid 448 480 := rangeOK (by decide +kernel)
private theorem block480 : Valid 480 512 := rangeOK (by decide +kernel)
private theorem block512 : Valid 512 544 := rangeOK (by decide +kernel)
private theorem block544 : Valid 544 576 := rangeOK (by decide +kernel)
private theorem block576 : Valid 576 608 := rangeOK (by decide +kernel)
private theorem block608 : Valid 608 640 := rangeOK (by decide +kernel)
private theorem block640 : Valid 640 672 := rangeOK (by decide +kernel)
private theorem block672 : Valid 672 704 := rangeOK (by decide +kernel)
private theorem block704 : Valid 704 736 := rangeOK (by decide +kernel)
private theorem block736 : Valid 736 768 := rangeOK (by decide +kernel)
private theorem block768 : Valid 768 800 := rangeOK (by decide +kernel)
private theorem block800 : Valid 800 832 := rangeOK (by decide +kernel)
private theorem block832 : Valid 832 864 := rangeOK (by decide +kernel)
private theorem block864 : Valid 864 896 := rangeOK (by decide +kernel)
private theorem block896 : Valid 896 928 := rangeOK (by decide +kernel)
private theorem block928 : Valid 928 960 := rangeOK (by decide +kernel)
private theorem block960 : Valid 960 992 := rangeOK (by decide +kernel)
private theorem block992 : Valid 992 1024 := rangeOK (by decide +kernel)
private theorem block1024 : Valid 1024 1056 := rangeOK (by decide +kernel)
private theorem block1056 : Valid 1056 1088 := rangeOK (by decide +kernel)
private theorem block1088 : Valid 1088 1120 := rangeOK (by decide +kernel)
private theorem block1120 : Valid 1120 1152 := rangeOK (by decide +kernel)
private theorem block1152 : Valid 1152 1184 := rangeOK (by decide +kernel)
private theorem block1184 : Valid 1184 1216 := rangeOK (by decide +kernel)
private theorem block1216 : Valid 1216 1248 := rangeOK (by decide +kernel)
private theorem block1248 : Valid 1248 1280 := rangeOK (by decide +kernel)
private theorem block1280 : Valid 1280 1312 := rangeOK (by decide +kernel)
private theorem block1312 : Valid 1312 1344 := rangeOK (by decide +kernel)
private theorem block1344 : Valid 1344 1376 := rangeOK (by decide +kernel)
private theorem block1376 : Valid 1376 1408 := rangeOK (by decide +kernel)
private theorem block1408 : Valid 1408 1440 := rangeOK (by decide +kernel)
private theorem block1440 : Valid 1440 1472 := rangeOK (by decide +kernel)
private theorem block1472 : Valid 1472 1504 := rangeOK (by decide +kernel)
private theorem block1504 : Valid 1504 1536 := rangeOK (by decide +kernel)
private theorem block1536 : Valid 1536 1568 := rangeOK (by decide +kernel)
private theorem block1568 : Valid 1568 1600 := rangeOK (by decide +kernel)
private theorem block1600 : Valid 1600 1632 := rangeOK (by decide +kernel)
private theorem block1632 : Valid 1632 1664 := rangeOK (by decide +kernel)
private theorem block1664 : Valid 1664 1696 := rangeOK (by decide +kernel)
private theorem block1696 : Valid 1696 1728 := rangeOK (by decide +kernel)
private theorem block1728 : Valid 1728 1760 := rangeOK (by decide +kernel)
private theorem block1760 : Valid 1760 1792 := rangeOK (by decide +kernel)
private theorem block1792 : Valid 1792 1824 := rangeOK (by decide +kernel)
private theorem block1824 : Valid 1824 1856 := rangeOK (by decide +kernel)
private theorem block1856 : Valid 1856 1888 := rangeOK (by decide +kernel)
private theorem block1888 : Valid 1888 1920 := rangeOK (by decide +kernel)
private theorem block1920 : Valid 1920 1952 := rangeOK (by decide +kernel)
private theorem block1952 : Valid 1952 1984 := rangeOK (by decide +kernel)
private theorem block1984 : Valid 1984 2016 := rangeOK (by decide +kernel)
private theorem block2016 : Valid 2016 2048 := rangeOK (by decide +kernel)
private theorem block2048 : Valid 2048 2080 := rangeOK (by decide +kernel)
private theorem block2080 : Valid 2080 2112 := rangeOK (by decide +kernel)
private theorem block2112 : Valid 2112 2144 := rangeOK (by decide +kernel)
private theorem block2144 : Valid 2144 2176 := rangeOK (by decide +kernel)
private theorem block2176 : Valid 2176 2208 := rangeOK (by decide +kernel)
private theorem block2208 : Valid 2208 2240 := rangeOK (by decide +kernel)
private theorem block2240 : Valid 2240 2272 := rangeOK (by decide +kernel)
private theorem checked : ∀ i<count, leafOK row count i=true := by
  have h : Valid 0 count := (both (both (both (both (both (both (both block0 block32) (both block64 block96)) (both (both block128 block160) (both block192 block224))) (both (both (both block256 block288) (both block320 block352)) (both (both block384 block416) (both block448 block480)))) (both (both (both (both block512 block544) (both block576 block608)) (both (both block640 block672) (both block704 block736))) (both (both (both block768 block800) (both block832 block864)) (both (both block896 block928) (both block960 block992))))) (both (both (both (both (both block1024 block1056) (both block1088 block1120)) (both (both block1152 block1184) (both block1216 block1248))) (both (both (both block1280 block1312) (both block1344 block1376)) (both (both block1408 block1440) (both block1472 block1504)))) (both (both (both (both block1536 block1568) (both block1600 block1632)) (both (both block1664 block1696) (both block1728 block1760))) (both (both (both block1792 block1824) (both block1856 block1888)) (both (both block1920 block1952) (both block1984 block2016)))))) (both (both (both block2048 block2080) (both block2112 block2144)) (both (both block2176 block2208) block2240)))
  intro i hi; exact h i (by omega) hi
def Shape (c r : ℤ) : Prop := (c=2 ∧ r=5) ∨ (c=3 ∧ r=6) ∨ (c=3 ∧ r=7) ∨ (c=4 ∧ r=7) ∨ (c=4 ∧ r=8) ∨ (c=4 ∧ r=9)
private def Entry (c r x y : ℤ) (i : ℕ) : Prop :=
  i<count ∧ (row i).w=(c+3,2) ∧ (row i).q=(c,r) ∧ (row i).b=(x,y) ∧ (row i).d ≤ (2*c+1).toNat
private instance {c r x y i} : Decidable (Entry c r x y i) := by unfold Entry;infer_instance
private def idsshape2_5 (k : ℕ) := (if k < 5 then (if k < 2 then (if k < 1 then 6 else 13) else (if k < 3 then 14 else (if k < 4 then 0 else 24))) else (if k < 7 then (if k < 6 then 42 else 60) else (if k < 8 then 66 else (if k < 9 then 73 else 0))))
private theorem shape2_5 {f g : ℤ} (cell : Cell 2 5 f g) : ∃ i, Entry 2 5 f g i := by
  use idsshape2_5 (f.toNat*5+g.toNat)
  obtain ⟨hl,hh,yl,yh,diag⟩:=cell
  interval_cases f <;> interval_cases g <;> first | omega | decide +kernel
private def idsshape3_6 (k : ℕ) := (if k < 9 then (if k < 4 then (if k < 2 then (if k < 1 then 79 else 85) else (if k < 3 then 90 else 0)) else (if k < 6 then (if k < 5 then 98 else 111) else (if k < 7 then 117 else (if k < 8 then 131 else 160)))) else (if k < 13 then (if k < 11 then (if k < 10 then 168 else 0) else (if k < 12 then 205 else 208)) else (if k < 15 then (if k < 14 then 243 else 265) else (if k < 16 then 275 else (if k < 17 then 324 else 0)))))
private theorem shape3_6 {f g : ℤ} (cell : Cell 3 6 f g) : ∃ i, Entry 3 6 f g i := by
  use idsshape3_6 (f.toNat*6+g.toNat)
  obtain ⟨hl,hh,yl,yh,diag⟩:=cell
  interval_cases f <;> interval_cases g <;> first | omega | decide +kernel
private def idsshape3_7 (k : ℕ) := (if k < 10 then (if k < 5 then (if k < 2 then (if k < 1 then 325 else 328) else (if k < 3 then 329 else (if k < 4 then 330 else 0))) else (if k < 7 then (if k < 6 then 342 else 353) else (if k < 8 then 354 else (if k < 9 then 355 else 356)))) else (if k < 15 then (if k < 12 then (if k < 11 then 411 else 492) else (if k < 13 then 0 else (if k < 14 then 504 else 507))) else (if k < 18 then (if k < 16 then 508 else (if k < 17 then 533 else 552)) else (if k < 19 then 557 else (if k < 20 then 561 else 0)))))
private theorem shape3_7 {f g : ℤ} (cell : Cell 3 7 f g) : ∃ i, Entry 3 7 f g i := by
  use idsshape3_7 (f.toNat*7+g.toNat)
  obtain ⟨hl,hh,yl,yh,diag⟩:=cell
  interval_cases f <;> interval_cases g <;> first | omega | decide +kernel
private def idsshape4_7 (k : ℕ) := (if k < 14 then (if k < 7 then (if k < 3 then (if k < 1 then 567 else (if k < 2 then 573 else 578)) else (if k < 5 then (if k < 4 then 0 else 589) else (if k < 6 then 598 else 619))) else (if k < 10 then (if k < 8 then 630 else (if k < 9 then 662 else 680)) else (if k < 12 then (if k < 11 then 702 else 0) else (if k < 13 then 733 else 808)))) else (if k < 21 then (if k < 17 then (if k < 15 then 809 else (if k < 16 then 816 else 869)) else (if k < 19 then (if k < 18 then 933 else 962) else (if k < 20 then 0 else 1089))) else (if k < 24 then (if k < 22 then 1092 else (if k < 23 then 1106 else 1137)) else (if k < 26 then (if k < 25 then 1156 else 1169) else (if k < 27 then 1209 else 0)))))
private theorem shape4_7 {f g : ℤ} (cell : Cell 4 7 f g) : ∃ i, Entry 4 7 f g i := by
  use idsshape4_7 (f.toNat*7+g.toNat)
  obtain ⟨hl,hh,yl,yh,diag⟩:=cell
  interval_cases f <;> interval_cases g <;> first | omega | decide +kernel
private def idsshape4_8 (k : ℕ) := (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 1210 else 1212) else (if k < 3 then 1213 else 1214)) else (if k < 6 then (if k < 5 then 0 else 1215) else (if k < 7 then 1216 else 1217))) else (if k < 12 then (if k < 10 then (if k < 9 then 1218 else 1219) else (if k < 11 then 1223 else 1250)) else (if k < 14 then (if k < 13 then 1251 else 0) else (if k < 15 then 1291 else 1367)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 1368 else 1369) else (if k < 19 then 1370 else 1371)) else (if k < 22 then (if k < 21 then 1385 else 1393) else (if k < 23 then 0 else 1535))) else (if k < 28 then (if k < 26 then (if k < 25 then 1538 else 1539) else (if k < 27 then 1540 else 1606)) else (if k < 30 then (if k < 29 then 1671 else 1727) else (if k < 31 then 1734 else 0)))))
private theorem shape4_8 {f g : ℤ} (cell : Cell 4 8 f g) : ∃ i, Entry 4 8 f g i := by
  use idsshape4_8 (f.toNat*8+g.toNat)
  obtain ⟨hl,hh,yl,yh,diag⟩:=cell
  interval_cases f <;> interval_cases g <;> first | omega | decide +kernel
private def idsshape4_9 (k : ℕ) := (if k < 18 then (if k < 9 then (if k < 4 then (if k < 2 then (if k < 1 then 1735 else 1738) else (if k < 3 then 1740 else 1742)) else (if k < 6 then (if k < 5 then 1743 else 0) else (if k < 7 then 1744 else (if k < 8 then 1745 else 1748)))) else (if k < 13 then (if k < 11 then (if k < 10 then 1749 else 1750) else (if k < 12 then 1756 else 1758)) else (if k < 15 then (if k < 14 then 1763 else 1764) else (if k < 16 then 0 else (if k < 17 then 1767 else 1857))))) else (if k < 27 then (if k < 22 then (if k < 20 then (if k < 19 then 1858 else 1859) else (if k < 21 then 1860 else 1861)) else (if k < 24 then (if k < 23 then 1873 else 2139) else (if k < 25 then 2191 else (if k < 26 then 0 else 2232)))) else (if k < 31 then (if k < 29 then (if k < 28 then 2235 else 2236) else (if k < 30 then 2237 else 2238)) else (if k < 33 then (if k < 32 then 2266 else 2267) else (if k < 34 then 2268 else (if k < 35 then 2271 else 0))))))
private theorem shape4_9 {f g : ℤ} (cell : Cell 4 9 f g) : ∃ i, Entry 4 9 f g i := by
  use idsshape4_9 (f.toNat*9+g.toNat)
  obtain ⟨hl,hh,yl,yh,diag⟩:=cell
  interval_cases f <;> interval_cases g <;> first | omega | decide +kernel
theorem pocket {n : ℕ} {c r f g : ℤ} (room : 12<n) (shape : Shape c r) (cell : Cell c r f g) :
    Win n (2*c+1).toNat (c+3,2) (c,r) (f,g) := by
  have en : ∃ i, Entry c r f g i := by
    rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact shape2_5 cell
    · exact shape3_6 cell
    · exact shape3_7 cell
    · exact shape4_7 cell
    · exact shape4_8 cell
    · exact shape4_9 cell
  obtain ⟨i,idx,w,q,b,d⟩:=en
  have h:=bottom row count checked _ i idx d (by exact ⟨room,room⟩)
  rwa [w,q,b] at h
#print axioms pocket
end OMA.S_oeis_a225551.SouthSupport
