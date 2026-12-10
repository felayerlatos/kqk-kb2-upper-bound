import L83Funds

namespace OMA.S_oeis_a225551.SolLower83
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72 SolLower74 SolLower75 SolLower76 SolLower82

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

local macro "g83w" : tactic =>
  `(tactic| (simp [loc72,pt71,diagC69,add45,sub45,OnBoard,KAdj,Apart,close57,abs_le,
     Prod.ext_iff,DefenseLine,sideDist42,uf71,floors45,below74,Cap38,orig38,width45] at * <;> omega))

theorem fixedDepth83 {l k : ℕ} {e h : ℤ} {w q b : P45}
    (big : 9≤l) (hh : 2≤h ∧ h≤6) (front : ∀ s, e≤sideDist42 (2*l+1) s w)
    (hold : Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-h))) q k w b)
    (st : Start (2*l+1) w q b) (win : Win (2*l+1) k w q b) :
    2*e+(l:ℤ)-h-3≤2*(k:ℤ) := by
  let G := uf71 ((l:ℤ)-h-1)
  have same : uf71 ((l:ℤ)-h)=(fun a => G a+1) := by funext a; simp [G,uf71]
  rw [same] at hold
  obtain ⟨r⟩ := fundOne82 (by intro a; simp [G,uf71]; omega)
    (by simp [G,uf71,width45]; omega) hold st win
  have cut := fundedFaceClock82 (u:=1) (by omega : 2≤2*l+1) front
    (m:=(l:ℤ)-h-1) (fun _=>le_rfl) r.cut r.funded
  omega

abbrev dropW83 (l : ℕ) := loc72 l (-1,0)
abbrev dropQ83 (l : ℕ) := loc72 l (1,0)
abbrev dropB83 (l : ℕ) := loc72 l (0,2)

theorem exactDropKeep83 {l k : ℕ} {w : P45} (big : 9≤l) :
    Keep45 (2*l+1) (floors45 (2*l+1) (uf71 ((l:ℤ)-3))) (dropQ83 l) k w (dropB83 l) := by
  let S : List P45 := [(-1,1),(-2,1),(-2,2),(0,2),(-1,3),(0,3)]
  have geom : Static61 (1,0) S := reserveCertified69 (by decide)
  have fits (p : P45) (mem : p∈S) : floors45 (2*l+1) (uf71 ((l:ℤ)-3)) (loc72 l p) := by
    simp [S] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> intro a <;> cases a <;> g83w
  exact keepTranslated71 (by intro s; g83w) geom fits (by decide : ((0,2):P45)∈S)

/-- Even in the sole equality case left by kingDropClock83, a
non-westward King step or another Queen move cannot work.
It leaves only the three REAL westward King destinations,
not a statement that any of those can mate within the clock. -/
theorem onlyWestDrop83 {l k : ℕ} (big : 9≤l) (tight : 2*(k:ℤ)≤3*(l:ℤ)-8)
    (st : Start (2*l+1) (dropW83 l) (dropQ83 l) (dropB83 l))
    (win : Win (2*l+1) k (dropW83 l) (dropQ83 l) (dropB83 l)) :
    ∃ j U, k=j+1 ∧ U.1=(l:ℤ)-2 ∧ (U.2=(l:ℤ)-1 ∨ U.2=(l:ℤ) ∨ U.2=(l:ℤ)+1) ∧
      WMove (2*l+1) (dropW83 l) (dropQ83 l) (dropB83 l) U (dropQ83 l) ∧
      ∀ f, BMove (2*l+1) U (dropQ83 l) (dropB83 l) f → f≠dropQ83 l ∧ Win (2*l+1) j U (dropQ83 l) f := by
  cases k with
  | zero => exact win.elim
  | succ j =>
    obtain ⟨U,Q,m,_,all⟩ := win
    rcases m with K|qm
    · have same := K.1
      subst Q
      have hop := K.2.2.1
      have y : U.2=(l:ℤ)-1 ∨ U.2=(l:ℤ) ∨ U.2=(l:ℤ)+1 := by g83w
      by_cases west : U.1=(l:ℤ)-2
      · exact ⟨j,U,rfl,west,y,Or.inl K,all⟩
      · have fr (a : Side42) : (l:ℤ)-1≤sideDist42 (2*l+1) a U := by cases a <;> g83w
        have sep : Apart U (dropB83 l) := by
          have no := K.2.2.2.2.1
          have bad := K.2.2.2.2.2
          g83w
        obtain ⟨f,r,keep⟩ := keepKing45 (exactDropKeep83 (k:=j+1) (w:=dropW83 l) big) hop K.2.2.2.1 sep
        obtain ⟨no,tail⟩ := all f r
        have v := fixedDepth83 big (h:=3) (by decide) fr (keep.resolve_left no)
          (stepStart st (Or.inl K) r no) tail
        omega
    · have same := qm.1
      subst U
      have sep : Apart (dropW83 l) (dropB83 l) := by g83w
      have fr (a : Side42) : (l:ℤ)-1≤sideDist42 (2*l+1) a (dropW83 l) := by cases a <;> g83w
      have phys : floors45 (2*l+1) (uf71 ((l:ℤ)-4+2)) (dropB83 l) := by intro s;cases s <;> g83w
      obtain ⟨f,r,hold⟩ := remountDepth83 (k:=j) (h:=4) big (by decide) phys qm.2.2.2.1 sep
      obtain ⟨no,tail⟩ := all f r
      have v := fixedDepth83 big (h:=4) (by decide) fr (hold.resolve_left no)
        (stepStart st (Or.inr qm) r no) tail
      omega

#print axioms fixedDepth83
#print axioms exactDropKeep83
#print axioms onlyWestDrop83
end OMA.S_oeis_a225551.SolLower83
