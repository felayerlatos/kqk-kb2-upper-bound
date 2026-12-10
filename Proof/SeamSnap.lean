import SeamData
namespace OMA.S_oeis_a225551.Seam
open KnightRun
open EdgeBridge (offset tr up After)
open private quiet from SquareRoutes
set_option maxHeartbeats 2000000
set_option linter.unnecessarySeqFocus false
local macro "coord" : tactic => `(tactic| ((try simp [Prod.ext_iff,abs_le,OnBoard,KAdj]) <;> omega))

private theorem useLocal {S : Band} {v u l h f g : ℤ} {k n : ℕ}
    (pol : Local S (0,0) (v-h-3,l) (v,u) 0) (sp : Space S f g n) (bill : (3*f+S.fee).toNat ≤ k) :
    Win n k (g+(v-h-3),f+l) (g+v,f+u) (g,f) := by
  have win := liftBudget (pol sp) bill
  simpa [offset,tr,up] using win

def Strip := ∀ {f h v l : ℤ}, 2 ≤ f ∧ f ≤ 7 → 2 ≤ h ∧ h ≤ 3 → 2 ≤ v ∧ v ≤ 4 →
  0 ≤ l ∧ l ≤ 4 → (v-h-3 ≤ -2 ∨ 2 ≤ l) →
  ∀ {g : ℤ} {n : ℕ}, StraightTurn.Fits n g TimedHandoff.frame →
    After n 35 (g+(v-h-3),f+l) (g+v,f-1) (g,f)

/-- f is Black's actual file after the first queen slide. Its distance from
the old file pays for the selected landing and supplies its board margins. -/
private theorem choose (strip : Strip) {n k : ℕ} {s L i j y f g : ℤ}
    (board : 2*L+5 ≤ n) (box : y<L ∧ s<L) (track : s+1 ≤ j ∧ i ≤ s+1)
    (files : 2 ≤ f ∧ f<s ∧ 11 ≤ s) (rel : 0 ≤ i-f ∧ i-f ≤ 4 ∧ y-1 ≤ g ∧ g ≤ y+1)
    (safe : j-g ≤ -2 ∨ 2 ≤ i-f) (off : s-f≠y+3-g)
    (stop : (2 ≤ y-j ∧ y-j ≤ 3) ∨ (y=j+1 ∧ j=s+1 ∧ i=s+1 ∧ s-2 ≤ f ∧ L=s+4 ∧ 14 ≤ s))
    (bill : 3*s+(L-j)+1 ≤ k) :
    Win n k (i,j) (s,y+3) (f,g) := by
  let v:=y+3-g
  let u:=s-f
  let l:=i-f
  let h:=y-j
  have hv : 2 ≤ v ∧ v ≤ 4 := by dsimp [v];omega
  have hl : 0 ≤ l ∧ l ≤ 4 := by dsimp [l];omega
  have wf : v-h-3 ≤ -2 ∨ 2 ≤ l := by dsimp [v,h,l];omega
  have evalPoint {S : Band} (p : Local S (0,0) (v-h-3,l) (v,u) 0)
      (sp : Space S f g n) (cost : (3*f+S.fee).toNat ≤ k) :
      Win n k (i,j) (s,y+3) (f,g) := by
    have z:=swapWin (useLocal p sp cost)
    convert z using 1 <;> simp [Prod.ext_iff,v,u,h,l] <;> omega
  rcases stop with normal|short
  · have hh : 2 ≤ h ∧ h ≤ 3 := normal
    by_cases small : f<8
    · have fit : StraightTurn.Fits n g TimedHandoff.frame := by
        simp [StraightTurn.Fits,TimedHandoff.frame];omega
      have post := strip (f:=f) (by omega) hh hv hl wf fit
      have hp : After n 35 (j,i) (y+3,f-1) (g,f) := by
        convert post using 1 <;> simp [Prod.ext_iff,v,h,l] <;> omega
      have wm : WMove n (j,i) (y+3,s) (g,f) (j,i) (y+3,f-1) := by
        right;refine ⟨rfl,by coord,by coord,by coord,(0,-1),by decide,(s-(f-1)).toNat,by coord,by coord,?_⟩
        intro a _ _;coord
      have win : Win n (35+1) (j,i) (y+3,s) (g,f) := ⟨_,_,wm,hp⟩
      exact liftBudget (swapWin win) (by omega)
    by_cases close : u ≤ 3
    · apply evalPoint (contact (by omega) hh hv hl (by (try dsimp [l,u]);omega) off wf)
      · unfold Space;dsimp [u,v,h];omega
      · dsimp [u,h];omega
    · have sp : Space ⟨8,6,12,12⟩ f g n := by unfold Space;dsimp;dsimp [u] at close;omega
      have p := farther hv hh hl wf sp
      have hp : After n (3*f+12).toNat (j,i) (y+3,f-1) (g,f) := by
        convert p using 1 <;> simp [offset,tr,up,Prod.ext_iff,v,h,l] <;> omega
      have wm : WMove n (j,i) (y+3,s) (g,f) (j,i) (y+3,f-1) := by
        right;refine ⟨rfl,by coord,by coord,by coord,(0,-1),by decide,(s-(f-1)).toNat,by coord,by coord,?_⟩
        intro a _ _;coord
      have win : Win n ((3*f+12).toNat+1) (j,i) (y+3,s) (g,f) := ⟨_,_,wm,hp⟩
      exact liftBudget (swapWin win) (by dsimp [u] at close;omega)
  · have hu : 1 ≤ u ∧ u ≤ 2 := by dsimp [u];omega
    have H : Local ⟨14-u,u+5-v,u+8+v,3*u+4⟩ (0,0) (v-4,u+1) (v,u) 0 := shallow hu hv off
    have equal : v-h-3=v-4 ∧ l=u+1 := by dsimp [v,u,h,l];omega
    rw [← equal.1,← equal.2] at H
    apply evalPoint H
    · unfold Space;dsimp [u,v];omega
    · dsimp [u];omega

theorem seamSnap (strip : Strip) {n k : ℕ} {s L i j x y : ℤ}
    (board : 2*L+5 ≤ n) (box : x<s ∧ y<L ∧ s<L ∧ s-x≠L-y)
    (track : s+1 ≤ j ∧ i ≤ s+1 ∧ 1 ≤ i-x ∧ i-x ≤ 3)
    (low : 3 ≤ x ∧ 11 ≤ s)
    (stop : (2 ≤ y-j ∧ y-j ≤ 3) ∨ (y=j+1 ∧ j=s+1 ∧ i=s+1 ∧ x=s-1 ∧ L=s+4 ∧ 14 ≤ s))
    (bill : 3*s+(L-j)+2 ≤ k) : Win n k (i,j) (s,L) (x,y) := by
  by_cases same : L=y+3
  · subst L
    apply choose strip board (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have wm : WMove n (i,j) (s,L) (x,y) (i,j) (s,y+3) := by
    right;refine ⟨rfl,by coord,by coord,by coord,?_⟩
    by_cases a : L<y+3
    · refine ⟨(0,1),by decide,(y+3-L).toNat,by coord,by coord,?_⟩;intro b _ _;coord
    · refine ⟨(0,-1),by decide,(L-(y+3)).toNat,by coord,by coord,?_⟩;intro b _ _;coord
  have live : ∃ z,BMove n (i,j) (s,y+3) (x,y) z := by
    by_cases a : s-x=2
    · exact ⟨(x+1,y),quiet (by coord) (by coord) (by coord) (by coord)⟩
    · exact ⟨(x-1,y),quiet (by coord) (by coord) (by coord) (by coord)⟩
  cases k with
  | zero => omega
  | succ k =>
    refine ⟨_,_,wm,Or.inr live,?_⟩
    rintro ⟨f,g⟩ bm
    have adj := bm.2.1
    have wk := bm.2.2.2.1
    have ne := bm.2.2.1
    simp [KAdj,Prod.ext_iff,abs_le] at adj wk ne
    have free := bm.2.2.2.2.resolve_left (by coord)
    have fs : f≠s := by
      rintro rfl;apply free
      refine ⟨(0,-1),by decide,(y+3-g).toNat,by coord,by coord,?_⟩;intro b _ _;coord
    have off : s-f≠y+3-g := by
      intro eq;apply free
      refine ⟨(-1,-1),by decide,(s-f).toNat,by coord,by coord,?_⟩;intro b _ _;coord
    exact ⟨by coord,choose strip board (by omega) (by omega) (by omega) (by omega) (by omega) off (by omega) (by omega)⟩
end OMA.S_oeis_a225551.Seam