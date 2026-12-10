import U108Root
import L6Face

namespace OMA.S_oeis_a225551.SolUpper108
open KnightRun Shared SolLower1 SolLower6 SolUpper100 SolUpper107
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

/-- A terminal mate has the two kings within two files. Each extra
complete move can bring their files together by at most two. -/
theorem fileBill108 {n k : ℕ} {w q b : ℤ × ℤ} (large : 2≤n)
    (B : OnBoard n b) (force : Win n k w q b) :
    w.1≤b.1+2*(k:ℤ)+1 := by
  induction k generalizing w q b with
  | zero => exact force.elim
  | succ k ih =>
    obtain ⟨W,Q,move,live,all⟩ := force
    have wk : w.1≤W.1+1 := by
      rcases move with mov|mov
      · have near := mov.2.2.1
        simp [KAdj,abs_le] at near
        omega
      · have eq := congrArg Prod.fst mov.1
        omega
    by_cases replies : ∃ f, BMove n W Q b f
    · obtain ⟨f,legal⟩ := replies
      have next := ih legal.1 (all f legal).2
      have black := legal.2.1
      simp [KAdj,abs_le] at black
      omega
    · have near := realMateGap large B (live.resolve_right replies) replies
      unfold spread at near
      have left : |b.1-W.1|≤2 := le_trans (le_max_left ..) near
      simp only [abs_le] at left
      omega

/-- This exact endpoint of the fixed high hook's counterline is
too late even if White abandons the hook now. It says nothing
negative about the earlier starting position under other strategies. -/
theorem highFixedLate108 {a : ℕ} (big : 14≤a) :
    ¬ Win (8*a+7) 12 (2*(a:ℤ)-2,2*(a:ℤ)+3) (3,2) (0,1) := by
  intro supposed
  have p := fileBill108 (by omega) (by simp [OnBoard];omega) supposed
  dsimp at p
  omega

/-- The earliest open family on the fixed prefix has actual rook and
bishop geometry in both bands but neither entry budget is certified.
The obstruction here is only to those two strategies. -/
theorem highOpen108 {a : ℕ} (big : 14≤a) :
    let n := 8*a+7
    let y : ℤ := 2*(a:ℤ)-3
    let x : ℤ := 2*(a:ℤ)-2
    let r : ℤ := 2*(a:ℤ)+2
    sw100 n (x+2) r x y ∧
    ¬ pivotReady107 n (6*a+2) r x x y ∧
    ¬ hookReady108 n (6*a+2) r x (x+2) x y ∧
    6*a+2-(6*a-10)=12 := by
  dsimp only
  refine ⟨by simp [sw100,OnBoard];omega,?_,?_,by omega⟩
  · intro p
    have low := p.2.2.2.2.2.1
    omega
  · intro ready
    rcases ready with ⟨I,R,F,G,Cl,Ch,D,S,N,cash⟩
    have m : 2*(a:ℤ)+3≤(wingM108 (2*(a:ℤ)+2) (2*(a:ℤ)-2)
      (2*(a:ℤ)-2) (2*(a:ℤ)-3):ℤ) := by
      unfold wingM108
      have g : 2*(a:ℤ)+3≤max (max (2*(a:ℤ)-2) (2*(a:ℤ)+2+1))
          (max (2*(a:ℤ)-2+(2*(a:ℤ)-3)+1-(2*(a:ℤ)-2))
               (2*(a:ℤ)-2+(2*(a:ℤ)-3)-(2*(a:ℤ)+2))) :=
        le_trans (le_max_right ..) (le_max_left ..)
      omega
    rcases cash with ⟨eq,b⟩|⟨eq,b⟩|⟨b,c⟩ <;> omega

/-- A slope-neutral trade does not require another queen move: it
leaves exactly the opposite hook. White can try using this turn for
King approach, but an all-reply budget for that hybrid is separate. -/
theorem tradeQueen108 (x y : ℤ) :
    hookQueen108 false x y=hookQueen108 true (x+1) (y-1) ∧
    hookQueen108 true x y=hookQueen108 false (x-1) (y+1) := by
  simp [hookQueen108,Prod.ext_iff] <;> omega

#print axioms fileBill108
#print axioms highFixedLate108
#print axioms highOpen108
#print axioms tradeQueen108
end OMA.S_oeis_a225551.SolUpper108
