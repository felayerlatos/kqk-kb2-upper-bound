import L42Edges

namespace OMA.S_oeis_a225551.SolLower42
open KnightRun Shared SolLower1 SolLower38 SolLower41
open private apart41 edgeHop41 edgeMono41 changed41 from L41Rebate
open private Span41 spanQueen41 from L41Rhythm
open private floorSoft41 Soft41 softCount41 softKing41 from L41Surplus
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

abbrev reserve42 := floorSoft41

/-- Each source of an actual move in this path still satisfies the
old imbalance cap. Thus an overflow at its end is the first one. -/
inductive Before42 (n H : ℕ) (A P C : P41) :
    ℕ → ℕ → ℕ → Bool → P41 → P41 → P41 → Prop
  | nil : Before42 n H A P C 0 0 0 false A P C
  | king {j z a : ℕ} {last : Bool} {w q b U f : P41} :
      Before42 n H A P C j z a last w q b → j≤z+H →
      WMove n w q b U q → BMove n U q b f → f≠q →
      Before42 n H A P C (j+1) z a false U q f
  | queen {j z a : ℕ} {last : Bool} {w q b Q f : P41} :
      Before42 n H A P C j z a last w q b → j≤z+H →
      WMove n w q b w Q → Q≠q → BMove n w Q b f → f≠Q →
      Before42 n H A P C j (z+1) (a+bit41 last) true w Q f

theorem Before42.tape {n H j z a : ℕ} {l : Bool} {A P C w q b : P41}
    (s : Before42 n H A P C j z a l w q b) :
    Tape41 n A P C j z a l w q b := by
  induction s with
  | nil => exact Tape41.nil
  | king _ _ mv rep nc ih => exact ih.king mv rep nc
  | queen _ _ mv moved rep nc ih => exact ih.queen mv moved rep nc

structure GuardCut42 (n H R : ℕ) (A P C : P41) (T : ℕ) (e g : ℤ) where
  j : ℕ
  z : ℕ
  qClump : ℕ
  last : Bool
  charges : ℕ
  k : ℕ
  w : P41
  q : P41
  b : P41
  path : Before42 n H A P C j z qClump last w q b
  time : j+z+k=T
  cost : (R+1:ℤ)*(charges:ℤ)≤(j:ℤ)
  kingMargin : Edge n (e-(j:ℤ)) w
  guard : Edge n (reserve42 H R charges z g) b
  start : Start n w q b
  tail : Win n k w q b
  reason : j=z+H+1 ∨ (j≤z+H ∧ reserve42 H R charges z g≤1)

/-- The old soft defence is run against an actual, unrestricted Win.
Unlike intersecting two existential continuations, this returns the
defended square at the exit of that very Win. -/
private theorem followGuard42 {n H R k j z D a : ℕ} {last : Bool} {e g : ℤ} {A P C w q b : P41}
    (setup : g-3≤e) (fit : 2*g+2≤(n:ℤ))
    (history : Before42 n H A P C j z a last w q b) (maxJ : j≤z+H+1)
    (wk : Edge n (e-(j:ℤ)) w) (deep : Edge n (reserve42 H R D z g) b)
    (st : Start n w q b) (stage : Soft41 n R k j D (reserve42 H R D z g) w q b)
    (win : Win n k w q b) :
    Nonempty (GuardCut42 n H R A P C (j+z+k) e g) := by
  induction k generalizing j z D a last w q b with
  | zero => exact win.elim
  | succ k ih =>
    by_cases over : z+H<j
    · exact ⟨⟨j,z,a,last,D,k+1,w,q,b,history,rfl,softCount41 stage,wk,deep,st,win,
        Or.inl (by omega)⟩⟩
    by_cases thin : reserve42 H R D z g≤1
    · exact ⟨⟨j,z,a,last,D,k+1,w,q,b,history,rfl,softCount41 stage,wk,deep,st,win,
        Or.inr ⟨by omega,thin⟩⟩⟩
    obtain ⟨U,Q,m,_,all⟩ := win
    rcases m with km|qm
    · have eq := km.1; subst Q
      obtain ⟨f,rep,ans⟩ := softKing41 fit (by exact (show 2≤reserve42 H R D z g by omega)) deep st.2.2.2.2.1 stage km.2.2.1
        km.2.2.2.1 (apart41 km.2.2.2.2.1 km.2.2.2.2.2)
      obtain ⟨nc,tail⟩ := all f rep
      obtain ⟨F,ed,buffer⟩ := ans.resolve_left nc
      have wx : Edge n (e-((j+1:ℕ):ℤ)) U := edgeMono41 (edgeHop41 wk km.2.2.1) (by omega)
      have path := history.king (by omega) (Or.inl km) rep nc
      have out := ih (j:=j+1) (D:=F) path (by omega) wx ed
        (stepStart st (Or.inl km) rep nc) buffer tail
      have time : (j+1+z+k)=(j+z+(k+1)) := by omega
      exact time ▸ out
    · have eq := qm.1; subst U
      have count := softCount41 stage
      have sep := apart41 st.2.2.2.2.2.1 st.2.2.2.2.2.2.1
      obtain ⟨f,rep,ans⟩ := spanQueen41 (H:=H) (R:=R) (j:=j) (z:=z) (g:=g-2*(D:ℤ))
        (by omega) (by omega) (by omega) wk qm.2.2.2.1 sep
        (by exact (show 1≤reserve42 H R D z g by omega)) deep
      obtain ⟨nc,tail⟩ := all f rep
      obtain ⟨ed,span⟩ := ans.resolve_left nc
      have buffer : Soft41 n R k j D (reserve42 H R D (z+1) g) w Q f :=
        Or.inr ⟨R,le_refl _,by omega,span⟩
      have path := history.queen (by omega) (Or.inr qm) (changed41 qm.2.2.2.2) rep nc
      have out := ih (z:=z+1) path (by omega) wk ed (stepStart st (Or.inr qm) rep nc) buffer tail
      have time : (j+(z+1)+k)=(j+z+(k+1)) := by omega
      exact time ▸ out

theorem guardedCut42 {n k H : ℕ} (R : ℕ) {e g : ℤ} {w q b : P41}
    (setup : g-3≤e) (fit : 2*g+2≤(n:ℤ)) (wk : Edge n e w) (deep : Edge n g b)
    (st : Start n w q b) (win : Win n k w q b) :
    Nonempty (GuardCut42 n H R w q b k e g) := by
  let m := reserve42 H R 0 0 g
  by_cases low : m≤1
  · have ed : Edge n m b := edgeMono41 deep (by simp [m,reserve42,floorSoft41];omega)
    have walk : Edge n (e-((0:ℕ):ℤ)) w := by simpa using wk
    exact ⟨⟨0,0,0,false,0,k,w,q,b,Before42.nil,by simp,by simp,walk,ed,st,win,
      Or.inr ⟨by omega,low⟩⟩⟩
  have ed : Edge n m b := edgeMono41 deep (by simp [m,reserve42,floorSoft41];omega)
  have orig : Edge n (m+2) b := edgeMono41 deep (by simp [m,reserve42,floorSoft41];omega)
  have h : Hold41 n m q R w b := by
    cases R with
    | zero => exact ed
    | succ r =>
      refine ⟨ed,?_⟩
      intro U _ _ gap
      exact OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.resetTwo r
        (by omega) (by simp [m,reserve42,floorSoft41];omega) orig st.2.2.2.2.1 gap
  have first : Soft41 n R k 0 0 m w q b := Or.inr ⟨R,le_refl _,by simp,Or.inl h⟩
  simpa only [Nat.zero_add] using followGuard42 (j:=0) (z:=0) setup fit
    Before42.nil (by omega) (by simpa using wk) ed st first win

#check guardedCut42
#print axioms guardedCut42
end OMA.S_oeis_a225551.SolLower42
