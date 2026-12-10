import SharedGate
namespace OMA.S_oeis_a225551.Shared
open KnightRun Delayed
open private join from Funded
set_option linter.unnecessarySeqFocus false

private theorem runLine {n : ℕ} (k s d : ℕ) (c r : ℤ) (q : Sq) (len : k=s+d)
    (walls : 4 ≤ c-d ∧ 3 ≤ r-s-d ∧ c<n ∧ r<n)
    (first : WMove n (0,0) q (c-1,r-2) (0,0) (c,r)) :
    Line n (k+1) (0,0) q (c-1,r-2) (0,0) (c-d,r-s-d) (c-d-2,r-s-d-1) := by
  induction k generalizing s d c r q with
  | zero =>
    obtain ⟨rfl,rfl⟩ : s=0 ∧ d=0 := by omega
    have mv := (@shape n 0 c r (c-2) (r-1) (Or.inl rfl) (by omega)).2
      ⟨by simp [OnBoard];omega,by omega,by unfold Step;omega⟩
    simpa using (Line.step first mv (.nil _ _ _))
  | succ k ih =>
    let f:=if s=0 then c-2 else c-1
    have v : f=c-2 ∨ f=c-1 := by dsimp [f];split <;> omega
    have mv := (@shape n 0 c r f (r-3) (Or.inl rfl) (by omega)).2
      ⟨by simp [OnBoard];omega,by omega,by unfold Step;omega⟩
    apply Line.step first mv
    have leg : WMove n (0,0) (c,r) ((f+1)-1,(r-1)-2) (0,0) (f+1,r-1) := by
      right; refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff],?_⟩
      rcases v with hx|hx
      · exact ⟨(-1,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro l _ _;omega⟩
      · exact ⟨(0,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro l _ _;omega⟩
    by_cases z : s=0
    · have val : f=c-2 := by simp [f,z]
      have h:=ih 0 (d-1) (f+1) (r-1) (c,r) (by omega) (by omega) leg
      convert h using 1 <;> simp [Prod.ext_iff] <;> omega
    · have val : f=c-1 := by simp [f,z]
      have h:=ih (s-1) d (f+1) (r-1) (c,r) (by omega) (by omega) leg
      convert h using 1 <;> simp [Prod.ext_iff] <;> omega

/-- One legal history for each pair of counts; the order used here is straight, then diagonal. -/
theorem reachable {n : ℕ} (t : ℤ) (s d : ℕ) (room : t+2<n ∧ 4 ≤ t+1-d ∧ 3 ≤ t+1-s-d) :
    Line n (s+d+1) (0,0) (t+2,t+1) (t-1,t) (0,0)
      (t+1-s-d,t+1-d) (t-s-d,t-1-d) := by
  have wm : WMove n (0,0) (t+1,t+2) ((t+1)-1,(t+1)-2) (0,0) (t+1,t+1) := by
    right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff],
      (0,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro l _ _;omega⟩
  have h:=transpose (runLine (s+d) s d (t+1) (t+1) (t+1,t+2) rfl (by omega) wm)
  convert h using 1 <;> simp [Prod.swap,Prod.ext_iff] <;> omega

theorem paidTurn {n : ℕ} {t δ : ℤ} (s d : ℕ) (big : 9<n)
    (face : ((n:ℤ)=2*t ∧ δ=4) ∨ ((n:ℤ)+1=2*t ∧ δ=5))
    (deep : 4 ≤ t+1-s-d ∧ 5 ≤ t+1-d) (late : δ ≤ (s:ℤ)+2*d) :
    let c:=t+1-d
    let r:=t+1-s-d
    Win n (3*t-δ-1-s-d).toNat (0,0) (r,c) (r-1,c-2) := by
  dsimp only
  generalize hc : t+1-d=c
  generalize hr : t+1-s-d=r
  let k:=(3*t-δ-2-s-d).toNat
  rw [show (3*t-δ-1-s-d).toNat=k+1 by dsimp [k];omega]
  have mv : WMove n (0,0) (r,c) (r-1,c-2) (1,1) (r,c) := by
    left;refine ⟨rfl,by simp [OnBoard];omega,by norm_num [KAdj,Prod.ext_iff],
      by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,by simp [KAdj,abs_le,Prod.ext_iff];omega⟩
  refine ⟨_,_,mv,?_⟩
  exact cornerCopy big (Or.inr rfl) k r c (by omega) (by omega) (by dsimp [k];omega)
/-- Follow the actual northwest replies; the last black reply needs no queen copy. -/
private theorem northwest {n : ℕ} (l : ℕ) (c r : ℤ) (w q : Sq)
    (space : 3 ≤ c-l ∧ r+l<n ∧ c<n ∧ 5 ≤ r)
    (first : WMove n w q (c-1,r-2) (1,1) (c,r)) :
    Line n (l+1) w q (c-1,r-2) (1,1) (c-l,r+l) (c-l-2,r+l-1) := by
  have move:=(@shape n 1 c r (c-2) (r-1) (Or.inr rfl) (by omega)).2
    ⟨by simp [OnBoard];omega,by omega,by unfold Step;omega⟩
  induction l generalizing c r w q with
  | zero => simpa using Line.step first move (.nil _ _ _)
  | succ l ih =>
    apply Line.step first move
    have wm : WMove n (1,1) (c,r) ((c-1)-1,(r+1)-2) (1,1) (c-1,r+1) := by
      right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff];omega,
        (-1,1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro z _ _;omega⟩
    have h:=ih (c-1) (r+1) (1,1) (c,r) (by omega) wm
      ((@shape n 1 (c-1) (r+1) ((c-1)-2) ((r+1)-1) (Or.inr rfl) (by omega)).2
        ⟨by simp [OnBoard];omega,by omega,by unfold Step;omega⟩)
    convert h using 1 <;> simp [Prod.ext_iff] <;> omega

theorem chaseLine {n : ℕ} {t : ℤ} (l : ℕ) (space : 5 ≤ t ∧ t+2<n ∧ 3 ≤ t+1-l ∧ t+1+l<n) :
    Line n (l+2) (0,0) (t+2,t+1) (t-1,t) (1,1)
      (t+1-l,t+1+l) (t-1-l,t+l) := by
  have p:=reachable (n:=n) t 0 0 (by omega)
  have line : Line n 1 (0,0) (t+2,t+1) (t-1,t) (0,0) (t+1,t+1) (t,t-1) := by simpa using p
  have first : WMove n (0,0) (t+1,t+1) ((t+1)-1,(t+1)-2) (1,1) (t+1,t+1) := by
    left;refine ⟨rfl,by simp [OnBoard];omega,by norm_num [KAdj,Prod.ext_iff],by simp [Prod.ext_iff];omega,
      by simp [Prod.ext_iff];omega,by simp [KAdj,abs_le,Prod.ext_iff];omega⟩
  have h:=northwest l (t+1) (t+1) (0,0) (t+1,t+1) (by omega) first
  have tail : Line n (l+1) (0,0) (t+1,t+1) (t,t-1) (1,1) (t+1-l,t+1+l) (t-1-l,t+l) := by
    convert h using 1 <;> simp [Prod.ext_iff] <;> omega
  convert join line tail using 1 <;> omega

#print axioms chaseLine
#print axioms reachable
#print axioms paidTurn
end OMA.S_oeis_a225551.Shared