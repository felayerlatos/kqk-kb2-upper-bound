import L49Gate

namespace OMA.S_oeis_a225551.SolLower49
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower43 SolLower45 SolLower46 SolLower47 SolLower48
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

theorem leadStep49 {n s : ℕ} {a : Side42} {A C w q b U Q f : P45}
    (mv : WMove n w q b U Q) (depth : sideDist42 n a b≤sideDist42 n a f) :
    lead49 n a A C U f (s+1)≤lead49 n a A C w b s := by
  have wstep := whiteSide42 a mv
  simp [lead49,sumDepth49]
  omega

/-- Given a sole surviving direction and a genuinely tight signed
clock, the selected answer may avoid first contact with the retired
rail. For every White move that could win in this clock either
the interior selection works, or the same move was already too late. -/
theorem stripAvoidByLead49 {n s k K : ℕ} {v : View46} {A C w q b U Q : P45}
    (clock : s+(k+1)=K) (size : 4≤n) (st : Start n w q b)
    (mv : WMove n w q b U Q)
    (all : ∀ f, BMove n U Q b f → f≠Q ∧ Win n k U Q f)
    (only : Only46 n (k+1) w b (target46 v))
    (row : (view46 n v b).2=2) (x : 1≤(view46 n v b).1) (h : 3≤k)
    (tight : (K:ℤ)+lead49 n (target46 v) A C w b s<sumDepth49 n (target46 v) A C-1) :
    ∃ f, BMove n U Q b f ∧ Win n k U Q f ∧ 2≤(view46 n v f).2 ∧
      jointStep47 n (target46 v) w U b f=0 ∧
      lead49 n (target46 v) A C U f (s+1)≤lead49 n (target46 v) A C w b s := by
  have ne : retired46 v≠target46 v := by cases v <;> decide
  have gone : ¬Eligible42 n (k+1) w b (retired46 v) := fun e=>ne (only _ e)
  have far : ((k+1:ℕ):ℤ)+2≤(view46 n v w).2 := by
    unfold Eligible42 at gone
    rw [←viewY46,←viewY46,row] at gone
    by_contra! fail
    exact gone ⟨by omega,by omega⟩
  have gap : (k:ℤ)+2≤(view46 n v U).2 := by
    have a : (view46 n v w).2-1≤(view46 n v U).2 := by
      simpa only [viewY46] using whiteSide42 (retired46 v) mv
    omega
  obtain ⟨f,reply,tail,p,stock,verdict⟩ := stripStep49 size st mv all only row
    x (by omega : 5≤(view46 n v U).2) gap
  refine ⟨f,reply,tail,?_,p,leadStep49 mv stock⟩
  rcases verdict with avoid|⟨_,bill⟩
  · exact avoid
  · have a := whiteSide42 (target46 v) mv
    have limit : sumDepth49 n (target46 v) w b-1≤((k+1:ℕ):ℤ) := by
      unfold sumDepth49 at bill ⊢
      omega
    exact (not_lt_of_ge (settleLead49 clock limit) tight).elim

theorem literalWordLead49 {n r i p : ℕ} {b : P45} (room : 3*(r:ℤ)+9≤(n:ℤ))
    (t : LipRun48 n r 0 i p b) :
    lead49 n .east (lipW48 n r 0 0) (lipX48 n r,0) (lipW48 n r 0 i) b i
      =2*(p:ℤ)-(i:ℤ) := by
  obtain ⟨_,_,_,_,x,_⟩ := lipInvoice48 (h:=0)
    (by omega : 3*(r:ℤ)+9+0≤(n:ℤ)) (by decide) t
  simp [lead49,sumDepth49,sideDist42,lipW48]
  omega

local macro "wordGeo49" : tactic =>
  `(tactic| (simp [lipX48,lipW48,lipQ48,OnBoard,KAdj,DefenseLine,Prod.ext_iff,abs_le] at * <;> omega))

/-- A single online response for every round of the printed east
word. All the real matched steps are counted, but the net debt is at
most one, because the opposite steps are on the same play. -/
theorem balancedWord49 {n r i : ℕ} (room : 3*(r:ℤ)+9≤(n:ℤ)) (limit : i≤r) :
    LipRun48 n r 0 i ((i+1)/2) (lipX48 n r+((i%2:ℕ):ℤ),0) := by
  induction i with
  | zero => simpa using (LipRun48.nil (n:=n) (r:=r) (h:=0))
  | succ i ih =>
    let B : P45 := (lipX48 n r+((i%2:ℕ):ℤ),0)
    let F : P45 := (lipX48 n r+(((i+1)%2:ℕ):ℤ),0)
    have pre : LipRun48 n r 0 i ((i+1)/2) B := ih (by omega)
    have il : i<r := by omega
    have h' : 3*(r:ℤ)+9+0≤(n:ℤ) := by omega
    have w := (lipWhite48 h' (by decide : (0:ℤ)≤0) il (b:=B)
      rfl (by simp [B]; omega) (by simp [B]; omega)).1
    have rep : BMove n (lipW48 n r 0 (i+1)) (lipQ48 n r 0) B F := by
      refine ⟨?_,?_,?_,?_,Or.inr (centre_not_attacked ?_)⟩
      all_goals simp [B,F] <;> wordGeo49
    have next := pre.next (B:=F) il w rep (by decide : (0:ℤ)≤0)
    have h : ((i+1)/2)+eastBit48 B F=(i+2)/2 := by
      unfold eastBit48
      simp [B,F]
      split <;> rename_i parity <;> omega
    rw [h] at next
    exact next

theorem balancedNoLinear49 {n r i : ℕ} (room : 3*(r:ℤ)+9≤(n:ℤ)) (limit : i≤r) :
    let b : P45 := (lipX48 n r+((i%2:ℕ):ℤ),0)
    ∃ p, LipRun48 n r 0 i p b ∧ i≤2*p ∧
      lead49 n .east (lipW48 n r 0 0) (lipX48 n r,0) (lipW48 n r 0 i) b i≤1 := by
  let p := (i+1)/2
  have t := balancedWord49 room limit
  have lead := literalWordLead49 room t
  refine ⟨p,t,by dsimp [p]; omega,?_⟩
  rw [lead]
  omega

/-- From the mirror at rank two, any next king turn keeping the
queen fixed can buy a genuinely interior same-column pair. The
given clearance is enough for the local pair, not a full-horizon
room claim. -/
theorem mirrorPark49 {n r : ℕ} {U : P45} (space : 3*(r:ℤ)+9≤(n:ℤ))
    (far : 6≤U.2) :
    BMove n U (lipQ48 n r 0) (lipX48 n r,2) (lipX48 n r-1,3) ∧
    Park48 n .se ((r:ℤ)+3) (lipQ48 n r 0) (lipX48 n r-1,3) := by
  refine ⟨⟨by wordGeo49,by wordGeo49,by wordGeo49,by wordGeo49,Or.inr (centre_not_attacked (by wordGeo49))⟩,
    ⟨(lipX48 n r-1,4),?_,?_,?_,?_,rfl,?_,?_,?_⟩⟩
  all_goals first | (simp [target46,sideDist42,lipX48]; omega) | wordGeo49

#print axioms leadStep49
#print axioms stripAvoidByLead49
#print axioms literalWordLead49
#print axioms balancedWord49
#print axioms balancedNoLinear49
#print axioms mirrorPark49
end OMA.S_oeis_a225551.SolLower49
