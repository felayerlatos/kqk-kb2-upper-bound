import U107Clamp

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolLower45 SolUpper100 SolUpper105
set_option maxHeartbeats 11500000
set_option linter.unnecessarySeqFocus false

def lag107 (j f : ℤ) : ℤ := max 2 |j-f|

/-- Three ledgers, all before a White turn. Horizontal reserves are
measured from the two true side edges, and include both kings. -/
def bank107 (extra : ℤ) (n k : ℕ) (r j f : ℤ) : Prop :=
  31≤n ∧ 3≤r ∧ r+1<n ∧ (k:ℤ)+16≤2*(n:ℤ) ∧
  2*r+lag107 j f+32+extra≤(k:ℤ) ∧
  3*r+16+extra≤2*j ∧ 3*r+16+extra≤2*f ∧
  3*r+16+extra≤2*((n:ℤ)-1-j) ∧ 3*r+16+extra≤2*((n:ℤ)-1-f)

def deepEnough107 (r g : ℤ) : Prop := max 3 (g+2)+6≤r

def lipReceiver107 : Prop :=
  ∀ {n k : ℕ} {r j c f g : ℤ},
    OnBoard n (j,r+1) → sw100 n c r f g → bank107 0 n k r j f →
    |j-f|≤2 → |j+2-c|≤1 → 1≤c-f → c-f≤3 → ¬ deepEnough107 r g →
    Win n k (j,r+1) (c,r) (f,g)

theorem lagNonneg107 {j f : ℤ} : 2≤lag107 j f := le_max_left ..

theorem dropLedger107 (K r A B L D : ℤ) :
    (K-(D+1))-2*(r-D)-(L+1)=K-2*r-L+(D-2) ∧
    2*(A-D-1)-3*(r-D)=(2*A-3*r)+(D-2) ∧
    2*(B-D-1)-3*(r-D)=(2*B-3*r)+(D-2) := by omega

/-- A long drop restores all four units spent on alignment. It is
important that the king moves on both axes during the descent. -/
theorem restore107 {n k : ℕ} {r j c f g : ℤ}
    (budget : bank107 0 n k r j f)
    (wall : 3≤c ∧ c+3<n) (old : box107 n c r f g)
    (W : OnBoard n (j,r+1)) (deep : deepEnough107 r g)
    (receive : ∀ {k' : ℕ} {a i F G : ℤ}, a<r → bank107 4 n k' a i F →
      OnBoard n (i,a+1) → box107 n c a F G → Win n k' (i,a+1) (c,a) (F,G)) :
    Win n k (j,r+1) (c,r) (f,g) := by
  have gy := (boxInside107 old).1.2.2.1
  let a := max 3 (g+2)
  have D : a+6≤r := deep
  have din : 3≤a ∧ a<r ∧ g≤a-2 ∧ 6≤r-a := by
    dsimp [a]
    simp [max_def]
    split <;> omega
  let m := (r-a).toNat
  have mm : (m:ℤ)=r-a := by dsimp [m];omega
  let k' := k-(m+1)
  rcases budget with ⟨N,R,H,top,C,j0,f0,j1,f1⟩
  have Ln : 2≤lag107 j f := lagNonneg107
  have enough : m+1≤k := by omega
  have remain : (k':ℤ)=(k:ℤ)-(r-a+1) := by dsimp [k'];omega
  have kEq : k'+m+1=k := by dsimp [k'];omega
  rw [←kEq]
  refine dropCycle107 (a:=a) (A:=min j f) (B:=max j f) (L:=lag107 j f)
    ⟨wall.1,wall.2,H⟩ W old ⟨din.1,din.2.1,din.2.2.1⟩
    ⟨Ln,le_max_right ..⟩ ⟨min_le_left ..,min_le_right ..,le_max_left ..,le_max_right ..⟩ ?_
  intro i x y wi b frame close
  have lag : lag107 i x≤lag107 j f+1 := max_le (by omega) close
  have ml : 3*r+16≤2*min j f := by simp [min_def];split <;> omega
  have mr : 3*r+16≤2*((n:ℤ)-1-max j f) := by simp [max_def];split <;> omega
  have next : bank107 4 n k' a i x := by
    unfold bank107
    obtain ⟨l0,l1,r0,r1⟩ := frame
    exact ⟨N,din.1,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  exact receive din.2.1 next wi b

/-- For every legal reply, either a bounded lip receiver applies or
the next deep drop returns to a strictly smaller roof without any
loss in the three ledgers. No bound on the number of phases is used. -/
theorem byCycles107 (finish : lipReceiver107) {n k : ℕ} {r j c f g : ℤ}
    (budget : bank107 4 n k r j f)
    (W : OnBoard n (j,r+1)) (wall : 3≤c ∧ c+3<n)
    (old : box107 n c r f g) : Win n k (j,r+1) (c,r) (f,g) := by
  have step (fuel : ℕ) : ∀ (k : ℕ) (r j c f g : ℤ),
      r≤(fuel:ℤ) → bank107 4 n k r j f → OnBoard n (j,r+1) →
      3≤c ∧ c+3<n → box107 n c r f g → Win n k (j,r+1) (c,r) (f,g) := by
    induction fuel with
    | zero =>
      intro k r j c f g h bank
      have a:=bank.2.1
      omega
    | succ fuel ih =>
      intro k r j c f g fuelOK bank Wo wall pos
      by_cases deep : deepEnough107 r g
      · have lower : bank107 0 n k r j f := by
          rcases bank with ⟨N,S,H,T,C,L1,L2,R1,R2⟩
          exact ⟨N,S,H,T,by omega,by omega,by omega,by omega,by omega⟩
        exact restore107 lower wall pos Wo deep
          (fun ha h w b => ih _ _ _ _ _ _ (by omega) h w wall b)
      · let A := min j f
        let B := max j f
        let spent := (|j-f|).toNat+2
        let left := k-spent
        rcases bank with ⟨N,R,H,top,C,j0,f0,j1,f1⟩
        have l : |j-f|≤lag107 j f := le_max_right ..
        have ln : 0≤|j-f| := abs_nonneg ..
        have rest : (left:ℤ)=(k:ℤ)-|j-f|-2 := by dsimp [left,spent];omega
        have kEq : left+(|j-f|).toNat+2=k := by dsimp [left,spent];omega
        have ml : 3*r+20≤2*A := by dsimp [A];simp [min_def];split <;> omega
        have mr : 3*r+20≤2*((n:ℤ)-1-B) := by dsimp [B];simp [max_def];split <;> omega
        rw [←kEq]
        apply align107 (A:=A) (B:=B) (by omega) Wo pos
          ⟨min_le_left ..,min_le_right ..,le_max_left ..,le_max_right ..⟩
        intro i u x y w b frame d stable D
        obtain ⟨l0,l1,r0,r1⟩ := frame
        have lv : lag107 i x=2 := max_eq_left d
        have next : bank107 0 n left r i x :=
          ⟨N,R,H,by omega,by omega,by omega,by omega,by omega,by omega⟩
        by_cases further : deepEnough107 r y
        · have uw : 3≤u ∧ u+3<n := by omega
          exact restore107 next uw (Or.inl b) w further
            (fun ha h w b => ih _ _ _ _ _ _ (by omega) h w uw b)
        · exact finish w b next d stable D.1 D.2 further
  exact step r.toNat k r j c f g (by omega) budget W wall old

#print axioms dropLedger107
#print axioms restore107
#print axioms byCycles107
end OMA.S_oeis_a225551.SolUpper107
