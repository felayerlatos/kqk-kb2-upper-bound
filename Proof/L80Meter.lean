import L78Earlier

namespace OMA.S_oeis_a225551.SolLower80
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower68 SolLower70 SolLower71 SolLower72 SolLower74 SolLower75 SolLower76 SolLower77
open private prefixStart68 from L68Root
set_option linter.unnecessarySeqFocus false

/-- An alternative to a cold restart after an early Queen.
Spend the original hot reserve on the first actual later Queen,
and pass that legal line and the remaining clock into Bank. -/
theorem meterOne80 {n T : ℕ} {A Q B : P45} {F : R45} {e m : ℤ}
    (nn : 2≤n) (W : ∀ s, e≤sideDist42 n s A) (depth : ∀ s, m≤F s)
    (deep : ∀ s, 2≤F s) (room : width45 n F)
    (hold : Keep45 n (floors45 n (fun s => F s+1)) Q T A B)
    (st : Start n A Q B) (win : Win n T A Q B) :
    Nonempty (Meter76 n T A Q B e m 1) := by
  have bill : Bill68 F F (fun _ => 0) 0 0 := by simp [Bill68,total68]
  obtain ⟨r⟩ := sponsorExit71 deep room hold bill st win
  let G := dec68 F none
  have de (s : Side42) : G s=F s-1 := by simp [G,dec68]
  have room' : width45 n G := widthDown68 room (fun s => by rw [de]; omega)
  obtain ⟨a⟩ := traceBank68 room' r.warm.2 r.warm.1 r.start r.win
  have e' (s : Side42) : e-(r.j:ℤ)≤sideDist42 n s r.w := by
    have v := traceTravel76 r.line s
    have h := W s
    omega
  have m' (s : Side42) : m-1≤G s := by rw [de]; have h := depth s; omega
  have t := r.time
  have u := a.time
  refine ⟨⟨r.j+a.j,1+a.z,a.p,a.k,a.w,a.q,a.b,joinTrace70 r.line (bankRoot72 a.line),
    by omega,a.st,a.win,?_,?_,?_,?_⟩⟩
  · have h := (countBank68 a.line).1
    omega
  · have h := a.budget.1
    omega
  · have h := bankClock68 nn e' m' a
    push_cast
    omega
  · intro C cap
    have cap' : 4*(a.p:ℤ)≤3*(a.z:ℤ)+(C+3) := by push_cast at cap; omega
    have h := bankQuarter68 nn e' m' a cap'
    push_cast
    omega

def save80 (z : ℕ) : ℕ := if z=0 then 2 else 1

/-- o counts a possible designated first Queen. The King-opened
version uses o=0 and counts the actual first King inside j₀. -/
structure Bill80 (l T o : ℕ) where
  j0 : ℕ
  z0 : ℕ
  rem : ℕ
  w : P45
  q : P45
  b : P45
  pre : RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) j0 (o+z0) w q b
  cross : ¬below74 (l:ℤ) 1 w
  count : (l:ℤ)-1≤(j0:ℤ)
  time : o+j0+z0+rem=T
  meter : Meter76 (2*l+1) rem w q b (2*(l:ℤ)-3-(j0:ℤ)) (book76 l z0) (save80 z0)

theorem Bill80.actual {l T o : ℕ} (a : Bill80 l T o) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (a.j0+a.meter.j) (o+a.z0+a.meter.z)
      a.meter.w a.meter.q a.meter.b := joinTrace70 a.pre a.meter.path

theorem Bill80.rootTime {l T o : ℕ} (a : Bill80 l T o) :
    o+a.j0+a.z0+a.meter.j+a.meter.z+a.meter.k=T := by
  have t := a.time
  have u := a.meter.time
  omega

theorem Bill80.rootClock {l T o : ℕ} (a : Bill80 l T o) :
    8*(l:ℤ)-21+3*(o:ℤ)+(a.z0:ℤ)+(if a.z0=0 then 0 else 1)≤3*(T:ℤ)+(a.meter.p:ℤ) := by
  have t := a.time
  have b := a.meter.clock
  by_cases z : a.z0=0 <;> simp [book76,save80,z] at b ⊢ <;> omega

theorem Bill80.rootQuarter {l T o : ℕ} (a : Bill80 l T o) {C : ℤ}
    (h : 4*(a.meter.p:ℤ)≤3*(a.meter.z:ℤ)+C) :
    38*(l:ℤ)-96+15*(o:ℤ)+7*(a.z0:ℤ)+(if a.z0=0 then 0 else 4)≤15*(T:ℤ)+C := by
  have t := a.time
  have b := a.meter.quarter C h
  by_cases z : a.z0=0 <;> simp [book76,save80,z] at b ⊢ <;> omega

abbrev FullClock80 (l T o : ℕ) := 3*(l:ℤ)-8+(o:ℤ)≤(T:ℤ) ∨ Nonempty (Bill80 l T o)

/-- The spent route does not discard all ordinary capacity. Its
first actual post-cut Queen can be sponsored before Bank, on
the very same budget as the fresh two-Queen route. -/
theorem routeBill80 {l T o : ℕ} {Q A : P45} (big : 9≤l)
    (opening : RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) 0 o (0,0) Q A)
    (route : 3*(l:ℤ)-4≤(T:ℤ) ∨ Nonempty (FreshCut76 l T Q A) ∨
      ∃ x : SpentCut76 l T Q A, 1≤x.z) :
    FullClock80 l (T+o) o := by
  have rootStart := originalStart74 (n:=2*l+1) (L:=(l:ℤ)) (by push_cast; omega) (by omega)
  rcases route with long|fresh|⟨a,sz⟩
  · exact Or.inl (by omega)
  · obtain ⟨a⟩ := fresh
    have pre := joinTrace70 opening a.path
    simp only [Nat.zero_add,Nat.add_zero] at pre
    have start := prefixStart68 rootStart pre
    have margin := cutMargins76 a.path a.above
    have room : width45 (2*l+1) (plus75 (freshBook76 l) 1) := by
      simp [width45,plus75,freshBook76,uf71]
      omega
    obtain ⟨y⟩ := meterTwo76 (F:=freshBook76 (l:ℤ)) (m:=(l:ℤ)-4) (by omega) margin.1
      (fun _ => le_rfl) (by intro s; change 1≤(l:ℤ)-4; omega) room a.hot start a.win
    have t := a.time
    exact Or.inr ⟨⟨a.j,0,a.k,a.w,Q,a.b,pre,a.above,margin.2,by omega,y⟩⟩
  · have path := earlyPath74 a
    have pre := joinTrace70 opening path
    simp only [Nat.zero_add] at pre
    have start := prefixStart68 rootStart pre
    have margin := cutMargins76 path a.above
    have time : a.kingCount+a.z+a.k=T := a.spent
    by_cases thick : 4≤(l:ℤ)-1-(a.z:ℤ)
    · let F := frame74 l (1+(a.z:ℤ))
      have room : width45 (2*l+1) F := by
        simp [width45,F,frame74,uf71]
        omega
      have eq : hot74 (l:ℤ) (1+(a.z:ℤ))=(fun s => F s+1) := by
        funext s
        simp [F,hot74,frame74,uf71]
        omega
      have hot := a.hot thick
      rw [eq] at hot
      have deep (s : Side42) : 2≤F s := by simp [F,frame74,uf71]; omega
      have depth (s : Side42) : book76 l a.z≤F s := by
        simp [book76,show a.z≠0 by omega,F,frame74,uf71]
        omega
      obtain ⟨y⟩ := meterOne80 (by omega) margin.1 depth deep room hot start a.tail
      have spent : save80 a.z=1 := by simp [save80,show a.z≠0 by omega]
      exact Or.inr ⟨⟨a.kingCount,a.z,a.k,a.w,a.q,a.b,pre,a.above,margin.2,by omega,spent.symm ▸ y⟩⟩
    · have d := approachEnd42 (by omega : 2≤2*l+1) start (fun s _ => margin.1 s) a.tail
      exact Or.inl (by omega)

#print axioms meterOne80
#print axioms Bill80.actual
#print axioms Bill80.rootTime
#print axioms Bill80.rootClock
#print axioms Bill80.rootQuarter
#print axioms routeBill80
end OMA.S_oeis_a225551.SolLower80
