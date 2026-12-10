import L44Five

namespace OMA.S_oeis_a225551.SolLower44
open KnightRun Shared SolLower1 SolLower10 SolLower15 SolLower41 SolLower42 SolLower43
open private apart41 changed41 from L41Rebate
open private insideTurn43 from L43Orient
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

private theorem orientedFiveBill44 {n j k : ℕ} {L : ℤ} {w q b : P41}
    (board : (n:ℤ)=2*L+1) (big : 6≤L)
    (coords : L≤w.1 ∧ L≤w.2 ∧ w.1≤L+(j:ℤ) ∧ w.2≤L+(j:ℤ))
    (pair : DiagPair n (L-5) (2*L+10) q b)
    (st : Start n w q b) (win : Win n k w q b) :
    let T := L+(j:ℤ)+3+(k:ℤ)
    3*L-4≤T ∨ 5*L+2*(j:ℤ)-30≤2*T := by
  dsimp only
  let p := max (w.1-L) (w.2-L)
  have hx : w.1-L≤p := le_max_left ..
  have hy : w.2-L≤p := le_max_right ..
  have pd : p≤(j:ℤ) := max_le (by omega) (by omega)
  have nn : 0≤p := by omega
  have sm : 2*L+p≤diag w := by
    have h : p≤w.1+w.2-2*L := max_le (by omega) (by omega)
    simp [diag]
    omega
  have ap : ∀ s, L-p≤sideDist42 n s w := by
    intro s
    cases s <;> simp [sideDist42] <;> omega
  by_cases little : p≤12
  · have b' := directionalInterior42 (by omega : 5≤n) (by omega : 2*(L-5)+2≤(n:ℤ))
      (fun s _ => ap s) pair.choose_spec.1.1 st win
    exact Or.inr (by omega)
  obtain ⟨s,ca,a|a⟩ := fullVectorGate44 (t:=L+(j:ℤ)+3) (by omega : 5≤n) (by omega : 0≤L-5)
    pair (by omega) st win
  · have ac := ap s
    unfold paid44 at a
    exact Or.inl (by omega)
  · have rt : L-12≤returnDist43 n (2*L+10) s w := by
      cases s <;> simp [returnDist43] <;> omega
    exact Or.inr (by omega)

theorem fiveBill44 {n j k : ℕ} {L : ℤ} {w b : P41}
    (board : (n:ℤ)=2*L+1) (big : 6≤L) (t : Travel43 L j w)
    (p : Five44 L b) (st : Start n w (checkQ43 L) b) (win : Win n k w (checkQ43 L) b) :
    let T := L+(j:ℤ)+3+(k:ℤ)
    3*L-4≤T ∨ 5*L+2*(j:ℤ)-30≤2*T := by
  obtain ⟨x,y,coords⟩ := insideTurn43 board t
  exact orientedFiveBill44 board big coords (fiveMount44 board big x y p)
    (turnStart43 x y st) (turnWin43 x y win)

structure FiveCut44 (n cap k0 : ℕ) (L : ℤ) (J : ℕ) (A B : P41) where
  d : ℕ
  k : ℕ
  w : P41
  b : P41
  tape : Tape41 n A (checkQ43 L) B d 0 0 false w (checkQ43 L) b
  time : d+k=k0
  travel : Travel43 L (J+d) w
  loc : Five44 L b
  st : Start n w (checkQ43 L) b
  win : Win n k w (checkQ43 L) b
  reason : J+d=cap ∨ (J+d<cap ∧ ∃ Q, WMove n w (checkQ43 L) b w Q ∧ Q≠checkQ43 L ∧
      (Attacked w Q b ∨ ∃ f, BMove n w Q b f) ∧
      ∃ t, k=t+1 ∧ ∀ f, BMove n w Q b f → f≠Q ∧ Win n t w Q f)

private theorem traceFive44 {n cap J d k : ℕ} {L : ℤ} {A B w b : P41}
    (board : (n:ℤ)=2*L+1) (big : 6≤L)
    (tape : Tape41 n A (checkQ43 L) B d 0 0 false w (checkQ43 L) b) (lim : J+d≤cap)
    (travel : Travel43 L (J+d) w) (here : Five44 L b)
    (st : Start n w (checkQ43 L) b) (win : Win n k w (checkQ43 L) b) :
    Nonempty (FiveCut44 n cap (d+k) L J A B) := by
  induction k generalizing w b d with
  | zero => exact False.elim win
  | succ k ih =>
    by_cases atCap : J+d=cap
    · exact ⟨⟨d,k+1,w,b,tape,rfl,travel,here,st,win,Or.inl atCap⟩⟩
    obtain ⟨U,Q,v,live,all⟩ := win
    rcases v with km|qm
    · have same := km.1; subst Q
      have mv : WMove n w (checkQ43 L) b U (checkQ43 L) := Or.inl km
      obtain ⟨F,rep,noc,next⟩ := fiveReply44 board big here
        (apart41 km.2.2.2.2.1 km.2.2.2.2.2)
      have adj := km.2.2.1
      have road : Travel43 L (J+(d+1)) U := by
        simp [Travel43,KAdj,abs_le] at travel adj ⊢
        omega
      have remain := ih (tape.king mv rep noc) (by omega) road next
        (stepStart st mv rep noc) (all F rep).2
      have exactClock : (d+1)+k=d+(k+1) := by omega
      exact exactClock ▸ remain
    · have same := qm.1; subst U
      have moved := changed41 qm.2.2.2.2
      exact ⟨⟨d,k+1,w,b,tape,rfl,travel,here,st,⟨w,Q,Or.inr qm,live,all⟩,
        Or.inr ⟨by omega,Q,Or.inr qm,moved,live,k,rfl,all⟩⟩⟩

theorem runFive44 {n cap J k : ℕ} {L : ℤ} {w b : P41}
    (board : (n:ℤ)=2*L+1) (big : 6≤L) (lim : J≤cap)
    (path : Travel43 L J w) (p : Five44 L b) (st : Start n w (checkQ43 L) b)
    (win : Win n k w (checkQ43 L) b) : Nonempty (FiveCut44 n cap k L J w b) := by
  simpa only [Nat.zero_add] using traceFive44 (J:=J) (d:=0) board big
    Tape41.nil (by omega) (by simpa using path) p st win

/-- Early second Queen is not a free restart. After its SAME actual
selected answer, a short continuation in this ray class must name
a third Queen before many total King steps, all directions allowed. -/
theorem thirdQueen44 {n H T₀ k cap : ℕ} {L : ℤ} (c : BoxCut43 n H T₀ L)
    (board : (n:ℤ)=2*L+1) (big : 6≤L) (sw : SW44 L c.w)
    (clock : c.k=k+1) (capStarts : c.j≤cap)
    (rate : L≤2*(cap:ℤ)) (short : L+2+(T₀:ℤ)<3*L-15)
    (all : ∀ B, BMove n c.w (checkQ43 L) c.b B → B≠checkQ43 L ∧ Win n k c.w (checkQ43 L) B) :
    ∃ B, BMove n c.w (checkQ43 L) c.b B ∧
      ∃ cut : FiveCut44 n cap k L c.j c.w B, c.j+cut.d<cap := by
  obtain ⟨B,rep,noc,p⟩ := southwestMount44 board big sw c.cell
  have d := p.choose_spec.1.1
  have f := p.choose_spec.1.2.2.2.1
  have state : Five44 L B := by
    simp [Five44,Edge,Free,DefenseLine,turn43] at d f ⊢
    omega
  have mv := southwestQueen44 board big sw c.st.1 c.cell
  obtain ⟨u⟩ := runFive44 board big capStarts c.travel state (stepStart c.st mv rep noc) (all B rep).2
  rcases u.reason with h|early
  · have bill := fiveBill44 board big u.travel u.loc u.st u.win
    have paid := u.time
    have old := c.time
    dsimp only at bill
    rcases bill with z|z <;> omega
  · exact ⟨B,rep,u,early.1⟩

#check thirdQueen44
#print axioms fiveBill44
#print axioms runFive44
#print axioms thirdQueen44
end OMA.S_oeis_a225551.SolLower44
