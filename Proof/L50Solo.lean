import L50Front

namespace OMA.S_oeis_a225551.SolLower50
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower43 SolLower45 SolLower46
open SolLower47 SolLower48 SolLower49
open private sameRow49 from L49Gate
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def soloQ50 (L : ℤ) (g : ℕ) : P45 := loc45 L ((g:ℤ)+5) (-(g:ℤ)-1)
def soloSafe50 (L : ℤ) (g : ℕ) : P45 := loc45 L ((g:ℤ)+3) (-(g:ℤ))
def soloU50 (L : ℤ) (g : ℕ) : P45 := loc45 L ((g:ℤ)+1) (-(g:ℤ)-3)

local macro "soloGeo50" : tactic =>
  `(tactic| (simp [tightW50,tightB50,soloQ50,soloSafe50,soloU50,wMarch50,bMarch50,
    nose50,muzzle50,longQ50,loc45,OnBoard,KAdj,DefenseLine,sideDist42,cap50,eastWestOffset49,
    lead49,sumDepth49,Eligible42,Prod.ext_iff,abs_le] at * <;> omega))

/-- Earlier single-overrun pattern. The queen covers the entire
top row, the centre of the other two spare candidates, and the
white king covers the rest. The sole reply moves down and right. -/
theorem loneReply50 {n g : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1)
    (pos : 1≤g) (room : (g:ℤ)+8≤L) (f : P45) :
    BMove n (soloU50 L g) (soloQ50 L g) (nose50 L ((g:ℤ)+3)) f ↔ f=tightB50 L g := by
  constructor
  · intro rep
    have hop := rep.2.1
    have apart := rep.2.2.2.1
    have npc : f≠soloQ50 L g := by soloGeo50
    have avoid := rep.2.2.2.2.resolve_left npc
    have yTop : f.2≠L-(g:ℤ)-1 := by
      intro atTop
      exact avoid (sameRow49 (Ne.symm npc) (by soloGeo50) (by soloGeo50))
    have noWest : L+(g:ℤ)+3≤f.1 := by
      by_contra! h
      exact apart (by soloGeo50)
    have centre : f.1=L+(g:ℤ)+3 → f.2=L-(g:ℤ)-3 → False := by
      intro x y
      apply avoid
      refine ⟨(-1,-1),by decide,2,by decide,by soloGeo50,?_⟩
      intro i lo hi hit
      have once : i=1 := by omega
      subst i
      soloGeo50
    have ray : f.2=L-(g:ℤ)-2 → False := by
      intro y
      by_cases x : f.1=L+(g:ℤ)+3
      · have notHere : f≠nose50 L ((g:ℤ)+3) := Ne.symm hop.1
        exact notHere (by soloGeo50)
      · exact avoid (nearQueen46 (by soloGeo50))
    have y : f.2=L-(g:ℤ)-3 := by
      have noMiddle : f.2≠L-(g:ℤ)-2 := ray
      soloGeo50
    have x : f.1≠L+(g:ℤ)+3 := fun x=>centre x y
    soloGeo50
  · intro h
    subst f
    exact ⟨by soloGeo50,by soloGeo50,by soloGeo50,by soloGeo50,
      Or.inr (centre_not_attacked (by soloGeo50))⟩

theorem soloBranches50 {n g : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1)
    (pos : 1≤g) (room : (g:ℤ)+8≤L) :
    let w := wMarch50 L (g+1)
    let B := bMarch50 L (g+1)
    let Q := soloQ50 L g
    let bad := nose50 L ((g:ℤ)+3)
    let good := soloSafe50 L g
    WMove n w (checkQ43 L) B w Q ∧
    (∀ f, BMove n w Q B f → f≠Q) ∧
    BMove n w Q B bad ∧ BMove n w Q B good ∧
    Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) (g+1) 1 0 true w Q bad ∧
    Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) (g+1) 1 0 true w Q good := by
  dsimp only
  have tape := march50 (i:=g+1) board (by omega)
  have mv : WMove n (wMarch50 L (g+1)) (checkQ43 L) (bMarch50 L (g+1))
        (wMarch50 L (g+1)) (soloQ50 L g) := by
    right
    refine ⟨rfl,by soloGeo50,by soloGeo50,by soloGeo50,(1,-1),by decide,g+3,by omega,by soloGeo50,?_⟩
    intro i lo hi clash
    rcases clash with h|h <;> soloGeo50
  have noc (f : P45) (r : BMove n (wMarch50 L (g+1)) (soloQ50 L g) (bMarch50 L (g+1)) f) :
      f≠soloQ50 L g := by
    have hop := r.2.1
    soloGeo50
  have bad : BMove n (wMarch50 L (g+1)) (soloQ50 L g) (bMarch50 L (g+1))
      (nose50 L ((g:ℤ)+3)) :=
    ⟨by soloGeo50,by soloGeo50,by soloGeo50,by soloGeo50,
      Or.inr (centre_not_attacked (by soloGeo50))⟩
  have good : BMove n (wMarch50 L (g+1)) (soloQ50 L g) (bMarch50 L (g+1)) (soloSafe50 L g) :=
    ⟨by soloGeo50,by soloGeo50,by soloGeo50,by soloGeo50,
      Or.inr (centre_not_attacked (by soloGeo50))⟩
  have ch : soloQ50 L g≠checkQ43 L := by soloGeo50
  exact ⟨mv,noc,bad,good,tape.queen mv ch bad (noc _ bad),tape.queen mv ch good (noc _ good)⟩

/-- This is an earlier failure of the all-candidate inequality,
NOT a conflict between two independently satisfiable faces. -/
theorem earlierSingle50 {n g : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1)
    (pos : 1≤g) (room : (g:ℤ)+8≤L) :
    let w := wMarch50 L (g+1)
    let q := soloQ50 L g
    let b := nose50 L ((g:ℤ)+3)
    let k := remain50 L g+1
    WMove n w q b (soloU50 L g) q ∧
    LeadSafe49 n (g+2) k (cap50 (g:ℤ)) (lowWhite43 L) (westSeat43 L) w b ∧
    Eligible42 n k w b .east ∧ Eligible42 n k w b .south ∧
    (∃ f, BMove n (soloU50 L g) q b f) ∧
    ∀ f, BMove n (soloU50 L g) q b f →
      Eligible42 n (remain50 L g) (soloU50 L g) f .east ∧
      Eligible42 n (remain50 L g) (soloU50 L g) f .south ∧
      cap50 (g:ℤ) .south<lead49 n .south (lowWhite43 L) (westSeat43 L) (soloU50 L g) f (g+3) := by
  dsimp only
  have time : (remain50 L g:ℤ)=2*L-2*(g:ℤ)-8 := by unfold remain50; omega
  refine ⟨Or.inl ⟨rfl,by soloGeo50,by soloGeo50,by soloGeo50,by soloGeo50,by soloGeo50⟩,
    fun a _=>pivotSafe50 a,by soloGeo50,by soloGeo50,
    ⟨tightB50 L g,(loneReply50 board pos room _).2 rfl⟩,?_⟩
  intro f r
  have h := (loneReply50 board pos room f).1 r
  subst f
  exact ⟨by soloGeo50,by soloGeo50,by soloGeo50⟩

/-- Better response to the SAME preceding queen move buys at
least one genuine layer on every face. No reply can spend more
than one next round, even if White chooses a new direction. -/
theorem earlyRoom50 {n g : ℕ} {L : ℤ} {U V f : P45}
    (mv : WMove n (wMarch50 L (g+1)) (soloQ50 L g) (soloSafe50 L g) U V)
    (rep : BMove n U V (soloSafe50 L g) f) :
    LeadSafe49 n (g+3) (remain50 L g) (cap50 (g:ℤ)) (lowWhite43 L) (westSeat43 L) U f := by
  have stock (a : Side42) : lead49 n a (lowWhite43 L) (westSeat43 L)
      (wMarch50 L (g+1)) (soloSafe50 L g) (g+2)<cap50 (g:ℤ) a := by
    cases a <;> soloGeo50
  intro a _
  have bill := (leadRound49 (a:=a) (s:=g+2) (A:=lowWhite43 L) (C:=westSeat43 L) mv rep).1
  have diff : g+2+1=g+3 := by omega
  rw [diff] at bill
  have h := stock a
  omega


theorem rootSingle50 (l g : ℕ) (even : l%2=0) (pos : 1≤g) (room : g+8≤l) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l+1+(g+1)) 4
      (wMarch50 (l:ℤ) (g+1)) (soloQ50 (l:ℤ) g) (nose50 (l:ℤ) ((g:ℤ)+3)) ∧
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l+1+(g+1)) 4
      (wMarch50 (l:ℤ) (g+1)) (soloQ50 (l:ℤ) g) (soloSafe50 (l:ℤ) g) := by
  have board : ((2*l+1:ℕ):ℤ)=2*(l:ℤ)+1 := by omega
  have entry := namedPrefix50 l (by omega) even
  obtain ⟨_,_,_,_,bad,good⟩ := soloBranches50 board pos (by omega)
  exact ⟨appendRoot50 entry bad,appendRoot50 entry good⟩

#print axioms rootSingle50

#print axioms loneReply50
#print axioms soloBranches50
#print axioms earlierSingle50
#print axioms earlyRoom50
end OMA.S_oeis_a225551.SolLower50
