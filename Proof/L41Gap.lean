import L41Root
import L11Hinge

namespace OMA.S_oeis_a225551.SolLower41
open KnightRun Shared SolLower1 SolLower4 SolLower8 SolLower38
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev faceDist41 (n : ℕ) (a : Axis4) (p : P41) : ℤ :=
  ((coreFrame n a).toFun p).2

private theorem faceDepth41 {n : ℕ} (a : Axis4) (p : P41) :
    depth41 n p≤faceDist41 n a p := by
  cases a <;> simp [depth41,faceDist41,coreFrame,Frame4.identity,Frame4.transpose,
    Frame4.mirror,Frame4.chain,DeepArrival.FileMirror.rot] <;> omega

private theorem frameDeep41 {n : ℕ} {g : ℤ} {b : P41}
    (a : Axis4) (ed : Edge n g b) : Edge n g ((coreFrame n a).toFun b) := by
  cases a <;> simp [Edge,coreFrame,Frame4.identity,Frame4.transpose,
    Frame4.mirror,Frame4.chain,DeepArrival.FileMirror.rot] at ed ⊢ <;> omega

private theorem frameStep41 {n : ℕ} {w U : P41} (a : Axis4)
    (m : KAdj w U) : |faceDist41 n a w-faceDist41 n a U|≤1 := by
  cases a <;> simp [KAdj,abs_le,faceDist41,coreFrame,Frame4.identity,Frame4.transpose,
    Frame4.mirror,Frame4.chain,DeepArrival.FileMirror.rot] at m ⊢ <;> omega

/-- A real fixed half-plane with room for r further King steps, even
interspersed with Queen resets. Queen relocations do not consume r. -/
structure Buffer41 (n : ℕ) (a : Axis4) (H m : ℤ) (r : ℕ) (w q b : P41) : Prop where
  floor : 0≤m
  room : 2*m+2≤(n:ℤ)
  pair : SolLower10.Pair n m H ((coreFrame n a).toFun q) ((coreFrame n a).toFun b)
  margin : H+2+(r:ℤ)≤faceDist41 n a w

theorem bufferedDepth41 {n r : ℕ} {a : Axis4} {H m : ℤ} {w q b : P41}
    (s : Buffer41 n a H m r w q b) : Edge n m b := by
  let F := coreFrame n a
  have hp : Edge n m (F.toFun b) := SolLower10.pairDepth s.pair
  have rev := F.depth hp
  rwa [F.left] at rev

theorem mount41 {n r : ℕ} (a : Axis4) {m : ℤ} {w Q b : P41}
    (gap : faceDist41 n a b+2+(r:ℤ)≤faceDist41 n a w)
    (deep : Edge n m b) (mature : 1≤m) (fits : 2*m+2≤(n:ℤ)) (notBlack : Q≠b) :
    ∃ f, BMove n w Q b f ∧
      (f=Q ∨ Buffer41 n a (faceDist41 n a b) (m-1) r w Q f) := by
  let F := coreFrame n a
  have distinct : F.toFun Q≠F.toFun b := fun h => notBlack (by simpa only [F.left] using congrArg F.back h)
  obtain ⟨f,bm,cap|seats⟩ := SolLower10.reset mature fits (frameDeep41 a deep) (le_refl _)
    (by omega : faceDist41 n a b+2≤faceDist41 n a w) distinct
  · exact ⟨F.back f,F.reply bm,Or.inl (by rw [cap,F.left])⟩
  · refine ⟨F.back f,F.reply bm,Or.inr ⟨by omega,by omega,?_,gap⟩⟩
    change SolLower10.Pair n (m-1) (F.toFun b).2 (F.toFun Q) (F.toFun (F.back f))
    rw [F.right]
    exact seats

theorem bufferKing41 {n r : ℕ} {a : Axis4} {H m : ℤ} {w q b U : P41}
    (s : Buffer41 n a H m (r+1) w q b) (king : KAdj w U) :
    ∃ f, BMove n U q b f ∧ Buffer41 n a H m r U q f := by
  let F := coreFrame n a
  have walk := (abs_le.mp (frameStep41 (n:=n) a king)).2
  have sep := s.margin
  have left : H+2+(r:ℤ)≤faceDist41 n a U := by omega
  obtain ⟨f,rep,seats⟩ := SolLower10.walk s.floor
    (by omega : H+2≤faceDist41 n a U) s.pair
  refine ⟨F.back f,F.reply rep,⟨s.floor,s.room,?_,left⟩⟩
  change SolLower10.Pair n m H (F.toFun q) (F.toFun (F.back f))
  rw [F.right]
  exact seats

theorem bufferQueen41 {n r : ℕ} {a : Axis4} {H m : ℤ} {w q b Q : P41}
    (s : Buffer41 n a H m r w q b) (mature : 1≤m) (no : Q≠b) :
    ∃ f, BMove n w Q b f ∧ (f=Q ∨ Buffer41 n a H (m-1) r w Q f) := by
  let F := coreFrame n a
  have distinct : F.toFun Q≠F.toFun b := fun h => no (by simpa only [F.left] using congrArg F.back h)
  have wk := s.margin
  have avail := s.room
  obtain ⟨f,bm,cap|seats⟩ := SolLower10.reset mature s.room (SolLower10.pairDepth s.pair)
    s.pair.choose_spec.2.1 (by omega : H+2≤faceDist41 n a w) distinct
  · exact ⟨F.back f,F.reply bm,Or.inl (by rw [cap,F.left])⟩
  · refine ⟨F.back f,F.reply bm,Or.inr ⟨by omega,by omega,?_,wk⟩⟩
    change SolLower10.Pair n (m-1) H (F.toFun Q) (F.toFun (F.back f))
    rw [F.right]
    exact seats

/-- Positive if the white king is farther from this edge. -/
def lead41 (n : ℕ) (a : Axis4) (w b : P41) : ℤ :=
  faceDist41 n a w-faceDist41 n a b

/-- A real 2-layer drop during Q,K used the SAME signed edge for both
black steps. Even a maximally fast White King gains only one square. -/
theorem doubleDrop41 {n : ℕ} {a : Axis4} {w U b f z : P41}
    (king : KAdj w U) (reply₁ : KAdj b f) (reply₂ : KAdj f z)
    (drop : depth41 n z=depth41 n b-2)
    (active : faceDist41 n a z=depth41 n z) :
    faceDist41 n a b=depth41 n b ∧ faceDist41 n a f=depth41 n b-1 ∧
    lead41 n a w b+1≤lead41 n a U z := by
  have start := faceDepth41 (n:=n) a b
  have h := (abs_le.mp (frameStep41 (n:=n) a king)).2
  have h₁ := (abs_le.mp (frameStep41 (n:=n) a reply₁)).2
  have h₂ := (abs_le.mp (frameStep41 (n:=n) a reply₂)).2
  unfold lead41
  omega

/-- Each counted pair is a real Queen round then a real King round,
with no alternating mating edge and with an actual two-layer loss. -/
inductive Fall41 (n : ℕ) (a : Axis4) (A P C : P41) :
    ℕ → P41 → P41 → P41 → Prop
  | nil : Fall41 n a A P C 0 A P C
  | more {i : ℕ} {w q b Q f U z : P41} :
      Fall41 n a A P C i w q b →
      WMove n w q b w Q → Q≠q → BMove n w Q b f → f≠Q →
      WMove n w Q f U Q → KAdj w U → BMove n U Q f z → z≠Q →
      depth41 n z=depth41 n b-2 → faceDist41 n a z=depth41 n z →
      Fall41 n a A P C (i+1) U Q z

theorem fallsLead41 {n i : ℕ} {a : Axis4} {A P C w q b : P41}
    (p : Fall41 n a A P C i w q b) :
    lead41 n a A C+(i:ℤ)≤lead41 n a w b := by
  induction p with
  | nil => simp
  | more _ _ _ h₁ _ _ m h₂ _ drop active ih =>
    have gain := (doubleDrop41 m h₁.2.1 h₂.2.1 drop active).2.2
    omega

/-- At a lower38 contact there are at most three squares of initial
lead in the wrong direction, for any one of the four true edges. -/
theorem contactLead41 {n : ℕ} {L d : ℤ} {w b : P41}
    (a : Axis4) (near : ¬modeWide38 L d w b) :
    -3≤lead41 n a w b := by
  have close : ¬Far38 w b := fun f => near (Or.inr f)
  cases a <;> simp [Far38,lead41,faceDist41,coreFrame,Frame4.identity,
    Frame4.transpose,Frame4.mirror,Frame4.chain,DeepArrival.FileMirror.rot] at close ⊢ <;> omega

/-- A seventh successive Q,K double-loss along one edge is not
forced. Before seeing the next King move, choose a single actual
reply to the Queen that protects one layer through all King replies. -/
theorem sameFaceCooldown41 {n i : ℕ} {L d m : ℤ} {a : Axis4} {A P C w q b Q : P41}
    (near : ¬modeWide38 L d A C) (line : Fall41 n a A P C i w q b)
    (six : 6≤i) (deep : Edge n m b) (pos : 1≤m) (room : 2*m+2≤(n:ℤ)) (no : Q≠b) :
    ∃ f, BMove n w Q b f ∧
      (f=Q ∨ Buffer41 n a (faceDist41 n a b) (m-1) 1 w Q f) := by
  have rise := fallsLead41 line
  have lead := contactLead41 (n:=n) a near
  unfold lead41 at rise lead
  exact mount41 a (by omega) deep pos room no

/-- Every leaf in the old named two-turn breach has the new buffer,
not just the leaf chosen when looking at the next queen move. -/
theorem afterBreach41 {s : ℕ} {w b Q : P41}
    (room : 1≤s) (y : w.2=(s:ℤ)+5 ∧ b.2=(s:ℤ)+8)
    (x : (s:ℤ)+2≤b.1 ∧ b.1≤(s:ℤ)+6) (no : Q≠b) :
    ∃ f, BMove (2*s+9) w Q b f ∧
      (f=Q ∨ Buffer41 (2*s+9) .south (faceDist41 (2*s+9) .south b) ((s:ℤ)-1) 1 w Q f) := by
  apply mount41 (a:=.south)
  · simp [faceDist41,coreFrame,Frame4.identity,Frame4.transpose,Frame4.mirror,
      Frame4.chain,DeepArrival.FileMirror.rot]; omega
  · simp [Edge]; omega
  · omega
  · omega
  · exact no

#check SolLower8.twoTurnBreak
#print axioms mount41
#print axioms bufferKing41
#print axioms bufferQueen41
#print axioms doubleDrop41
#print axioms sameFaceCooldown41
#print axioms afterBreach41
end OMA.S_oeis_a225551.SolLower41
