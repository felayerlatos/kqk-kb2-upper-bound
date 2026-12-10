import L45Bank
import L45Clip

namespace OMA.S_oeis_a225551.SolLower46
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower45
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def blackGap46 (n k : ℕ) (b : P45) (s : Side42) : ℤ :=
  sideDist42 n s b+1-(k:ℤ)

def whiteGap46 (n k : ℕ) (w : P45) (s : Side42) : ℤ :=
  sideDist42 n s w-1-(k:ℤ)

def reopen46 (n k : ℕ) (w b : P45) (s : Side42) : ℤ :=
  max 0 (max (blackGap46 n k b s) (whiteGap46 n k w s))

/-- Exact added clock to make this necessary test pass again.
This is not a claim that the candidate side can actually be mated. -/
theorem reopenIff46 {n k x : ℕ} {w b : P45} {s : Side42} :
    Eligible42 n (k+x) w b s ↔ reopen46 n k w b s≤(x:ℤ) := by
  simp [Eligible42,reopen46,blackGap46,whiteGap46,max_le_iff] <;> omega

theorem gapsStep46 {n k : ℕ} {w q b U Q f : P45} {s : Side42}
    (mv : WMove n w q b U Q) (reply : BMove n U Q b f) :
    blackGap46 n (k+1) b s≤blackGap46 n k f s ∧
    whiteGap46 n (k+1) w s≤whiteGap46 n k U s := by
  have a := (abs_le.mp (kingSide42 (n:=n) s reply.2.1)).2
  have z := whiteSide42 s mv
  unfold blackGap46 whiteGap46
  constructor <;> omega

theorem reopenStep46 {n k : ℕ} {w q b U Q f : P45} {s : Side42}
    (mv : WMove n w q b U Q) (reply : BMove n U Q b f) :
    reopen46 n (k+1) w b s≤reopen46 n k U f s := by
  have h := gapsStep46 (k:=k) (s:=s) mv reply
  unfold reopen46
  exact max_le_max (le_refl _) (max_le_max h.1 h.2)

theorem tapeCandidate46 {n j z d : ℕ} {A P C w q b : P45} {last : Bool}
    (t : Tape41 n A P C j z d last w q b) {s : Side42} {k : ℕ}
    (eligible : Eligible42 n k w b s) : Eligible42 n (j+z+k) A C s := by
  induction t generalizing k with
  | nil => simpa using eligible
  | @king j z d last w q b U f p mv rep nc ih =>
    have t := ih (eligibleBack42 mv rep eligible)
    have same : j+z+(k+1)=(j+1)+z+k := by omega
    exact same ▸ t
  | @queen j z d last w q b Q f p mv dq rep nc ih =>
    have t := ih (eligibleBack42 mv rep eligible)
    have same : j+z+(k+1)=j+(z+1)+k := by omega
    exact same ▸ t

def opposite46 : Side42 → Side42
  | .west => .east | .east => .west | .south => .north | .north => .south

inductive View46 where
  | se | sw | ne | nw | wn | ws | en | es
  deriving DecidableEq

def retired46 : View46 → Side42
  | .se | .sw => .south | .ne | .nw => .north
  | .wn | .ws => .west | .en | .es => .east

def target46 : View46 → Side42
  | .se | .ne => .east | .sw | .nw => .west
  | .wn | .en => .north | .ws | .es => .south

def view46 (n : ℕ) (v : View46) (p : P45) : P45 := let E := (n:ℤ)-1
  match v with
  | .se => p
  | .sw => (E-p.1,p.2)
  | .ne => (p.1,E-p.2)
  | .nw => (E-p.1,E-p.2)
  | .wn => (p.2,p.1)
  | .ws => (E-p.2,p.1)
  | .en => (p.2,E-p.1)
  | .es => (E-p.2,E-p.1)

def inverse46 : View46 → View46
  | .ws => .en | .en => .ws
  | v => v

def put46 (n : ℕ) (v : View46) (p : P45) : P45 := view46 n (inverse46 v) p

@[simp] theorem viewPut46 (n : ℕ) (v : View46) (p : P45) :
    view46 n v (put46 n v p)=p := by
  cases v <;> simp [view46,put46,inverse46,Prod.ext_iff]

@[simp] theorem putView46 (n : ℕ) (v : View46) (p : P45) :
    put46 n v (view46 n v p)=p := by
  cases v <;> simp [view46,put46,inverse46,Prod.ext_iff]

theorem viewBoard46 (n : ℕ) (v : View46) (p : P45) :
    OnBoard n (view46 n v p) ↔ OnBoard n p := by
  cases v <;> simp [view46,OnBoard] <;> omega

theorem viewAdj46 (n : ℕ) (v : View46) (p q : P45) :
    KAdj (view46 n v p) (view46 n v q) ↔ KAdj p q := by
  cases v <;> simp [view46,KAdj,Prod.ext_iff,abs_le] <;> omega

theorem viewLine46 (n : ℕ) (v : View46) (p q : P45) :
    DefenseLine (view46 n v p) (view46 n v q) ↔ DefenseLine p q := by
  cases v <;> simp [view46,DefenseLine] <;> omega

theorem viewX46 (n : ℕ) (v : View46) (p : P45) :
    (view46 n v p).1=sideDist42 n (opposite46 (target46 v)) p := by
  cases v <;> rfl

theorem viewTarget46 (n : ℕ) (v : View46) (p : P45) :
    (n:ℤ)-1-(view46 n v p).1=sideDist42 n (target46 v) p := by
  cases v <;> simp [view46,target46,sideDist42]

theorem viewY46 (n : ℕ) (v : View46) (p : P45) :
    (view46 n v p).2=sideDist42 n (retired46 v) p := by
  cases v <;> rfl

theorem oppDepth46 (n : ℕ) (s : Side42) (p : P45) :
    sideDist42 n (opposite46 s) p=(n:ℤ)-1-sideDist42 n s p := by
  cases s <;> simp [opposite46,sideDist42]

theorem chooseView46 {r a : Side42} (notSame : a≠r) (notOpp : a≠opposite46 r) :
    ∃ v, retired46 v=r ∧ target46 v=a := by
  cases r <;> cases a <;> simp [opposite46] at notSame notOpp
  all_goals first
    | exact ⟨.se,rfl,rfl⟩ | exact ⟨.sw,rfl,rfl⟩ | exact ⟨.ne,rfl,rfl⟩ | exact ⟨.nw,rfl,rfl⟩
    | exact ⟨.wn,rfl,rfl⟩ | exact ⟨.ws,rfl,rfl⟩ | exact ⟨.en,rfl,rfl⟩ | exact ⟨.es,rfl,rfl⟩

theorem sidesView46 (v : View46) (s : Side42) :
    s=retired46 v ∨ s=opposite46 (retired46 v) ∨
      s=target46 v ∨ s=opposite46 (target46 v) := by
  cases v <;> cases s <;> decide

/-- If a rail is no longer eligible while Black is only 0/1 from
it, White is too far from the rail, and Black then excludes the
opposite true edge as well on that very same clock. -/
theorem retiredNear46 {n k : ℕ} {w b : P45} {r : Side42}
    (enough : 2≤k) (wBoard : OnBoard n w) (near : sideDist42 n r b≤1)
    (dead : ¬Eligible42 n k w b r) :
    (k:ℤ)+2≤sideDist42 n r w ∧ ¬Eligible42 n k w b (opposite46 r) := by
  have hi : sideDist42 n r w≤(n:ℤ)-1 := by
    cases r <;> simp [sideDist42,OnBoard] at wBoard ⊢ <;> omega
  have far : (k:ℤ)+2≤sideDist42 n r w := by
    by_contra! h
    exact dead ⟨by omega,by omega⟩
  refine ⟨far,?_⟩
  intro can
  have o := oppDepth46 n r b
  have h := can.1
  omega

/-- With a real sole target, there is space to retreat two columns
away from it. The optional target-side slot requires one old layer. -/
theorem railRoom46 {n k : ℕ} {v : View46} {w b : P45}
    (wBoard : OnBoard n w) (far : (k:ℤ)+2≤(view46 n v w).2)
    (can : Eligible42 n k w b (target46 v)) :
    3≤(view46 n v b).1 := by
  have wb := (viewBoard46 n v w).2 wBoard
  have xmax := wb.2.2.2
  have bx := viewTarget46 n v b
  have clock := can.1
  omega

def Only46 (n k : ℕ) (w b : P45) (a : Side42) : Prop :=
    ∀ s, Eligible42 n k w b s → s=a

theorem onlyStep46 {n k : ℕ} {w q b U Q f : P45} {a : Side42}
    (old : Only46 n (k+1) w b a) (mv : WMove n w q b U Q)
    (rep : BMove n U Q b f) : Only46 n k U f a :=
  fun s h => old s (eligibleBack42 mv rep h)

theorem onlyExists46 {n k : ℕ} {w q b : P45} {a : Side42}
    (nn : 2≤n) (only : Only46 n k w b a) (st : Start n w q b) (win : Win n k w q b) :
    Eligible42 n k w b a := by
  obtain ⟨s,h⟩ := hasEligible42 nn st win
  simpa only [only s h] using h

#print axioms reopenIff46
#print axioms reopenStep46
#print axioms tapeCandidate46
#print axioms viewLine46
#print axioms chooseView46
#print axioms retiredNear46
#print axioms railRoom46
end OMA.S_oeis_a225551.SolLower46
