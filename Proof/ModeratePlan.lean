import NearWestCore
import U111Use

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper110 SolUpper111
open EdgeBridge (After atk neighbor_ok near)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 14000000

def modRoom (n d : ℕ) (x y : ℤ) : Prop :=
  75≤n ∧ 7+(d:ℤ)≤x ∧ 7+(d:ℤ)≤y ∧ x+8+(d:ℤ)≤n ∧ y+8+(d:ℤ)≤n

def modMenu (u v : P) : List P := menu110 1 1 u v zero110

theorem modMenuProof {n : ℕ} {x y : ℤ} {u v z : P}
    (x0 : 1≤x) (y0 : 1≤y) (far : x+1<n ∧ y+1<n) :
    z∈modMenu u v ↔ BMove n (shift110 x y u) (shift110 x y v)
      (shift110 x y zero110) (shift110 x y z) := by
  rw [←blackShift110 (by simpa [zero110] using far)]
  constructor <;> intro h
  all_goals
    obtain ⟨m,hh⟩ := List.mem_filter.mp h
    have close := neighbor_ok.mp m
    simp only [near,zero110,decide_eq_true_eq,abs_le,Prod.fst,Prod.snd] at close
    have X : 0≤x+z.1 := by omega
    have Y : 0≤y+z.2 := by omega
    have X1 : 0≤1+z.1 := by omega
    have Y1 : 0≤1+z.2 := by omega
    refine List.mem_filter.mpr ⟨m,?_⟩
    simpa [floors110,X,Y,X1,Y1] using hh

theorem modBounds {u v z : P} (m : z∈modMenu u v) :
    -1≤z.1 ∧ z.1≤1 ∧ -1≤z.2 ∧ z.2≤1 := by
  have close := neighbor_ok.mp (List.mem_filter.mp m).1
  simp only [near,zero110,decide_eq_true_eq,abs_le,Prod.fst,Prod.snd] at close
  omega

def modReflect (b : Bool) (p : P) : P :=
  if b then (-p.1,p.2) else p

def modLeaf (C : ℤ) (w q : P) (b : Bool) (i : ℕ) : Prop :=
  let r := (axisRows111 i).r
  i<NAxis111 ∧ r.w=modReflect b w ∧ r.q=modReflect b q ∧ (r.rank:ℤ)≤C+6

instance (C : ℤ) (w q : P) (b : Bool) (i : ℕ) : Decidable (modLeaf C w q b i) :=
  by unfold modLeaf;infer_instance

theorem modLeafSound {n k d : ℕ} {x y C : ℤ} {w q : P} {b : Bool} {i : ℕ}
    (room : modRoom n d x y) (cap : k≤n-3) (cash : 2*y+C≤(k:ℤ))
    (p : modLeaf C w q b i) :
    Win n k (shift110 x y w) (shift110 x y q) (shift110 x y zero110) := by
  have large := room.1
  simp only [modRoom] at room
  obtain ⟨idx,W,Q,R⟩ := p
  cases b
  · have u := axisWin111 axisRows111 axisTails111 NAxis111 NAxisTail111
        verifiedAxis111 verifiedAxisTail111 large k (i:=i) (x:=x) (y:=y)
        idx cap (by omega) (by omega) (by omega) (by omega)
    rw [W,Q] at u
    simpa [modReflect,zero110,shift110] using u
  · let m := (n:ℤ)-1-x
    have u := axisWin111 axisRows111 axisTails111 NAxis111 NAxisTail111
        verifiedAxis111 verifiedAxisTail111 large k (i:=i) (x:=m) (y:=y)
        idx cap (by dsimp [m];omega) (by dsimp [m];omega) (by omega) (by omega)
    rw [W,Q] at u
    have v := DeepArrival.FileMirror.rotateWin u
    convert v using 1 <;>
      simp [modReflect,DeepArrival.FileMirror.rot,Prod.ext_iff,shift110,zero110,m] <;> omega

inductive NorthPlan : ℕ → Type
  | leaf {d : ℕ} (mirror : Bool) (i : ℕ) : NorthPlan d
  | step {d : ℕ} (u v : P) (children : P → NorthPlan d) : NorthPlan (d+1)

def modNext {d : ℕ} (plans : List (P × NorthPlan d)) (z : P) : NorthPlan d :=
  ((plans.find? fun v => v.1=z).map Prod.snd).getD (.leaf false NAxis111)

def modAfterCheck (u v : P) (ok : P→Bool) : Bool :=
  let xs := modMenu u v
  (atk u v zero110 || !xs.isEmpty) && xs.all (fun z => decide (z≠v) && ok z)

def modAudit : (d : ℕ) → ℤ → P → P → NorthPlan d → Bool
  | 0, C, w, q, .leaf b i => decide (modLeaf C w q b i)
  | _+1, C, w, q, .leaf b i => decide (modLeaf C w q b i)
  | d+1, C, w, q, .step u v ts =>
    (fit110 (-7) 7 u && fit110 (-7) 7 v && geomWhite110 w q zero110 u v) &&
    modAfterCheck u v (fun z => modAudit d (C-1-2*z.2) (minus110 u z) (minus110 v z) (ts z))

theorem modBoard {n d : ℕ} {x y : ℤ} {p : P} (room : modRoom n d x y)
    (fit : fit110 (-7) 7 p=true) : OnBoard n (shift110 x y p) := by
  have h : -7≤p.1 ∧ p.1≤7 ∧ -7≤p.2 ∧ p.2≤7 := of_decide_eq_true fit
  simp [OnBoard,shift110]
  simp [modRoom] at room
  omega

theorem modAfterSound {n k d : ℕ} {x y : ℤ} {u v : P} {ok : P→Bool}
    (room : modRoom n d x y) (pass : modAfterCheck u v ok=true)
    (win : ∀ f∈modMenu u v, ok f=true →
        Win n k (shift110 x y u) (shift110 x y v) (shift110 x y f)) :
    After n k (shift110 x y u) (shift110 x y v) (shift110 x y zero110) := by
  simp only [modAfterCheck,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at pass
  have near := room
  simp only [modRoom] at near
  have m (f : P) := modMenuProof (n:=n) (x:=x) (y:=y) (u:=u) (v:=v) (z:=f)
    (by omega) (by omega) (by omega)
  refine ⟨?_,?_⟩
  · rcases pass.1 with ch|non
    · exact Or.inl (attackShift110.mp ch)
    · obtain ⟨f,mem⟩ := List.exists_mem_of_ne_nil _ (by simpa using non)
      exact Or.inr ⟨shift110 x y f,(m f).mp mem⟩
  · intro f fm
    obtain ⟨z,rfl⟩ := unshift110 x y f
    have mz := (m z).mpr fm
    have hn := List.all_eq_true.mp pass.2 z mz
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hn
    exact ⟨fun eq=>hn.1 (shiftInj110.mp eq),win z mz hn.2⟩

theorem modChild {n d : ℕ} {x y : ℤ} {u v z : P}
    (room : modRoom n (d+1) x y) (m : z∈modMenu u v) :
    modRoom n d (x+z.1) (y+z.2) := by
  have dz := modBounds m
  simp only [modRoom] at room ⊢
  omega

theorem modPlanSound (d : ℕ) : ∀ {n k : ℕ} {x y C : ℤ} {w q : P} {p : NorthPlan d},
    modRoom n d x y → d≤k → k≤n-3 → 2*y+C≤(k:ℤ) → modAudit d C w q p=true →
    Win n k (shift110 x y w) (shift110 x y q) (shift110 x y zero110) := by
  induction d with
  | zero =>
    intro n k x y C w q p room hrs cap cash good
    cases p with
    | leaf b i => exact modLeafSound room cap cash (of_decide_eq_true good)
  | succ d ih =>
    intro n k x y C w q p room hrs cap cash good
    cases p with
    | leaf b i => exact modLeafSound room cap cash (of_decide_eq_true good)
    | step u v cs =>
      cases k with
      | zero => omega
      | succ k =>
        simp only [modAudit,Bool.and_eq_true] at good
        obtain ⟨⟨⟨ua,va⟩,mv⟩,rest⟩ := good
        refine ⟨_,_,whiteShift110 (modBoard room ua) (modBoard room va) mv,
           modAfterSound room rest ?_⟩
        intro f fm check
        have t := ih (modChild room fm) (by omega : d≤k) (by omega)
          (by omega : 2*(y+f.2)+(C-1-2*f.2)≤(k:ℤ)) check
        rw [linkShift110,linkShift110] at t
        convert t using 1 <;> simp [shift110,zero110]

#print axioms modPlanSound
end OMA.S_oeis_a225551.NearWestTrial
