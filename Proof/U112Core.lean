import U111Final

namespace OMA.S_oeis_a225551.SolUpper112
open KnightRun Shared SolUpper110 SolUpper111 EdgeBridge
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000

def room112 (n : ℕ) (x y : ℤ) : Prop :=
  75≤n ∧ 9≤x ∧ 9≤y ∧ x+10≤n ∧ y+10≤n

def box112 (r : ℤ) (u : P) : Prop :=
  -r≤u.1 ∧ u.1≤r ∧ -r≤u.2 ∧ u.2≤r

instance (r : ℤ) (p : P) : Decidable (box112 r p) := by
  unfold box112
  infer_instance

theorem boardRoom112 {n : ℕ} {x y : ℤ} {z : P} (space : room112 n x y)
    (fit : box112 6 z) : OnBoard n (shift110 x y z) := by
  simp only [room112,box112] at space fit
  simp only [OnBoard,shift110]
  omega

def localMenu112 (w q b : P) : List P := menu110 10 10 w q b

theorem menuReal112 {n : ℕ} {x y : ℤ} {w q b f : P}
    (space : room112 n x y) (bx : box112 2 b) :
    f∈localMenu112 w q b ↔
      BMove n (shift110 x y w) (shift110 x y q) (shift110 x y b) (shift110 x y f) := by
  simp only [room112,box112] at space bx
  rw [←blackShift110 (by omega)]
  exact menuSat110 (by omega)

theorem afterSound112 {n k : ℕ} {x y : ℤ} {u v b : P}
    (space : room112 n x y) (small : box112 2 b)
    (live : (localMenu112 u v b) ≠ [])
    (children : ∀ f∈localMenu112 u v b, f≠v ∧
      Win n k (shift110 x y u) (shift110 x y v) (shift110 x y f)) :
    EdgeBridge.After n k (shift110 x y u) (shift110 x y v) (shift110 x y b) := by
  have menu (f : P) := menuReal112 (w:=u) (q:=v) (f:=f) space small
  refine ⟨?_,?_⟩
  · obtain ⟨z,mem⟩ := List.exists_mem_of_ne_nil _ live
    exact Or.inr ⟨shift110 x y z,(menu z).1 mem⟩
  · intro z legal
    obtain ⟨f,rfl⟩ := unshift110 x y z
    obtain ⟨ne,w⟩ := children f ((menu f).2 legal)
    exact ⟨fun e=>ne (shiftInj110.mp e),w⟩

inductive Axis112 | north | west

def orient112 (a : Axis112) (u : P) : P :=
  match a with
  | .north => u
  | .west => u.swap

def debit112 (a : Axis112) (p : P) : ℤ := 2*(orient112 a p).2
def select112 (a : Axis112) (Cn Cw : ℤ) : ℤ :=
  match a with
  | .north => Cn
  | .west => Cw

def LeafOK112 (Cn Cw : ℤ) (w q b : P) (a : Axis112) (id : ℕ) : Prop :=
  let r := (axisRows111 id).r
  id<NAxis111 ∧ box112 2 b ∧
  r.w=orient112 a (minus110 w b) ∧ r.q=orient112 a (minus110 q b) ∧
  debit112 a b+(r.rank:ℤ)≤select112 a Cn Cw+6

instance (Cn Cw : ℤ) (w q b : P) (a : Axis112) (id : ℕ) :
    Decidable (LeafOK112 Cn Cw w q b a id) := by unfold LeafOK112;infer_instance

theorem leafSound112 {Cn Cw : ℤ} {w q b : P} {a : Axis112} {id n k : ℕ} {x y : ℤ}
    (ok : LeafOK112 Cn Cw w q b a id) (space : room112 n x y) (small : k≤n-3)
    (north : 2*y+Cn≤(k:ℤ)) (west : 2*x+Cw≤(k:ℤ)) :
    Win n k (shift110 x y w) (shift110 x y q) (shift110 x y b) := by
  obtain ⟨idx,fit,ww,qq,cash⟩ := ok
  have h := space.1
  simp only [room112,box112] at space fit
  have fx : 7≤x+b.1 ∧ x+b.1≤(n:ℤ)-8 := by omega
  have fy : 7≤y+b.2 ∧ y+b.2≤(n:ℤ)-8 := by omega
  cases a with
  | north =>
    simp only [debit112,select112,orient112] at cash ww qq
    have v := axisWin111 axisRows111 axisTails111 NAxis111 NAxisTail111 verifiedAxis111 verifiedAxisTail111
      h k (i:=id) (x:=x+b.1) (y:=y+b.2) idx small fx.1 fx.2 fy.1 (by omega)
    rw [ww,qq,linkShift110,linkShift110] at v
    exact v
  | west =>
    simp only [debit112,select112,orient112,Prod.swap] at cash ww qq
    have v := axisWin111 axisRows111 axisTails111 NAxis111 NAxisTail111 verifiedAxis111 verifiedAxisTail111
      h k (i:=id) (x:=y+b.2) (y:=x+b.1) idx small fy.1 fy.2 fx.1 (by omega)
    rw [ww,qq] at v
    have a := swapWin v
    convert a using 1 <;> simp [shift110,minus110,Prod.swap,Prod.ext_iff] <;> omega

inductive Plan112 : ℕ → Type
  | land {d : ℕ} (a : Axis112) (id : ℕ) : Plan112 d
  | step {d : ℕ} (u v : P) (cs : P → Plan112 d) : Plan112 (d+1)

def branches112 {d : ℕ} (cs : List (P × Plan112 d)) (f : P) : Plan112 d :=
  ((cs.find? fun z => z.1=f).map Prod.snd).getD (.land .north NAxis111)

def checkMenu112 (u v b : P) (test : P → Bool) : Bool :=
  let S := localMenu112 u v b
  (!S.isEmpty) && S.all fun f => decide (f≠v) && test f

def audit112 : (d : ℕ) → ℤ → ℤ → P → P → P → Plan112 d → Bool
  | 0, Cn, Cw, w, q, b, .land a id => decide (LeafOK112 Cn Cw w q b a id)
  | d+1, Cn, Cw, w, q, b, .land a id => decide (LeafOK112 Cn Cw w q b a id)
  | d+1, Cn, Cw, w, q, b, .step u v cs =>
      decide (box112 2 b ∧ box112 6 u ∧ box112 6 v) && geomWhite110 w q b u v &&
      checkMenu112 u v b (fun f => audit112 d (Cn-1) (Cw-1) u v f (cs f))

theorem unpackMenu112 {u v b : P} {test : P → Bool}
    (ok : checkMenu112 u v b test=true) :
    localMenu112 u v b≠[] ∧
    ∀ f∈localMenu112 u v b, f≠v ∧ test f=true := by
  simp only [checkMenu112,Bool.and_eq_true,Bool.not_eq_true',
    List.all_eq_true,decide_eq_true_eq] at ok
  refine ⟨?_,ok.2⟩
  intro empty
  simp [empty] at ok

theorem planSound112 (d : ℕ) :
    ∀ {n k : ℕ} {x y Cn Cw : ℤ} {w q b : P} {P0 : Plan112 d},
      room112 n x y → d≤k → k≤n-3 → 2*y+Cn≤(k:ℤ) → 2*x+Cw≤(k:ℤ) →
      audit112 d Cn Cw w q b P0=true →
      Win n k (shift110 x y w) (shift110 x y q) (shift110 x y b) := by
  induction d with
  | zero =>
    intro n k x y Cn Cw w q b P0 space enough cap nr we a
    cases P0 with
    | land axis id => exact leafSound112 (of_decide_eq_true a) space cap nr we
  | succ d ih =>
    intro n k x y Cn Cw w q b P0 space enough cap nr we a
    cases P0 with
    | land axis id => exact leafSound112 (of_decide_eq_true a) space cap nr we
    | step u v children =>
      cases k with
      | zero => omega
      | succ k =>
        simp only [audit112,Bool.and_eq_true,decide_eq_true_eq] at a
        obtain ⟨⟨⟨bs,us,vs⟩,move⟩,rest⟩ := a
        obtain ⟨live,all⟩ := unpackMenu112 rest
        refine ⟨_,_,whiteShift110 (boardRoom112 space us) (boardRoom112 space vs) move,
          afterSound112 space bs live ?_⟩
        intro f mf
        obtain ⟨no,h⟩ := all f mf
        exact ⟨no,ih space (by omega) (by omega) (by omega) (by omega) h⟩

theorem checkedExternal112 {d n k : ℕ} {x y Cn Cw : ℤ} {w q b u v : P}
    {rs : P → Plan112 d}
    (space : room112 n x y) (small : box112 2 b) (d0 : d≤k) (cap : k≤n-3)
    (nr : 2*y+Cn≤(k:ℤ)) (we : 2*x+Cw≤(k:ℤ))
    (play : WMove n (shift110 x y w) (shift110 x y q) (shift110 x y b)
      (shift110 x y u) (shift110 x y v))
    (after : checkMenu112 u v b (fun f => audit112 d Cn Cw u v f (rs f))=true) :
    Win n (k+1) (shift110 x y w) (shift110 x y q) (shift110 x y b) := by
  obtain ⟨live,all⟩ := unpackMenu112 after
  refine ⟨_,_,play,afterSound112 space small live ?_⟩
  intro f mf
  obtain ⟨no,ok⟩ := all f mf
  exact ⟨no,planSound112 d space d0 cap nr we ok⟩

#print axioms planSound112
#print axioms checkedExternal112
end OMA.S_oeis_a225551.SolUpper112
