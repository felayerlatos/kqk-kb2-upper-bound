import U101Window

namespace OMA.S_oeis_a225551.SolUpper101
open KnightRun StraightTurn SolUpper91
open EdgeBridge (tr atk)
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

structure Node101 where
  w : Point
  q : Point
  b : Point
  k : ℕ
  u : Point
  v : Point
  links : List ℕ

abbrev Read101 := ℕ → Option Node101

def verifyKid101 (read : Read101) (a : Node101) (f : Point) (j : ℕ) : Bool :=
  match read j with
  | none => false
  | some c => decide (c.w=a.u ∧ c.q=a.v ∧ c.b=f ∧ c.k<a.k)

def verifyNode101 (read : Read101) (a : Node101) : Bool :=
  let rs := allowed baseWindow101 a.u a.v a.b
  (decide (0<a.k) && whiteOK baseWindow101 a.w a.q a.b a.u a.v) &&
    (guarded baseWindow101 a.b && (atk a.u a.v a.b || !rs.isEmpty)) &&
    rs.all (fun f => decide (f≠a.v) && a.links.any (verifyKid101 read a f))

private theorem mkKids101 {n k : ℕ} {u v : Point} {moves : List Point} :
    (∀ f∈moves, Win n k u v f) → Kids91 n k 0 u v moves := by
  induction moves with
  | nil => exact fun _ => True.intro
  | cons hd rest ih =>
    intro win
    have h := win hd List.mem_cons_self
    refine ⟨by simpa [tr] using h,ih ?_⟩
    intro f hm
    exact win f (List.mem_cons_of_mem _ hm)

/-- Soundness is independent of the representation or evaluator used
on the concrete file. Each actual reply must have a legal, strictly
lower-clock child and is never equated with a different queen square. -/
theorem policySound101 {n : ℕ} {read : Read101} (big : 22<n)
    (h : ∀ j a, read j=some a → verifyNode101 read a=true) :
    ∀ j a, read j=some a → Win n a.k a.w a.q a.b := by
  have bound : ∀ k : ℕ, ∀ j a, a.k≤k → read j=some a → Win n a.k a.w a.q a.b := by
    intro lim
    induction lim with
    | zero =>
      intro j a time key
      have ok := h j a key
      simp only [verifyNode101,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact (by omega : False).elim
    | succ lim ih =>
      intro j a time key
      have ok := h j a key
      simp only [verifyNode101,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
      obtain ⟨⟨⟨positive,wm⟩,guard,live⟩,all⟩ := ok
      let menu := allowed baseWindow101 a.u a.v a.b
      have safest (f : Point) (inMenu : f∈menu) :
          f≠a.v ∧ ∃ j, ∃ c : Node101, read j=some c ∧
            c.w=a.u ∧ c.q=a.v ∧ c.b=f ∧ c.k<a.k := by
        have step := all f inMenu
        simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at step
        obtain ⟨noneaten,i,_,good⟩ := step
        refine ⟨noneaten,i,?_⟩
        cases val : read i with
        | none => simp [verifyKid101,val] at good
        | some c => exact ⟨c,rfl,by simpa [verifyKid101,val] using good⟩
      have ver : coverBase101 a.u a.v a.b menu=true := by
        simp only [coverBase101,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
        exact ⟨⟨guard,live⟩,fun f hf=>⟨(safest f hf).1,hf⟩⟩
      cases ct : a.k with
      | zero => omega
      | succ k =>
        refine checkedBaseMove101 big wm ver (mkKids101 ?_)
        intro f mem
        obtain ⟨_,i,c,inBook,cw,cq,cb,less⟩ := safest f mem
        have old := ih i c (by omega) inBook
        rw [cw,cq,cb] at old
        exact liftBudget old (by omega)
  exact fun j a hit => bound a.k j a (by omega) hit

/-- Direct-address records. All numbers are six-bit digits. Every valid
index selects one full record, not a move-class surrogate. -/
def digit101 (bs : ByteArray) (i : ℕ) : ℕ :=
  let b := (bs[i]?.getD 65).toNat
  if 65≤b && b≤90 then b-65
  else if 97≤b && b≤122 then b-97+26
  else if 48≤b && b≤57 then b-48+52
  else if b=43 then 62 else 63

def nodeAt101 (pages : Array ByteArray) (len j : ℕ) : Option Node101 :=
  if j<len then
    let bs := pages[j/512]?.getD ByteArray.empty
    let start := (j%512)*44
    let field := fun i => digit101 bs (start+i)
    let point := fun i => ((field i:ℤ),(field (i+1):ℤ))
    let list := (List.range (min 8 (field 11))).map fun z =>
      let a := 12+4*z
      field a+64*field (a+1)+4096*field (a+2)+262144*field (a+3)
    some ⟨point 0,point 2,point 4,field 6,point 7,point 9,list⟩
  else none

def verifyInterval101 (pages : Array ByteArray) (len lo count : ℕ) : Bool :=
  (List.range count).all fun i =>
    match nodeAt101 pages len (lo+i) with
    | none => false
    | some c => verifyNode101 (nodeAt101 pages len) c

theorem unpackValid101 {pages : Array ByteArray} {len lo c j : ℕ} {a : Node101}
    (proof : verifyInterval101 pages len lo c=true) (low : lo≤j) (high : j<lo+c)
    (hit : nodeAt101 pages len j=some a) : verifyNode101 (nodeAt101 pages len) a=true := by
  have p := List.all_eq_true.mp proof (j-lo) (List.mem_range.mpr (by omega))
  rw [show lo+(j-lo)=j by omega,hit] at p
  exact p

#print axioms policySound101
#print axioms unpackValid101
end OMA.S_oeis_a225551.SolUpper101

