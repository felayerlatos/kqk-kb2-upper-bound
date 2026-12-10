module
public import R9Fast
@[expose] public section

namespace OMA.S_oeis_a225551.SolRim9Compact
open StraightTurn EdgeBridge SolRim8Check
set_option linter.unusedSimpArgs false

def sign (z : ℤ) : ℤ := if z<0 then -1 else if 0<z then 1 else 0
def alongDir (q s : Sq) : Sq := (sign (s.1-q.1),sign (s.2-q.2))
def alongCount (q s : Sq) : ℕ :=
  if s.1=q.1 then (s.2-q.2).natAbs else (s.1-q.1).natAbs

private theorem uniqueRay {q d : Sq} {k : ℕ} (hd : d∈dirs) (hk : 1≤k) :
    alongDir q (along q d k)=d ∧ alongCount q (along q d k)=k := by
  have prj1 : (along q d k).1-q.1=(k:ℤ)*d.1 := by simp [along]
  have prj2 : (along q d k).2-q.2=(k:ℤ)*d.2 := by simp [along]
  have col : (along q d k).1=q.1 ↔ (k:ℤ)*d.1=0 := by
    rw [←prj1]; omega
  have pos : 0<(k:ℤ) := by omega
  have neg : -(k:ℤ)<0 := by omega
  have notpos : ¬ 0 < -(k:ℤ) := by omega
  have notneg : ¬ (k:ℤ)<0 := by omega
  have nz : (k:ℤ)≠0 := by omega
  have nnz : -(k:ℤ)≠0 := by omega
  have knz : k≠0 := by omega
  unfold alongDir alongCount
  rw [prj1,prj2]
  simp only [col]
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [sign,pos,neg,notpos,notneg,nz,nnz,knz]

/-- A ray has only one possible direction and length. Compute those
    directly rather than reducing eight separate lists on each reply. -/
def quickRay (blk : Sq → Bool) (q s : Sq) : Bool :=
  let d := alongDir q s
  let k := alongCount q s
  decide (d∈dirs ∧ 1≤k ∧ s=along q d k) &&
    (List.range k).all (fun j => decide (j=0) || !(blk (along q d j)))

theorem quickRay_ok {blk : Sq → Bool} {q s : Sq} :
    quickRay blk q s = true ↔ Slide (fun z => blk z=true) q s := by
  simp only [quickRay,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨hd,hk,eq⟩,free⟩
    refine ⟨alongDir q s,hd,alongCount q s,hk,eq,?_⟩
    intro j jl jh
    rcases free j jh with h|h
    · omega
    · simpa [h]
  · rintro ⟨d,hd,k,hk,rfl,free⟩
    have uq := uniqueRay (q:=q) hd hk
    have E : alongDir q (q.1+(k:ℤ)*d.1,q.2+(k:ℤ)*d.2)=d := uq.1
    have K : alongCount q (q.1+(k:ℤ)*d.1,q.2+(k:ℤ)*d.2)=k := uq.2
    rw [E,K]
    refine ⟨⟨hd,hk,rfl⟩,?_⟩
    intro j jh
    by_cases e : j=0
    · exact Or.inl e
    · exact Or.inr (by
        have h := free j (by omega) jh
        change ¬(blk (along q d j)=true) at h
        cases b : blk (along q d j) <;> simp_all)

theorem quickSame (blk : Sq → Bool) (q s : Sq) : quickRay blk q s = ray blk q s := by
  have eq : ray blk q s = true ↔ Slide (fun z => blk z=true) q s := by
    have m := ray_iff (a:=0) (f:=fun z => blk z=true) (blk:=blk)
      (q:=q) (s:=s) (fun a => by simp [tr])
    simpa [tr] using m
  have m := (quickRay_ok (blk:=blk) (q:=q) (s:=s)).trans eq.symm
  cases A : quickRay blk q s <;> cases B : ray blk q s <;> simp_all

def quickAttack (w q b : Sq) := quickRay (fun z => decide (z=w)) q b
def quickTravel (w b q v : Sq) := quickRay (fun z => decide (z=w ∨ z=b)) q v

def fastWhite (w q b u t : Point) : Bool :=
  (decide (t=q) && inside SolRim9Check.roomBox u && near w u && decide (u≠q ∧ u≠b) && !near u b) ||
  (decide (u=w) && inside SolRim9Check.roomBox t && decide (t≠w ∧ t≠b) && quickTravel w b q t)
def fastAllowed (w q b : Point) : List Point :=
  (neighbors b).filter fun z => inside SolRim9Check.roomBox z && decide (z≠w) && !near z w &&
    (decide (z=q) || !quickAttack w q z)

def smallStep (w q b u v : Point) (ks : List Point) : Bool :=
  fastWhite w q b u v && guarded SolRim9Check.roomBox b &&
    decide (fastAllowed u v b = ks) && (quickAttack u v b || !ks.isEmpty) && !(ks.contains v)

private theorem memberPaid {n k : ℕ} {u v z : Point} {ks : List Point}
    (paid : PayList n k u v ks) (mem : z∈ks) : Win n k u v z := by
  induction ks with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with e|tail
    · subst z; exact paid.1
    · exact ih paid.2 tail

theorem stepSound {n k : ℕ} {w q b u v : Point} {ks : List Point}
    (big : 25≤n) (ok : smallStep w q b u v ks = true) (paid : PayList n k u v ks) :
    Win n (k+1) w q b := by
  have fit : Fits n 0 SolRim9Check.roomBox := by simp [Fits,SolRim9Check.roomBox];omega
  simp only [smallStep,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    List.isEmpty_eq_false_iff,List.contains_eq_mem] at ok
  obtain ⟨⟨⟨⟨wm,gb⟩,eq⟩,live⟩,nc⟩ := ok
  have move : whiteOK SolRim9Check.roomBox w q b u v = true := by
    simpa only [fastWhite,whiteOK,quickTravel,quickSame,travel] using wm
  have same : allowed SolRim9Check.roomBox u v b = ks := by
    simpa only [fastAllowed,allowed,quickAttack,quickSame,atk] using eq
  have rep (z : Point) : z∈ks ↔ BMove n u v b z := by
    rw [←same]
    simpa [tr] using (replies_iff (z:=z) fit gb)
  have pick (z : Point) (mem : z∈ks) : Win n k u v z := memberPaid paid mem
  refine ⟨u,v,by simpa [tr] using white_of fit move,?_,?_⟩
  · rcases live with chk|alive
    · have h : atk u v b = true := by simpa only [quickAttack,quickSame,atk] using chk
      exact Or.inl (by simpa [tr] using (atk_ok (a:=0)).1 h)
    · obtain ⟨z,mem⟩ := List.exists_mem_of_ne_nil _ alive
      exact Or.inr ⟨z,(rep z).1 mem⟩
  · intro z m
    have mem := (rep z).2 m
    exact ⟨by intro eq'; subst z; simp [mem] at nc,pick z mem⟩

#print axioms quickSame
#print axioms stepSound
end OMA.S_oeis_a225551.SolRim9Compact
