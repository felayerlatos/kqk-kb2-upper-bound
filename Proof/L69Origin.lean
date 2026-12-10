import L69Witness

namespace OMA.S_oeis_a225551.SolLower69
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61
open private legalOff57 from L57Vane
set_option linter.unnecessarySeqFocus false

def diagC69 (l : ℕ) : P45 := ((l:ℤ),(l:ℤ))
def oldQ69 : P45 := (3,2)
def neSeat69 (i : ℕ) : P45 := if i%2=0 then (2,0) else (1,1)

local macro "nearGeo69" : tactic =>
  `(tactic| (simp [diagC69,neSeat69,oldQ69,add45,orig38,OnBoard,KAdj,close57,DefenseLine,abs_le,Prod.ext_iff] at * <;> omega))

theorem nePrefix69 {l i : ℕ} (big : 8≤l) (time : i+5≤l) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) i 1 ((i:ℤ),(i:ℤ))
      (add45 (diagC69 l) oldQ69) (add45 (diagC69 l) (neSeat69 i)) := by
  induction i with
  | zero =>
    let q := add45 (diagC69 l) oldQ69
    let f := add45 (diagC69 l) (neSeat69 0)
    have m : WMove (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (0,0) q := by
      refine Or.inr ⟨rfl,by unfold q; nearGeo69,by unfold q; nearGeo69,
        by unfold q; nearGeo69,(1,1),by decide,l+2,by omega,?_,?_⟩
      · unfold q
        nearGeo69
      · intro j lo hi hit
        rcases hit with H|H <;> nearGeo69
    have ch : q≠(1,0) := by unfold q; nearGeo69
    have rep : BMove (2*l+1) (0,0) q (orig38 (l:ℤ)) f ∧ f≠q :=
      legalOff57 (by unfold f; nearGeo69) (by unfold f; nearGeo69)
        (by unfold f; nearGeo69) (by unfold f q; nearGeo69)
    exact RootLine38.queen RootLine38.nil m ch rep.1 rep.2
  | succ i ih =>
    have path := ih (by omega)
    let q := add45 (diagC69 l) oldQ69
    let b := add45 (diagC69 l) (neSeat69 i)
    let f := add45 (diagC69 l) (neSeat69 (i+1))
    let U : P45 := (((i+1:ℕ):ℤ),((i+1:ℕ):ℤ))
    have seats : (neSeat69 i=(2,0) ∧ neSeat69 (i+1)=(1,1)) ∨
        (neSeat69 i=(1,1) ∧ neSeat69 (i+1)=(2,0)) := by
      by_cases p : i%2=0
      · have notnext : ¬(i+1)%2=0 := by omega
        exact Or.inl ⟨if_pos p,if_neg notnext⟩
      · have next : (i+1)%2=0 := by omega
        exact Or.inr ⟨if_neg p,if_pos next⟩
    have m : WMove (2*l+1) ((i:ℤ),(i:ℤ)) q b U q := by
      refine Or.inl ⟨rfl,by unfold U; nearGeo69,by unfold U; nearGeo69,by unfold U q; nearGeo69,?_,?_⟩
      · unfold U b
        rcases seats with ⟨p,_⟩|⟨p,_⟩ <;> rw [p] <;> nearGeo69
      · unfold U b
        rcases seats with ⟨p,_⟩|⟨p,_⟩ <;> rw [p] <;> nearGeo69
    have rep : BMove (2*l+1) U q b f ∧ f≠q := by
      apply legalOff57
      · unfold f
        rcases seats with ⟨_,p⟩|⟨_,p⟩ <;> rw [p] <;> nearGeo69
      · unfold b f
        rcases seats with ⟨p,t⟩|⟨p,t⟩ <;> rw [p,t] <;> nearGeo69
      · unfold f U
        rcases seats with ⟨_,p⟩|⟨_,p⟩ <;> rw [p] <;> nearGeo69
      · unfold f q
        rcases seats with ⟨_,p⟩|⟨_,p⟩ <;> rw [p] <;> nearGeo69
    exact RootLine38.king path m rep.1 rep.2

private theorem inTail69 {l : ℕ} {z : P45} (big : 8≤l)
    (box : -6≤z.1 ∧ z.1≤6 ∧ -6≤z.2 ∧ z.2≤6) :
    OnBoard (2*l+1) (add45 (diagC69 l) z) := by nearGeo69

private theorem appendK69 {l j z : ℕ} {w b U f : P45} (size : 8≤l)
    (line : RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) j z
      (add45 (diagC69 l) w) (add45 (diagC69 l) oldQ69) (add45 (diagC69 l) b))
    (inU : -6≤U.1 ∧ U.1≤6 ∧ -6≤U.2 ∧ U.2≤6)
    (adjU : KAdj w U) (nq : U≠oldQ69) (nb : U≠b) (apart : ¬KAdj U b)
    (inF : -6≤f.1 ∧ f.1≤6 ∧ -6≤f.2 ∧ f.2≤6)
    (adjF : KAdj b f) (sep : ¬close57 f U) (off : ¬DefenseLine oldQ69 f) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (j+1) z
      (add45 (diagC69 l) U) (add45 (diagC69 l) oldQ69) (add45 (diagC69 l) f) := by
  have m := kingAt69 (inTail69 size inU) adjU nq nb apart
  have rep : BMove (2*l+1) (add45 (diagC69 l) U) (add45 (diagC69 l) oldQ69)
      (add45 (diagC69 l) b) (add45 (diagC69 l) f) ∧ add45 (diagC69 l) f≠add45 (diagC69 l) oldQ69 := by
    apply legalOff57 (inTail69 size inF)
    · simpa [add45,KAdj,abs_le,Prod.ext_iff] using adjF
    · simpa [add45,close57,abs_le] using sep
    · intro no
      have h := (rayShift61 (diagC69 l) (add45 (diagC69 l) oldQ69) f).mpr no
      rw [subAdd61] at h
      exact off h
  exact RootLine38.king line m rep.1 rep.2

def finalQ69 (corner : Bool) : P45 := if corner then (-3,-4) else (-2,-3)

private theorem appendQ69 {l j z : ℕ} (size : 8≤l) (corner : Bool)
    (line : RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) j z
      (add45 (diagC69 l) (2,-3)) (add45 (diagC69 l) oldQ69) (add45 (diagC69 l) (-1,-3))) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) j (z+1)
      (add45 (diagC69 l) (2,-3)) (add45 (diagC69 l) (finalQ69 corner)) (add45 (diagC69 l) (0,-2)) := by
  let C := diagC69 l
  let w := add45 C (2,-3)
  let q := add45 C (finalQ69 corner)
  let b := add45 C (-1,-3)
  let f := add45 C (0,-2)
  have m : WMove (2*l+1) w (add45 C oldQ69) b w q := by
    cases corner with
    | false =>
      refine Or.inr ⟨rfl,inTail69 size (by decide : -6≤(finalQ69 false).1 ∧ (finalQ69 false).1≤6 ∧
        -6≤(finalQ69 false).2 ∧ (finalQ69 false).2≤6),?_,?_,(-1,-1),by decide,5,by decide,?_,?_⟩
      · simp [q,w,C,finalQ69,add45,Prod.ext_iff]
      · simp [q,b,C,finalQ69,add45,Prod.ext_iff]
      · simp [q,C,finalQ69,oldQ69,add45,Prod.ext_iff] <;> omega
      · intro i lo hi hit
        rcases hit with v|v <;> simp [w,b,C,oldQ69,add45,Prod.ext_iff] at v <;> omega
    | true =>
      refine Or.inr ⟨rfl,inTail69 size (by decide : -6≤(finalQ69 true).1 ∧ (finalQ69 true).1≤6 ∧
        -6≤(finalQ69 true).2 ∧ (finalQ69 true).2≤6),?_,?_,(-1,-1),by decide,6,by decide,?_,?_⟩
      · simp [q,w,C,finalQ69,add45,Prod.ext_iff]
      · simp [q,b,C,finalQ69,add45,Prod.ext_iff]
      · simp [q,C,finalQ69,oldQ69,add45,Prod.ext_iff] <;> omega
      · intro i lo hi hit
        rcases hit with v|v <;> simp [w,b,C,oldQ69,add45,Prod.ext_iff] at v <;> omega
  have change : q≠add45 C oldQ69 := by
    cases corner <;> simp [q,finalQ69,oldQ69,add45,Prod.ext_iff]
  have rr : BMove (2*l+1) w q b f ∧ f≠q := by
    apply legalOff57 (inTail69 size (by decide : -6≤((0,-2):P45).1 ∧ ((0,-2):P45).1≤6 ∧
      -6≤((0,-2):P45).2 ∧ ((0,-2):P45).2≤6))
    · simp [b,C,KAdj,add45,Prod.ext_iff]
    · simp [w,C,close57,add45]
    · intro hit
      have off := (rayShift61 C q (0,-2)).mpr hit
      have ch : sub45 C q=finalQ69 corner := subAdd61 C (finalQ69 corner)
      rw [ch] at off
      cases corner <;> exact (by decide : ¬DefenseLine (finalQ69 _) (0,-2)) off
  exact RootLine38.queen line m change rr.1 rr.2

/-- Replay the same fixed seven King moves for the two parity seats,
then the last Queen slide. The entire honest prefix has L+4 rounds. -/
theorem rooted69 {l : ℕ} (big : 8≤l) (corner : Bool) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l+2) 2
      (add45 (diagC69 l) (2,-3)) (add45 (diagC69 l) (finalQ69 corner)) (add45 (diagC69 l) (0,-2)) := by
  have pref := nePrefix69 (l:=l) (i:=l-5) big (by omega)
  have jy : ((l-5:ℕ):ℤ)=(l:ℤ)-5 := by omega
  have eq : (((l-5:ℕ):ℤ),((l-5:ℕ):ℤ)) = add45 (diagC69 l) (-5,-5) := by
    simp [jy,diagC69,add45,Prod.ext_iff] <;> omega
  rw [eq] at pref
  have parity : (l-5)%2=0 ↔ l%2≠0 := by omega
  by_cases even : l%2=0
  · simp [neSeat69,parity,even] at pref
    have s0 := appendK69 (U:=(-4,-6)) (f:=(0,0)) big pref
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have s1 := appendK69 (U:=(-3,-6)) (f:=(-1,-1)) big s0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have s2 := appendK69 (U:=(-2,-6)) (f:=(-2,-2)) big s1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have s3 := appendK69 (U:=(-1,-6)) (f:=(-3,-3)) big s2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have s4 := appendK69 (U:=(0,-5)) (f:=(-3,-2)) big s3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have s5 := appendK69 (U:=(1,-4)) (f:=(-2,-2)) big s4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have s6 := appendK69 (U:=(2,-3)) (f:=(-1,-3)) big s5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have last := appendQ69 big corner s6
    have time : l-5+1+1+1+1+1+1+1=l+2 := by omega
    simpa only [time] using last
  · simp [neSeat69,parity,even] at pref
    have s0 := appendK69 (U:=(-4,-6)) (f:=(1,-1)) big pref
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have s1 := appendK69 (U:=(-3,-6)) (f:=(0,-2)) big s0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have s2 := appendK69 (U:=(-2,-6)) (f:=(-1,-3)) big s1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have s3 := appendK69 (U:=(-1,-6)) (f:=(-2,-4)) big s2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have s4 := appendK69 (U:=(0,-5)) (f:=(-3,-3)) big s3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have s5 := appendK69 (U:=(1,-4)) (f:=(-2,-4)) big s4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have s6 := appendK69 (U:=(2,-3)) (f:=(-1,-3)) big s5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have last := appendQ69 big corner s6
    have time : l-5+1+1+1+1+1+1+1=l+2 := by omega
    simpa only [time] using last

/-- The audited overlays are reached from the fixed original root,
not merely translated configurations. This trace is one legal line,
not a claim that the old bank selector must choose those floors. -/
theorem rootedFixtures69 {l : ℕ} (size : 8≤l) (corner : Bool) :
    ∃ O : P45, Room69 (2*l+1) O ∧
      RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l+2) 2
        (add45 O wOld69) (add45 O (if corner then qTwo69 else qOne69)) O := by
  refine ⟨add45 (diagC69 l) (0,-2),?_,?_⟩
  · intro s
    cases s <;> simp [sideDist42,diagC69,add45] <;> omega
  · have path := rooted69 size corner
    have w : add45 (add45 (diagC69 l) (0,-2)) wOld69=add45 (diagC69 l) (2,-3) := by
      simp [add45,diagC69,wOld69,Prod.ext_iff]; omega
    have q : add45 (add45 (diagC69 l) (0,-2)) (if corner then qTwo69 else qOne69)
        =add45 (diagC69 l) (finalQ69 corner) := by
      cases corner <;> simp [add45,diagC69,finalQ69,qTwo69,qOne69,Prod.ext_iff] <;> omega
    rw [w,q]
    exact path

#print axioms rootedFixtures69

#print axioms nePrefix69
#print axioms rooted69
end OMA.S_oeis_a225551.SolLower69