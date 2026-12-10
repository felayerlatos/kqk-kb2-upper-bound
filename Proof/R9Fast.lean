module
public import R8Fast
@[expose] public section

namespace OMA.S_oeis_a225551.SolRim9Check
open StraightTurn EdgeBridge KnightRun SolRim8Check

/-- The only window walls used by this certificate are x=0 and y=0.
    A black source and all of its neighboring squares are checked for
    room before any tactic can use this window. -/
def roomBox : Window := ⟨0,20,20,true⟩

def stepOK (w q b u v : Point) (ks : List Point) : Bool :=
  whiteOK roomBox w q b u v && guarded roomBox b &&
    decide (allowed roomBox u v b = ks) && (atk u v b || !ks.isEmpty) && !(ks.contains v)

private theorem paidAt {n k : ℕ} {w q b : Point} {bs : List Point}
    (paid : PayList n k w q bs) (mem : b∈bs) : Win n k w q b := by
  induction bs with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with e|tail
    · subst b; exact paid.1
    · exact ih paid.2 tail

theorem stepSound {n k : ℕ} {w q b u v : Point} {ks : List Point}
    (big : 25≤n) (ok : stepOK w q b u v ks = true) (paid : PayList n k u v ks) :
    Win n (k+1) w q b := by
  have fit : Fits n 0 roomBox := by simp [Fits,roomBox];omega
  simp only [stepOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    List.isEmpty_eq_false_iff,List.contains_eq_mem] at ok
  obtain ⟨⟨⟨⟨wm,gb⟩,eq⟩,live⟩,nc⟩ := ok
  have rep (z : Point) : z ∈ ks ↔ BMove n u v b z := by
    rw [←eq]
    simpa [tr] using (replies_iff (z:=z) fit gb)
  refine ⟨u,v,by simpa [tr] using white_of fit wm,?_,?_⟩
  · rcases live with chk|live
    · exact Or.inl (by simpa [tr] using (atk_ok (a:=0)).1 chk)
    · obtain ⟨z,mem⟩ := List.exists_mem_of_ne_nil _ live
      exact Or.inr ⟨z,(rep z).1 mem⟩
  · intro z m
    have mem := (rep z).2 m
    exact ⟨by intro zz; subst z; simp [mem] at nc,paidAt paid mem⟩

#print axioms stepSound
end OMA.S_oeis_a225551.SolRim9Check
