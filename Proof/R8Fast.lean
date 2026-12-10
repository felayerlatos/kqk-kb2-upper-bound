module
public import SolRules
@[expose] public section

namespace OMA.S_oeis_a225551.SolRim8Check
open StraightTurn EdgeBridge KnightRun

def frame : Window := ⟨0,14,14,true⟩
def railFrame : Window := ⟨0,23,14,true⟩

def stepOK (w q b u v : Point) (ks : List Point) : Bool :=
  whiteOK frame w q b u v && guarded frame b &&
    decide (allowed frame u v b = ks) && (atk u v b || !ks.isEmpty) && !(ks.contains v)

def PayList (n k : ℕ) (w q : Point) : List Point → Prop
  | [] => True
  | x::xs => Win n k w q x ∧ PayList n k w q xs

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
  have fit : Fits n 0 frame := by simp [Fits,frame];omega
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

theorem railSound {n k : ℕ} {i h x v : ℤ} {q : Point} (big : 25≤n)
    (ok : whiteOK railFrame (i,h) q (x,0) (i,h) (v,1)=true)
    (geo : 0≤i ∧ i<n ∧ 2≤h ∧ h<n ∧ 3≤v ∧ v<n ∧ 0≤x ∧ x+2≤v)
    (height : h-1≤k)
    (hor : ∀ f, Rail.Escape n x v f → (f+1<i → i≤k) ∧ (i+1<f → v-2-i≤k)) :
    Win n (k+1) (i,h) q (x,0) := by
  have fit : Fits n 0 railFrame := by simp [Fits,railFrame];omega
  exact EdgeDeadline.landOnRail (by simpa [tr] using white_of fit ok) geo height hor

#print axioms stepSound
#print axioms railSound
end OMA.S_oeis_a225551.SolRim8Check
