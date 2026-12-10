import Packed
namespace OMA.S_oeis_a225551.TimedHandoff
open StraightTurn
open EdgeBridge (offset tr up)
def field (v offset bits : ℕ) := (v >>> offset) % (2^bits)
def pointAt (v i : ℕ) : Pt := ((field v (5*i) 5:ℤ)-10,(field v (5*(i+1)) 5:ℤ)-10)
def leaf (i : ℕ) : Leaf :=
  let v := packed i
  ⟨pointAt v 0,pointAt v 2,pointAt v 4,pointAt v 6,pointAt v 8,field v 50 4,
   (List.range (field v 54 4)).map (fun j => field v (58+14*j) 14)⟩
def linkOK (i : ℕ) : Bool :=
  let j := landings[i]!
  let s := leaf j
  let t := sig i
  decide (j < Nleaf ∧ s.d ≤ 13 ∧ s.b=(0,4) ∧ s.w=up 4 t.w ∧ s.q=up 4 t.q)

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem local_checks : (List.range Nsig).all (sigOK sig Nsig)=true := by decide +kernel

theorem floor_of_checks
    (f : (List.range Nleaf).all (leafOK leaf Nleaf)=true)
    (l : (List.range Nsig).all linkOK=true)
    {n : ℕ} (k i : ℕ) (hi : i < Nsig) (a h : ℤ) (low : 4 ≤ h)
    (budget : 3*(h-4)+(sig i).u ≤ k) (space : Margins n a h (3*(h-4)+(sig i).u)) :
    Win n (k+13) (offset a h (sig i).w) (offset a h (sig i).q) (a,h) := by
  have s := local_checks
  simp only [List.all_eq_true,List.mem_range] at s f l
  apply descent sig Nsig s _ k i hi a h low budget space
  intro j hj anchor margins
  have hlink := l j hj
  simp only [linkOK,decide_eq_true_eq] at hlink
  obtain ⟨index,depth,b,w,q⟩ := hlink
  have fit : Fits n anchor frame := by
    simp [Fits,frame];unfold Margins at margins;omega
  have H := bottom leaf Nleaf f fit 13 _ index depth
  rw [b,w,q] at H
  simpa [offset,tr,up] using H
end OMA.S_oeis_a225551.TimedHandoff
