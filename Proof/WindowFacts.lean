import SouthHistory
namespace OMA.S_oeis_a225551.EvenWindow
open KnightRun StraightTurn
open EdgeBridge (tr After)

def price (r : ℤ) : ℤ := if r=5 then 1 else -1

theorem beginPlan {n k : ℕ} {a : ℤ} {v : Window} {w q b u t : Point}
    (fit : Fits n a v) (ok : whiteOK v w q b u t=true) (kids : List (Point × Plan))
    (checked : afterOK v k u t b kids=true) :
    Win n (k+1) (tr a w) (tr a q) (tr a b) :=
  ⟨_,_,white_of fit ok,after_sound fit k u t b kids checked⟩

end OMA.S_oeis_a225551.EvenWindow
