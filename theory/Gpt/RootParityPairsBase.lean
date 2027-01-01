import Gpt.RootMarkSpan

/-!
The two inner pins are offset from the neighbouring lattice positions.
The predicate below tests their contacts in the actual order of the pair.
-/
noncomputable section
namespace Gravity.Windows.Widths.ParityLower

def eps (W : Widths) : ℝ := (1-W.e)/8

def Edge (W : Widths) (x h y k u v : ℝ) : Prop :=
  (x < y → W.Contacts (W.L*(y-x)) (W.L*((y-x)+W.e*(k-h))) v u) ∧
  (y < x → W.Contacts (W.L*(x-y)) (W.L*((x-y)+W.e*(h-k))) u v)

end Gravity.Windows.Widths.ParityLower
