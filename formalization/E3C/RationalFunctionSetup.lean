import Mathlib

/-!
# E3C: rational-function coefficient field setup

We represent the two independent coordinates using a rational-function
field in X with coefficients rational in Y. This is a preparatory
definition only; the kernel-group automorphisms are not yet constructed.
-/

namespace E3C

abbrev F₂ := ZMod 2
abbrev RatY := RatFunc F₂
abbrev RatXY := RatFunc RatY

-- Characteristic two persists through rational-function extensions.
example : (1 : F₂) + 1 = 0 := by
  decide

end E3C
