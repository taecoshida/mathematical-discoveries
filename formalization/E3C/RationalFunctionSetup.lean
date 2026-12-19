import Mathlib

/-!
# E3C: two-coordinate rational-function setup

The coefficient variable is Y; the outer rational-function variable is X.
These are coordinate expressions in F₂(Y)(X), not yet field automorphisms.
-/

namespace E3C

abbrev F₂ := ZMod 2
abbrev RatY := RatFunc F₂
abbrev RatXY := RatFunc RatY

noncomputable def coordY : RatXY := RatFunc.C (RatFunc.X : RatY)
noncomputable def coordX : RatXY := RatFunc.X

noncomputable def firstImageY : RatXY :=
  (coordX + 1) / coordY

noncomputable def secondImageX : RatXY :=
  (coordY ^ 2 + coordY + 1) / coordX

-- The first generator fixes X; the second fixes Y.
-- These are coordinate-level definitions, not substitutions on the field.
noncomputable def firstImageX : RatXY := coordX
noncomputable def secondImageY : RatXY := coordY

example : (1 : F₂) + 1 = 0 := by
  decide

end E3C
