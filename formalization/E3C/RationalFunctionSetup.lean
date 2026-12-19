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

-- Pointwise involution identities in the actual rational-function field.
-- These are conditional identities; nonvanishing of coordinate expressions
-- and substitution on the full function field remain separate obligations.
theorem firstImageY_twice (hx : coordX + 1 ≠ 0)
    (hy : coordY ≠ 0) :
    (coordX + 1) / firstImageY = coordY := by
  unfold firstImageY
  field_simp

theorem secondImageX_twice (hp : coordY ^ 2 + coordY + 1 ≠ 0)
    (hx : coordX ≠ 0) :
    (coordY ^ 2 + coordY + 1) / secondImageX = coordX := by
  unfold secondImageX
  have hp' : coordY * (coordY + 1) + 1 ≠ 0 := by
    convert hp using 1 <;> ring
  field_simp [hp']

example : (1 : F₂) + 1 = 0 := by
  decide

end E3C
