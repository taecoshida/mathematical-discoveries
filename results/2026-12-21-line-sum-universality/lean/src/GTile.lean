import GCore
namespace GQ
abbrev Cell (q : ℕ) := Grid q (Fin 4)

structure Tile (q : ℕ) where
  A : (Fin q → ℤ) → Cell q → ℤ
  B : Cell q → ℤ
  C : Fin q → Cell q → ℤ
  p : Fin q → Cell q
  t : Fin q → Cell q
  s : Fin q → ℤ
  u : Fin q → ℤ
  base : Cell q
  al : ∀ w, (∑ j, w j = 0) → Lines (A w)
  bl : Lines B
  cl : ∀ j, Lines (C j)
  av : ∀ w x, A w x = 0 ∨ ∃ j, |A w x| = |w j|
  bv : ∀ x, B x = 0 ∨ |B x| = 1
  cv : ∀ j x, C j x = 0 ∨ |C j x| = 1
  sv : ∀ j, |s j| = 1
  uv : ∀ j, |u j| = 1
  atA : ∀ w j, A w (p j) = s j * w j
  atC : ∀ j, C j (p j) = 1
  atB : ∀ j, B (t j) = u j * C j (t j)
  ct : ∀ j, |C j (t j)| = 1
  bb : B base = 1
  ac : ∀ w j x, A w x ≠ 0 → C j x ≠ 0 → x = p j
  bc : ∀ j x, B x ≠ 0 → C j x ≠ 0 → x = t j
  aspan : ∀ w (g : Cell q → ℚ), Lines g → Q4.Supported (A w) g →
    (∑ j, (s j : ℚ) * g (p j) = 0) ∧
    (∀ k : ℚ, (∀ j, g (p j) = k * A w (p j)) → ∀ x, g x = k * A w x)
  bspan : ∀ (g : Cell q → ℚ), Lines g → Q4.Supported B g → ∀ x, g x = g base * B x
  cspan : ∀ j (g : Cell q → ℚ), Lines g → Q4.Supported (C j) g → ∀ x, g x = g (p j) * C j x
end GQ
