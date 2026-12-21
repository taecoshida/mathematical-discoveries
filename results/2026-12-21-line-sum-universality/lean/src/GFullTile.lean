import GTile
namespace GQ

structure FullTile (q : ℕ) extends Tile q where
  Agen : (S : Type) → [CommRing S] → (Fin q → S) → Cell q → S
  aint : ∀ w, Agen ℤ w = A w
  agen_slot : ∀ x, (∀ (S : Type) [CommRing S] (w : Fin q → S), Agen S w x = 0) ∨
    ∃ (j : Fin q) (e : ℤ), |e| = 1 ∧ ∀ (S : Type) [CommRing S] (w : Fin q → S),
      Agen S w x = (e : S) * w j
  agen_lines : ∀ (S : Type) [CommRing S] (w : Fin q → S), (∑ j, w j = 0) → Lines (Agen S w)
  agen_port : ∀ (S : Type) [CommRing S] (w : Fin q → S) j, Agen S w (p j) = (s j : S) * w j
  agen_span : ∀ (w : Fin q → ℤ) (g : Cell q → ℚ), Lines g → Q4.Supported (A w) g →
    ∀ (y : Fin q → ℚ), (∀ j, g (p j) = (s j : ℚ) * y j) → g = Agen ℚ y

end GQ
