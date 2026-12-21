import GStarAll
import GGridStar
import GTile
namespace GQ.Star
variable {q : ℕ}

def inPair (a b x : Fin q) := x = a ∨ x = b

theorem common (a b i t : Fin q) (h : cross a b i t) :
    ∃ x, (inPair a b x ∧ inPair i t x) ∧ ∀ y, inPair a b y → inPair i t y → y = x := by
  unfold inPair
  unfold cross at h
  by_cases k : i = a ∨ i = b
  · refine ⟨i,⟨k,Or.inl rfl⟩,?_⟩
    rintro y hy (e|e)
    · exact e
    · subst y; exact (h.2.mp k hy).elim
  · have l : t = a ∨ t = b := by by_contra hn; exact k (h.2.mpr hn)
    refine ⟨t,⟨l,Or.inr rfl⟩,?_⟩
    rintro y hy (e|e)
    · subst y; exact (k hy).elim
    · exact e

theorem box_iff {a b x : Cell q} :
    (box a b x : ℤ) ≠ 0 ↔ ∀ k, inPair (a k) (b k) (x k) := by
  simp [box_zero,inPair,imp_iff_not_or]

theorem crossed (a b p t : Cell q) (h : ∀ k, cross (a k) (b k) (p k) (t k)) :
    ∃ x, ((box a b x : ℤ) ≠ 0 ∧ (box p t x : ℤ) ≠ 0) ∧
    ∀ y, (box a b y : ℤ) ≠ 0 → (box p t y : ℤ) ≠ 0 → y = x := by
  choose x hx hy using fun k => common _ _ _ _ (h k)
  exact ⟨x,⟨box_iff.mpr (fun k => (hx k).1),box_iff.mpr (fun k => (hx k).2)⟩,
    fun y u v => funext fun k => hy k (y k) (box_iff.mp u k) (box_iff.mp v k)⟩

theorem cast_box (a b x : Cell q) : ((box a b x : ℤ) : ℚ) = box a b x := by
  simp [box,pair]

theorem gate_abs (a b : Fin q) (w : Fin q → ℤ) (i z u v : Fin q) :
    gate a b w i z u v = 0 ∨ ∃ j, |gate a b w i z u v| = |w j| := by
  have aux (f : Fin q → ℤ) (h : ∀ k, f k = 0 ∨ ∃ j, |f k| = |w j|)
      (c x y : Fin q) : lift c f x y = 0 ∨ ∃ j, |lift c f x y| = |w j| := by
    unfold lift
    split_ifs
    · exact h x
    · exact h y
    · simpa using h y
    · exact Or.inl rfl
  apply aux
  intro t
  apply aux
  intro r
  exact aux w (fun k => Or.inr ⟨k,rfl⟩) a r t

theorem gate_scale (a b : Fin q) (w : Fin q → ℤ) (k : ℚ) (i z u v : Fin q) :
    gate a b (fun j => k * w j) i z u v = k * gate a b w i z u v := by
  have aux (f : Fin q → ℤ) (c x y : Fin q) :
      lift c (fun j => k * f j) x y = k * lift c f x y := by
    unfold lift
    split_ifs <;> simp
  simp only [gate,stage,aux]
end GQ.Star
