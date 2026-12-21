import GTileBox
namespace GQ.Star
variable {q : ℕ}
theorem ports (a b c d : Fin q) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (j : Fin q) :
    ∃ (p r : Cell q) (s : ℤ),
    (∀ k, cross a (![b,b,b,c] k) (p k) (r k)) ∧ |s| = 1 ∧
    (∀ w : Fin q → ℤ, asGrid (gate a b w) p = s * w j) ∧
    (∀ w : Fin q → ℚ, (s : ℚ) * asGrid (gate a b w) p = w j) ∧
    (∀ (w : Fin q → ℤ) (x : Cell q), asGrid (gate a b w) x ≠ 0 → (box p r x : ℤ) ≠ 0 → x = p) := by
  obtain ⟨i,z,u,v,r,s,t,w,n,⟨e,f,g,h⟩,hv,hs⟩ := probe_all a b c d ab ac ad bc bd cd j
  refine ⟨![i,z,u,v],![r,s,t,w],if n then -1 else 1,?_,?_,?_,?_,?_⟩
  · intro k
    fin_cases k
    · exact e
    · exact f
    · exact g
    · exact h
  · cases n <;> simp
  · intro y
    change gate a b y i z u v = _
    rw [hv]
    cases n <;> simp
  · intro y
    change _ * gate a b y i z u v = _
    rw [hv]
    cases n <;> simp
  · intro y x ho hx
    have hh := box_iff.mp hx
    rcases hs y (x 0) (x 1) (x 2) (x 3) (hh 0) (hh 1) (hh 2) (hh 3) with ⟨h0,h1,h2,h3⟩|hn
    · exact (tuple_eq x).symm.trans (by rw [h0,h1,h2,h3])
    · exact (ho hn).elim

theorem tile_span (a b : Fin q) (p : Fin q → Cell q) (s : Fin q → ℤ)
    (hr : ∀ j (w : Fin q → ℚ), (s j : ℚ) * asGrid (gate a b w) (p j) = w j)
    (w : Fin q → ℤ) (g : Cell q → ℚ) (hl : Lines g) (hs : Q4.Supported (asGrid (gate a b w)) g) :
    (∑ j, (s j : ℚ) * g (p j) = 0) ∧
    (∀ k : ℚ, (∀ j, g (p j) = k * asGrid (gate a b w) (p j)) →
      ∀ x, g x = k * asGrid (gate a b w) x) := by
  have h4 := (lines4_iff (asCurried g)).mpr (by simpa using hl)
  obtain ⟨y,hy,_,he⟩ := gate_span a b w (asCurried g) h4
    (fun i z u v h => hs ![i,z,u,v] h)
  have hg : g = asGrid (gate a b y) := by rw [← he,grid_curried]
  rw [hg]
  constructor
  · simp only [hr,hy]
  · intro k hk x
    have ey : y = (fun j => k * w j) := by
      funext j
      rw [← hr j y,hk]
      have e := hr j (fun i => k * w i)
      simp only [asGrid,gate_scale] at e
      exact e
    rw [ey]
    exact gate_scale a b w k _ _ _ _
end GQ.Star
