import GStarProbe
namespace GQ.Star
variable {q : ℕ} (a b c d : Fin q)

theorem probe_all (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (j : Fin q) :
    ∃ i z u v r s t w n, privateProbe a b c j i z u v r s t w n := by
  by_cases h : a = j
  · subst j
    exact ⟨_,_,_,_,_,_,_,_,_,probe_zero a b c d ab ac ad bc bd cd⟩
  by_cases k : b = j
  · subst j
    exact ⟨_,_,_,_,_,_,_,_,_,probe_one a b c d ab ac ad bc bd cd⟩
  by_cases l : c = j
  · subst j
    exact ⟨_,_,_,_,_,_,_,_,_,(probe_more a b c d ab ac ad bc bd cd).1⟩
  exact ⟨_,_,_,_,_,_,_,_,_,(probe_more a b c j ab ac h bc k l).2⟩

end GQ.Star
