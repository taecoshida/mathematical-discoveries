import AxisDemand
import AxisTriples

/-! A local retraction onto allowed colorings. A tape proposes one color per label.
Each block keeps its proposal if it extends to some allowed coloring. Otherwise the
block resets its free entries to u, or to the direct orientation for an arm pair.
Vertices and u never change. No algorithmic cost bound on this finite test is needed. -/

namespace AxisRank.Sampler
open Label
open scoped Classical
noncomputable section

variable {n : ℕ}

abbrev Tape (n : ℕ) := Label n → Fin 3

def base (n : ℕ) : Finset (Label n) :=
  {vertex none, vertex (some 0), p false, p true, extra, pair 0 false, pair 0 true}

def levelBlock (i : Fin n) : Finset (Label n) :=
  {vertex (some i.castSucc), vertex (some i.succ), p false, pair i.succ false, pair i.succ true}

def armBlock (e : Edge n) : Finset (Label n) :=
  {vertex e.val.1, vertex e.val.2, p false, arm e, arm (reverse e)}

def deps : Label n → Finset (Label n)
  | vertex v => {vertex v}
  | p false => {p false}
  | p true | extra => base n
  | pair i _ => Fin.cases (base n) levelBlock i
  | arm e => armBlock e

def fallback : Label n → Label n
  | vertex v => vertex v
  | arm e => vertex e.val.1
  | _ => p false

def Extends (t : Tape n) (s : Finset (Label n)) :=
  ∃ c, Allowed c ∧ ∀ l ∈ s, t l = c l

def sample (t : Tape n) (x : Label n) :=
  if Extends t (deps x) then t x else t (fallback x)

@[simp] theorem sample_vertex (t : Tape n) (v : Vertex n) :
    sample t (vertex v) = t (vertex v) := by simp [sample, fallback]

@[simp] theorem sample_u (t : Tape n) : sample t (p false) = t (p false) := by
  simp [sample, fallback]

theorem armBlock_rev (e : Edge n) : armBlock (reverse e) = armBlock e := by
  ext x
  simp only [armBlock, Finset.mem_insert, Finset.mem_singleton]
  change (x = vertex e.val.2 ∨ x = vertex e.val.1 ∨ x = p false ∨ x = arm (reverse e) ∨
    x = arm e) ↔ _
  tauto

private theorem row_safe (t : Tape n) (r : Row n) (s : Finset (Label n)) (v : Vertex n)
    (hs : ∀ l ∈ rowSet r, l ∈ s ∧ (fallback l = l ∨ deps l = s) ∧
      (fallback l = p false ∨ fallback l = vertex v)) :
    ∃ a : Fin 3, ∀ l ∈ rowSet r, sample t l ≠ a := by
  by_cases h : Extends t s
  · obtain ⟨c,hc,he⟩ := h
    obtain ⟨a,ha⟩ := hc.1 r
    refine ⟨a, fun l hl => ?_⟩
    obtain ⟨hl',hdep,_⟩ := hs l hl
    have hm : sample t l = t l := by
      rcases hdep with hfix|hd
      · simp [sample, hfix]
      · rw [sample, hd, ite_eq_left (show Extends t s from ⟨c,hc,he⟩)]
    rw [hm, he l hl']
    exact ha l hl
  · obtain ⟨a,hu,hv⟩ := Triples.missing (t (p false)) (t (vertex v))
    refine ⟨a, fun l hl => ?_⟩
    obtain ⟨_,hdep,hfall⟩ := hs l hl
    have hm : sample t l = t (fallback l) := by
      rcases hdep with hfix|hd
      · simp [sample, hfix]
      · rw [sample, hd, ite_eq_right h]
    rw [hm]
    rcases hfall with hu'|hv'
    · rwa [hu']
    · rwa [hv']

theorem sample_allowed (t : Tape n) : Allowed (sample t) := by
  constructor
  · intro r
    cases r with
    | baseE => apply row_safe t _ (base n) none; simp [rowSet, deps, fallback, base]
    | baseP => apply row_safe t _ (base n) none; simp [rowSet, deps, fallback, base]
    | star i b =>
      cases i using Fin.cases with
      | zero => apply row_safe t _ (base n) (some 0); cases b <;> simp [rowSet, deps, fallback, base]
      | succ i =>
        apply row_safe t _ (levelBlock i) (some i.succ)
        cases b <;> simp [rowSet, deps, fallback, levelBlock]
    | starV b =>
      apply row_safe t _ (base n) (some 0)
      cases b <;> simp [rowSet, deps, fallback, base]
    | starExtra b =>
      apply row_safe t _ (base n) (some 0)
      cases b <;> simp [rowSet, deps, fallback, base]
    | link i =>
      apply row_safe t _ (levelBlock i) (some i.castSucc)
      simp [rowSet, deps, fallback, levelBlock]
    | spoke e =>
      apply row_safe t _ (armBlock e) e.val.1
      simp [rowSet, deps, fallback, armBlock]
  · intro e
    simp only [sample_vertex, sample_u]
    simp only [sample, deps, armBlock_rev, fallback]
    by_cases h : Extends t (armBlock e)
    · erw [ite_eq_left h, ite_eq_left h]
      obtain ⟨c,hc,he⟩ := h
      rw [he (arm e) (by simp [armBlock]), he (arm (reverse e)) (by simp [armBlock]),
          he (vertex e.val.1) (by simp [armBlock]), he (vertex e.val.2) (by simp [armBlock]),
          he (p false) (by simp [armBlock])]
      exact hc.2 e
    · erw [ite_eq_right h, ite_eq_right h]
      exact .inl ⟨rfl,rfl⟩

#print axioms sample_allowed

end
end AxisRank.Sampler
