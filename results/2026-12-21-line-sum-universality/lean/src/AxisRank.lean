import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The core-and-arm matrix of the ternary axis construction.
Rows are actual sums, with one column per label. We work over any commutative
ring, so in particular the parameterisation is integral without saturation. -/

namespace AxisRank
abbrev Level (n : ℕ) := Fin (n+1)
abbrev Vertex (n : ℕ) := Option (Level n)  -- none is B
abbrev Edge (n : ℕ) := {ij : Vertex n × Vertex n // ij.1 ≠ ij.2}

inductive Label (n : ℕ)
  | extra                      -- third member of E₀
  | pair (i : Level n) (b : Bool)
  | p (b : Bool)               -- false is u, true is v
  | vertex (i : Vertex n)
  | arm (e : Edge n)
  deriving Fintype

inductive Row (n : ℕ)
  | baseE
  | baseP
  | star (i : Level n) (b : Bool)
  | starV (b : Bool)
  | starExtra (b : Bool)
  | link (i : Fin n)
  | spoke (e : Edge n)

open Label
variable {n : ℕ} {R : Type*} [CommRing R]

def sums (x : Label n → R) : Row n → R
  | .baseE => x (vertex none) + x extra + x (pair 0 false) + x (pair 0 true)
  | .baseP => x (vertex none) + x (p false) + x (p true)
  | .star i b => x (vertex (some i)) + x (p false) + x (pair i b)
  | .starV b => x (vertex (some 0)) + x (p true) + x (pair 0 b)
  | .starExtra b => x (vertex (some 0)) + x (p b) + x extra
  | .link i => x (vertex (some i.castSucc)) + x (pair i.succ false) + x (pair i.succ true)
  | .spoke e => x (vertex e.val.1) + x (p false) + x (arm e)

def matrix (n : ℕ) (R : Type*) [CommRing R] : (Label n → R) →ₗ[R] (Row n → R) where
  toFun := sums
  map_add' := by intro x y; funext r; cases r <;> simp [sums] <;> ring
  map_smul' := by intro a x; funext r; cases r <;> simp [sums] <;> ring

def gap (x : Label n → R) := x (p false) - x (pair (Fin.last n) false)

def negWeight (R : Type*) [CommRing R] : Vertex n → R
  | none => -6 * 2^n
  | some i => -6 * 2^n + 2^(n-i.val)

def weight (n : ℕ) (R : Type*) [CommRing R] : Label n → R
  | extra => 2 * 2^n
  | pair i _ => 3 * 2^n - 2^(n-i.val)
  | p _ => 3 * 2^n
  | vertex i => negWeight R i
  | arm e => -negWeight R e.val.1 - 3 * 2^n

lemma pow_step (i : Fin n) :
    (2:R)^(n-i.castSucc.val) = 2^(n-i.succ.val) * 2 := by
  have h : n-i.castSucc.val = n-i.succ.val+1 := by
    change n-i.val = n-(i.val+1)+1
    omega
  rw [h, pow_succ]

theorem weight_solves (n : ℕ) (R : Type*) [CommRing R] :
    weight n R ∈ LinearMap.ker (matrix n R) := by
  change sums (weight n R) = 0
  funext r
  cases r <;> simp only [sums, weight, negWeight, Pi.zero_apply, Fin.val_zero,
    Nat.sub_zero, pow_step] <;> ring

theorem gap_weight (n : ℕ) (R : Type*) [CommRing R] : gap (weight n R) = 1 := by
  simp [gap, weight]

theorem weight_ne_zero (n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    weight n R ≠ 0 := by
  intro h
  have hh := gap_weight n R
  rw [h] at hh
  simp [gap] at hh

variable {x : Label n → R}

lemma row_zero (hx : x ∈ LinearMap.ker (matrix n R)) (r : Row n) : sums x r = 0 :=
  congrFun (show sums x = 0 from hx) r

lemma pair_eq (hx : x ∈ LinearMap.ker (matrix n R)) (i : Level n) (b : Bool) :
    x (pair i b) = x (pair i false) := by
  have h := row_zero hx (.star i b)
  have k := row_zero hx (.star i false)
  simp only [sums] at h k
  linear_combination h - k

/-- The deficit from u doubles at each step going backwards. -/
theorem recurrence (hx : x ∈ LinearMap.ker (matrix n R)) (i : Fin n) :
    x (p false) - x (pair i.castSucc false) =
      2 * (x (p false) - x (pair i.succ false)) := by
  have h := row_zero hx (.link i)
  have k := row_zero hx (.star i.castSucc false)
  simp only [sums] at h k
  rw [pair_eq hx i.succ true] at h
  linear_combination h - k

theorem deficit (hx : x ∈ LinearMap.ker (matrix n R)) (i : Level n) :
    x (p false) - x (pair i false) = 2^(n-i.val) * gap x := by
  induction i using Fin.reverseInduction with
  | last => simp [gap]
  | cast j ih => rw [recurrence hx, ih, pow_step]; ring

theorem gap_injective_at_zero (hx : x ∈ LinearMap.ker (matrix n R)) (hg : gap x = 0) :
    x = 0 := by
  have he (i : Level n) (b : Bool) : x (pair i b) = x (p false) := by
    have h := deficit hx i
    rw [hg, mul_zero] at h
    exact (pair_eq hx i b).trans (sub_eq_zero.mp h).symm
  have h₁ := row_zero hx (.star 0 false)
  have h₂ := row_zero hx (.starV false)
  have h₃ := row_zero hx (.starExtra false)
  have h₄ := row_zero hx .baseE
  have h₅ := row_zero hx .baseP
  simp only [sums, he] at h₁ h₂ h₃ h₄ h₅
  have hv : x (p true) = x (p false) := by linear_combination h₂ - h₁
  have ha : x extra = x (p false) := by linear_combination h₃ - h₁
  rw [hv] at h₅
  rw [ha] at h₄
  have hu : x (p false) = 0 := by linear_combination h₄ - h₅
  have hn (i : Vertex n) : x (vertex i) = 0 := by
    cases i with
    | none => simpa [hu] using h₅
    | some j => simpa [sums, he, hu] using row_zero hx (.star j false)
  funext l
  change x l = 0
  cases l with
  | extra => exact ha.trans hu
  | pair i b => exact (he i b).trans hu
  | p b => cases b; exact hu; exact hv.trans hu
  | vertex i => exact hn i
  | arm e => simpa [sums, hn, hu] using row_zero hx (.spoke e)

theorem solution_formula (hx : x ∈ LinearMap.ker (matrix n R)) :
    x = gap x • weight n R := by
  apply sub_eq_zero.mp
  apply gap_injective_at_zero (Submodule.sub_mem _ hx
    (Submodule.smul_mem _ _ (weight_solves n R)))
  simp [gap, weight]
  ring

theorem ker_eq_span (n : ℕ) (R : Type*) [CommRing R] :
    LinearMap.ker (matrix n R) = Submodule.span R {weight n R} := by
  apply le_antisymm
  · intro x hx
    exact Submodule.mem_span_singleton.mpr ⟨gap x, (solution_formula hx).symm⟩
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (weight_solves n R))

theorem nullity (n : ℕ) (K : Type*) [Field K] :
    Module.finrank K (LinearMap.ker (matrix n K)) = 1 := by
  rw [ker_eq_span]
  exact finrank_span_singleton (weight_ne_zero n K)

theorem rank (n : ℕ) (K : Type*) [Field K] :
    Module.finrank K (LinearMap.range (matrix n K)) + 1 = Fintype.card (Label n) := by
  simpa only [nullity, Module.finrank_fintype_fun_eq_card] using
    (matrix n K).finrank_range_add_finrank_ker

theorem edge_count (n : ℕ) :
    Fintype.card (Edge n) = (n+2)*(n+1) := by
  let diagonal : {ij : Vertex n × Vertex n // ij.1 = ij.2} ≃ Vertex n :=
    { toFun := fun ij => ij.val.1
      invFun := fun i => ⟨(i,i),rfl⟩
      left_inv := by rintro ⟨⟨i,j⟩,h⟩; change i = j at h; subst j; rfl
      right_inv := by intro i; rfl }
  have h := Fintype.card_subtype_compl (fun ij : Vertex n × Vertex n => ij.1 = ij.2)
  rw [Fintype.card_congr diagonal, Fintype.card_prod] at h
  change Fintype.card (Edge n) = _ at h
  rw [h, show Fintype.card (Vertex n) = n+2 by simp [Vertex, Level]]
  rw [show (n+2)*(n+2) = (n+2)*(n+1) + (n+2) by ring]
  omega

theorem label_count (n : ℕ) : Fintype.card (Label n) = (n+3)^2 := by
  rw [← Fintype.card_congr (Label.proxyTypeEquiv n)]
  change Fintype.card (Unit ⊕ (_ : Level n) × Bool ⊕ Bool ⊕ Vertex n ⊕ Edge n) = _
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_bool, edge_count]
  simp [Level, Vertex]
  ring

theorem exact_rank (n : ℕ) (K : Type*) [Field K] :
    Module.finrank K (LinearMap.range (matrix n K)) = (n+3)^2 - 1 := by
  have h := rank n K
  rw [label_count] at h
  omega

/-- For all n, even zero, two entries have difference one. -/
theorem primitive (n : ℕ) (d : ℤ) (hd : ∀ l, d ∣ weight n ℤ l) : IsUnit d := by
  apply isUnit_of_dvd_one
  rw [← gap_weight n ℤ]
  exact dvd_sub (hd _) (hd _)

/-- The two E-endpoints themselves are coprime for n positive. -/
theorem endpoint_gcd (n : ℕ) (hn : 1 ≤ n) :
    Int.gcd (weight n ℤ extra) (weight n ℤ (pair (Fin.last n) false)) = 1 := by
  cases n with
  | zero => omega
  | succ k =>
    let a := weight (k+1) ℤ extra
    let b := weight (k+1) ℤ (pair (Fin.last (k+1)) false)
    have bezout : a * (9 * 2^k) - b * (3 * 2^(k+1)+1) = 1 := by
      simp [a, b, weight, pow_succ]
      ring
    have hd : (↑(Int.gcd a b) : ℤ) ∣ 1 := by
      rw [← bezout]
      exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)
    have hu := Int.isUnit_iff.mp (isUnit_of_dvd_one hd)
    change Int.gcd a b = 1
    omega

/-! Magnitude bounds. This section treats only weights and sums, independently
of which configurations the colorings admit. -/

def positive (l : Label n) : Prop := ∀ i, l ≠ vertex i

lemma power_bounds (i : Level n) : 1 ≤ (2:ℤ)^(n-i.val) ∧ (2:ℤ)^(n-i.val) ≤ 2^n :=
  ⟨one_le_pow₀ (by decide), pow_le_pow_right₀ (by decide) (Nat.sub_le _ _)⟩

theorem vertex_bounds (i : Vertex n) :
    -6 * (2:ℤ)^n ≤ weight n ℤ (vertex i) ∧ weight n ℤ (vertex i) ≤ -5 * 2^n := by
  have h : 1 ≤ (2:ℤ)^n := one_le_pow₀ (by decide)
  cases i with
  | none => simp only [weight, negWeight]; omega
  | some j => have := power_bounds j; simp only [weight, negWeight]; omega

theorem positive_bounds {l : Label n} (hp : positive l) :
    2 * (2:ℤ)^n ≤ weight n ℤ l ∧ weight n ℤ l ≤ 3 * 2^n := by
  have h : 1 ≤ (2:ℤ)^n := one_le_pow₀ (by decide)
  cases l with
  | extra => simp only [weight]; omega
  | pair i b => have := power_bounds i; simp only [weight]; omega
  | p b => simp only [weight]; omega
  | vertex i => exact False.elim (hp i rfl)
  | arm e =>
    have hh := vertex_bounds e.val.1
    simp only [weight] at hh ⊢
    omega

theorem singleton_bounds (l : Label n) :
    (2:ℤ)^(n+1) ≤ |weight n ℤ l| ∧ |weight n ℤ l| ≤ 3 * 2^(n+1) := by
  have h : 1 ≤ (2:ℤ)^n := one_le_pow₀ (by decide)
  rw [pow_succ]
  by_cases hp : positive l
  · have := positive_bounds hp
    rw [abs_of_nonneg (show 0 ≤ weight n ℤ l by omega)]
    omega
  · unfold positive at hp
    push Not at hp
    obtain ⟨v, rfl⟩ := hp
    have := vertex_bounds v
    rw [abs_of_nonpos (show weight n ℤ (vertex v) ≤ 0 by omega)]
    omega

theorem extremes (n : ℕ) :
    weight n ℤ extra = 2^(n+1) ∧ weight n ℤ (vertex none) = -3 * 2^(n+1) := by
  simp only [weight, negWeight, pow_succ]
  constructor <;> ring

theorem positive_pair {l m : Label n} (hl : positive l) (hm : positive m) :
    2 * (2:ℤ)^(n+1) ≤ weight n ℤ l + weight n ℤ m ∧
    weight n ℤ l + weight n ℤ m ≤ 3 * 2^(n+1) := by
  have := positive_bounds hl
  have h := positive_bounds hm
  rw [pow_succ]
  omega

theorem mixed_pair {l : Label n} (hl : positive l) (i : Vertex n) :
    -2 * (2:ℤ)^(n+1) ≤ weight n ℤ l + weight n ℤ (vertex i) ∧
    weight n ℤ l + weight n ℤ (vertex i) ≤ -(2^(n+1)) := by
  have := positive_bounds hl
  have h := vertex_bounds i
  rw [pow_succ]
  omega

def reverse (e : Edge n) : Edge n := ⟨(e.val.2,e.val.1), Ne.symm e.property⟩

theorem square_sum (e : Edge n) :
    weight n ℤ (vertex e.val.1) + weight n ℤ (vertex e.val.2) +
    weight n ℤ (arm e) + weight n ℤ (arm (reverse e)) = -3 * 2^(n+1) := by
  simp only [weight, reverse, pow_succ]
  ring

/-- Every subset of the base four-set has a sum of this form.
Here a counts its E₀ labels and b records the presence of B. -/
def baseValue (n : ℕ) (a : Fin 4) (b : Bool) : ℤ :=
  ((a.val : ℤ) - (if b then 3 else 0)) * 2^(n+1)

/-- Numerical cases used after a combinatorial classification of overlaps.
This predicate describes raw sums before the common box sign is applied. -/
inductive Overlap (n : ℕ) : ℤ → Prop
  | zero : Overlap n 0
  | row (r : Row n) : Overlap n (sums (weight n ℤ) r)
  | single (l : Label n) : Overlap n (weight n ℤ l)
  | both (l m : Label n) (hl : positive l) (hm : positive m) :
      Overlap n (weight n ℤ l + weight n ℤ m)
  | mixed (l : Label n) (hl : positive l) (i : Vertex n) :
      Overlap n (weight n ℤ l + weight n ℤ (vertex i))
  | base (a : Fin 4) (b : Bool) : Overlap n (baseValue n a b)
  | square (e : Edge n) :
      Overlap n (weight n ℤ (vertex e.val.1) + weight n ℤ (vertex e.val.2) +
                 weight n ℤ (arm e) + weight n ℤ (arm (reverse e)))

theorem overlap_bounds {z : ℤ} (h : Overlap n z) :
    z = 0 ∨ ((2:ℤ)^(n+1) ≤ |z| ∧ |z| ≤ 3 * 2^(n+1)) := by
  have ht : 1 ≤ (2:ℤ)^(n+1) := one_le_pow₀ (by decide)
  cases h with
  | zero => exact Or.inl rfl
  | row r => exact Or.inl (row_zero (weight_solves n ℤ) r)
  | single l => exact Or.inr (singleton_bounds l)
  | both l m hl hm =>
    have := positive_pair hl hm
    rw [abs_of_nonneg (show 0 ≤ weight n ℤ l + weight n ℤ m by omega)]
    omega
  | mixed l hl i =>
    have := mixed_pair hl i
    rw [abs_of_nonpos (show weight n ℤ l + weight n ℤ (vertex i) ≤ 0 by omega)]
    omega
  | square e =>
    rw [square_sum, abs_of_nonpos (show (-3:ℤ) * 2^(n+1) ≤ 0 by omega)]
    omega
  | base a b =>
    let c : ℤ := (a.val : ℤ) - (if b then 3 else 0)
    have hc : -3 ≤ c ∧ c ≤ 3 := by unfold c; split <;> omega
    change c * (2:ℤ)^(n+1) = 0 ∨ _
    unfold baseValue
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (2:ℤ)^(n+1) by omega)]
    by_cases he : c = 0
    · exact Or.inl (by rw [he, zero_mul])
    have ha : 1 ≤ |c| ∧ |c| ≤ 3 := by rw [abs_eq_max_neg]; omega
    refine Or.inr ⟨?_, mul_le_mul_of_nonneg_right ha.2 (by omega)⟩
    simpa using mul_le_mul_of_nonneg_right ha.1 (show 0 ≤ (2:ℤ)^(n+1) by omega)

/-- Conditional numerical conclusion for an array. Singleton isolation and
the overlap classification are explicit hypotheses, not established here. -/
theorem profile {I : Type*} (f : I → ℤ)
    (singles : ∀ l : Label n, ∃ i, f i = weight n ℤ l ∨ f i = -weight n ℤ l)
    (overlaps : ∀ i, ∃ z, Overlap n z ∧ (f i = z ∨ f i = -z)) :
    (∀ d : ℤ, (∀ i, d ∣ f i) → IsUnit d) ∧
    (∃ i, |f i| = 2^(n+1)) ∧ (∃ i, |f i| = 3 * 2^(n+1)) ∧
    (∀ i, f i = 0 ∨ ((2:ℤ)^(n+1) ≤ |f i| ∧ |f i| ≤ 3 * 2^(n+1))) := by
  have ht : 1 ≤ (2:ℤ)^(n+1) := one_le_pow₀ (by decide)
  have habs (l : Label n) : ∃ i, |f i| = |weight n ℤ l| := by
    obtain ⟨i,hi⟩ := singles l
    exact ⟨i, by rcases hi with h | h <;> simp [h]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd
    apply primitive n d
    intro l
    obtain ⟨i,hi⟩ := singles l
    rcases hi with h | h <;> simpa [h] using hd i
  · obtain ⟨i,hi⟩ := habs extra
    rw [(extremes n).1, abs_of_nonneg (show 0 ≤ (2:ℤ)^(n+1) by omega)] at hi
    exact ⟨i,hi⟩
  · obtain ⟨i,hi⟩ := habs (vertex none)
    rw [(extremes n).2, abs_of_nonpos (show (-3:ℤ) * 2^(n+1) ≤ 0 by omega)] at hi
    exact ⟨i, by omega⟩
  · intro i
    obtain ⟨z, hz, hi⟩ := overlaps i
    rcases hi with h | h <;> simpa [h] using overlap_bounds hz

#print axioms recurrence
#print axioms deficit
#print axioms solution_formula
#print axioms ker_eq_span
#print axioms nullity
#print axioms exact_rank
#print axioms primitive
#print axioms endpoint_gcd
#print axioms overlap_bounds
#print axioms profile
end AxisRank
