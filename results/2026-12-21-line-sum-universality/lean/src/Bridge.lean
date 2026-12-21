import Assembly
import BoxSpan
namespace TernaryAssembly
open scoped BigOperators
abbrev Q := LRBox.Q
abbrev C := LRBox.C
abbrev W (n : ℕ) := Word C n
abbrev X (n : ℕ) := Word Q n
def localGood : (Q → ℚ) → Prop := LRBox.Good
def φ : C → Q → ℚ := LRBox.power
def s : C → Q := LRBox.probe

theorem concrete_expand (n : ℕ) (f : X n → ℚ) (hf : Good localGood n f) (x : X n) :
    f x = synth φ n (fun w => f (select s n w)) x := by
  apply expand φ s localGood _ n f hf x
  intro g hg a
  have h := congrFun (LRBox.expand hg) a
  simpa [LRBox.combine, φ, s, mul_comm] using h

def AllLines : (n : ℕ) → (X n → ℚ) → Prop
  | 0, _ => True
  | n+1, f => (∀ x : X n, LRBox.Lines (fun a => f (a,x))) ∧
      (∀ a : Q, AllLines n (fun x => f (a,x)))

def HasRainbow : (n : ℕ) → X n → Prop
  | 0, _ => False
  | n+1, x => LRBox.Rainbow x.1 ∨ HasRainbow n x.2

theorem rainbow_box_zero (n : ℕ) (w : W n) (x : X n)
    (hr : HasRainbow n x) : prodBox φ n w x = 0 := by
  induction n with
  | zero => exact False.elim hr
  | succ n ih =>
    rcases w with ⟨i,w⟩
    rcases x with ⟨a,x⟩
    change LRBox.Rainbow a ∨ HasRainbow n x at hr
    change φ i a * prodBox φ n w x = 0
    rcases hr with h | h
    · rw [show φ i a = 0 from (LRBox.power_good i).vanish _ h, zero_mul]
    · rw [ih w x h, mul_zero]

theorem good_of_lines_rainbow (n : ℕ) (f : X n → ℚ)
    (hl : AllLines n f) (hz : ∀ x, HasRainbow n x → f x = 0) : Good localGood n f := by
  induction n with
  | zero => trivial
  | succ n ih =>
    change (∀ x : X n, LRBox.Lines (fun a => f (a,x))) ∧
      (∀ a : Q, AllLines n (fun x => f (a,x))) at hl
    change (∀ x : X n, localGood (fun a => f (a,x))) ∧
      (∀ a : Q, Good localGood n (fun x => f (a,x)))
    constructor
    · intro x
      exact ⟨hl.1 x, fun a h => hz (a,x) (Or.inl h)⟩
    · intro a
      exact ih (fun x => f (a,x)) (hl.2 a) (fun x h => hz (a,x) (Or.inr h))

theorem good_of_mask (n : ℕ) (f : X n → ℚ) (L : Set (W n))
    (hl : AllLines n f)
    (hmask : ∀ x, (∀ w ∈ L, prodBox φ n w x = 0) → f x = 0) :
    Good localGood n f := by
  apply good_of_lines_rainbow n f hl
  intro x hx
  exact hmask x (fun w _ => rainbow_box_zero n w x hx)

/-- Conditional circuit-assembly criterion in actual block coordinates.
For all allowed tensors the mask and line constraints imply Good. If the extraction
constraints force their selector values to be proportional, all such tensors
are proportional (no residual hidden kernel). -/
theorem masked_proportional (n : ℕ) (f g : X n → ℚ) (L : Set (W n))
    (hf : AllLines n f) (hg : AllLines n g)
    (mf : ∀ x, (∀ w ∈ L, prodBox φ n w x = 0) → f x = 0)
    (mg : ∀ x, f x = 0 → g x = 0)
    (k : ℚ)
    (hcoef : ∀ w ∈ L, g (select s n w) = k * f (select s n w)) :
    ∀ x, g x = k * f x := by
  have mg' : ∀ x, (∀ w ∈ L, prodBox φ n w x = 0) → g x = 0 :=
    fun x hx => mg x (mf x hx)
  have hδ : ∀ i j, φ i (s j) = if i=j then 1 else 0 := LRBox.isolate
  have hc : ∀ w, g (select s n w) = k * f (select s n w) := by
    intro w
    by_cases hw : w ∈ L
    · exact hcoef w hw
    · have hz := missing_word_zero φ s hδ n L f mf w hw
      rw [hz, mg _ hz, mul_zero]
  apply synth_support_line φ s localGood _ n f g
    (good_of_mask n f L hf mf) (good_of_mask n g L hg mg') k hc
  intro y hy a
  have hh := congrFun (LRBox.expand hy) a
  simpa [LRBox.combine, φ, s, mul_comm] using hh

#print axioms concrete_expand
#print axioms rainbow_box_zero
#print axioms good_of_lines_rainbow
#print axioms good_of_mask
#print axioms masked_proportional
end TernaryAssembly
