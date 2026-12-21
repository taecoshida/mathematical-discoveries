import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Set.Defs
import Mathlib.Data.Rat.Lemmas

open scoped BigOperators
namespace TernaryAssembly
universe u
def Word (A : Type u) : ℕ → Type u
  | 0 => PUnit
  | n+1 => A × Word A n

noncomputable local instance wordDecEq (n : ℕ) : DecidableEq (Word (Fin 3) n) := Classical.decEq _

def select {A : Type u} (s : Fin 3 → A) : (n : ℕ) → Word (Fin 3) n → Word A n
  | 0, _ => PUnit.unit
  | n+1, w => (s w.1, select s n w.2)

def prodBox {A : Type u} (φ : Fin 3 → A → ℚ) :
    (n : ℕ) → Word (Fin 3) n → Word A n → ℚ
  | 0, _, _ => 1
  | n+1, c, x => φ c.1 x.1 * prodBox φ n c.2 x.2

def synth {A : Type u} (φ : Fin 3 → A → ℚ) :
    (n : ℕ) → (Word (Fin 3) n → ℚ) → Word A n → ℚ
  | 0, f, _ => f PUnit.unit
  | n+1, f, x => ∑ i : Fin 3, φ i x.1 * synth φ n (fun w => f (i,w)) x.2

def Good {A : Type u} (P : (A → ℚ) → Prop) :
    (n : ℕ) → (Word A n → ℚ) → Prop
  | 0, _ => True
  | n+1, f =>
      (∀ x : Word A n, P (fun a => f (a,x))) ∧
      (∀ a : A, Good P n (fun x => f (a,x)))

theorem synth_selected {A : Type u} (φ : Fin 3 → A → ℚ) (s : Fin 3 → A)
    (hδ : ∀ i j, φ i (s j) = if i=j then 1 else 0)
    (n : ℕ) (f : Word (Fin 3) n → ℚ) (w : Word (Fin 3) n) :
    synth φ n f (select s n w) = f w := by
  induction n with
  | zero => cases w; rfl
  | succ n ih =>
    rcases w with ⟨j,w⟩
    change (∑ i : Fin 3, φ i (s j) * synth φ n (fun t => f (i,t)) (select s n w)) = f (j,w)
    simp only [ih, hδ]
    simp

theorem expand {A : Type u} (φ : Fin 3 → A → ℚ) (s : Fin 3 → A)
    (P : (A → ℚ) → Prop)
    (localExpand : ∀ g, P g → ∀ a, g a = ∑ i : Fin 3, φ i a * g (s i))
    (n : ℕ) (f : Word A n → ℚ) (hf : Good P n f) (x : Word A n) :
    f x = synth φ n (fun w => f (select s n w)) x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    rcases x with ⟨a,t⟩
    change (∀ x : Word A n, P (fun b => f (b,x))) ∧
      (∀ b : A, Good P n (fun x => f (b,x))) at hf
    change f (a,t) = ∑ i : Fin 3, φ i a * synth φ n (fun w => f (s i, select s n w)) t
    rw [localExpand (fun b => f (b,t)) (hf.1 t) a]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← ih (fun x => f (s i,x)) (hf.2 (s i)) t]

theorem box_selected {A : Type u} (φ : Fin 3 → A → ℚ) (s : Fin 3 → A)
    (hδ : ∀ i j, φ i (s j) = if i=j then 1 else 0)
    (n : ℕ) (u v : Word (Fin 3) n) :
    prodBox φ n u (select s n v) = if u=v then 1 else 0 := by
  classical
  induction n with
  | zero => cases u; cases v; simp [prodBox]; rfl
  | succ n ih =>
    rcases u with ⟨i,u⟩
    rcases v with ⟨j,v⟩
    simp only [prodBox, select]
    rw [hδ, ih]
    by_cases h1 : i=j
    · by_cases h2 : u=v
      · subst j; subst v; simp; rfl
      · have hp : (i,u) ≠ (j,v) := fun h => h2 (congrArg Prod.snd h)
        erw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hp, mul_zero]
    · have hp : (i,u) ≠ (j,v) := fun h => h1 (congrArg Prod.fst h)
      erw [ite_eq_right h1, ite_eq_right hp, zero_mul]

/-- If a tensor vanishes outside the union of specified boxes, no other coefficient
can survive extraction. This statement requires no enumeration of the raw tensor. -/
theorem missing_word_zero {A : Type u} (φ : Fin 3 → A → ℚ) (s : Fin 3 → A)
    (hδ : ∀ i j, φ i (s j) = if i=j then 1 else 0)
    (n : ℕ) (L : Set (Word (Fin 3) n)) (f : Word A n → ℚ)
    (support : ∀ x, (∀ w ∈ L, prodBox φ n w x = 0) → f x = 0)
    (v : Word (Fin 3) n) (hv : v ∉ L) :
    f (select s n v) = 0 := by
  apply support
  intro w hw
  rw [box_selected φ s hδ]
  have hne : w ≠ v := by intro h; exact hv (h ▸ hw)
  simp [hne]

theorem synth_support_line {A : Type u} (φ : Fin 3 → A → ℚ) (s : Fin 3 → A)
    (P : (A → ℚ) → Prop)
    (localExpand : ∀ g, P g → ∀ a, g a = ∑ i : Fin 3, φ i a * g (s i))
    (n : ℕ) (f g : Word A n → ℚ) (hf : Good P n f) (hg : Good P n g)
    (k : ℚ) (hc : ∀ w, g (select s n w) = k * f (select s n w))
    (x : Word A n) : g x = k * f x := by
  have scaleSynth : ∀ (m : ℕ) (F : Word (Fin 3) m → ℚ) (z : Word A m),
      synth φ m (fun w => k * F w) z = k * synth φ m F z := by
    intro m
    induction m with
    | zero => intros; rfl
    | succ m ih =>
      intro F z
      rcases z with ⟨a,t⟩
      change (∑ i : Fin 3, φ i a * synth φ m (fun w => k * F (i,w)) t) =
        k * ∑ i : Fin 3, φ i a * synth φ m (fun w => F (i,w)) t
      simp only [ih, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
  rw [expand φ s P localExpand n g hg x, expand φ s P localExpand n f hf x]
  have hh : (fun w => g (select s n w)) = fun w => k * f (select s n w) := funext hc
  rw [hh, scaleSynth]

#print axioms synth_selected
#print axioms expand
#print axioms box_selected
#print axioms missing_word_zero
#print axioms synth_support_line
end TernaryAssembly
