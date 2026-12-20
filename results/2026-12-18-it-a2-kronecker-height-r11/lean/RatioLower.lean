import RatioTwo

/-! Integral decomposition and normalization for unequal generated kernels.
    The modular lower-bound argument is documented separately. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace SquareHeight.Mixed.RatioTwo
open SquareHeight SquareHeight.Mixed
variable {m n p q H : Nat}

private theorem mixed_decompose_of_spans {A : Mat m n} {B : Mat p q}
    {u : Vec (Fin n)} {v : Vec (Fin q)} {z : Fin n}
    (ha : Generated A u z)
    (hb : ∀ x, ker B x → ∃ c : Int, x = fun j => c * v j)
    {X : Vec (Fin n × Fin q)} (hx : mixKer A B X) :
    ∃ a : Vec (Fin q), ∃ b : Vec (Fin n), ∀ i j,
      X (i,j) = u i * a j + b i * v j := by
  have hr (s : Fin p) : ker A (fun i => act B (fun j => X (i,j)) s) :=
    fun r => (mix_iff A B X).mp hx r s
  let a := fun j => X (z,j)
  let W := fun i j => 1 * X (i,j) - u i * a j
  have hw (i : Fin n) : ker B (W i) := by
    intro s
    unfold W
    rw [act_comb B (fun j => X (i,j)) a 1 (u i) s, Int.one_mul]
    exact Int.sub_eq_zero.mpr (ha _ (hr s) i)
  let b (i : Fin n) := Classical.choose (hb (W i) (hw i))
  refine ⟨a, b, ?_⟩
  intro i j
  have eq := congrFun (Classical.choose_spec (hb (W i) (hw i))) j
  change 1 * X (i,j) - u i * a j = b i * v j at eq
  simp only [Int.one_mul] at eq
  omega

/-- Manuscript Lemma 4. Only the left kernel generator needs a unit coordinate. -/
theorem integral_decomposition {A : Mat m n} {B : Mat p q}
    {u : Vec (Fin n)} {v : Vec (Fin q)} {z : Fin n}
    (huz : u z = 1)
    (ha : ∀ x, ker A x ↔ ∃ c : Int, x = fun i => c * u i)
    (hb : ∀ x, ker B x ↔ ∃ c : Int, x = fun j => c * v j)
    {X : Vec (Fin n × Fin q)} (hx : mixKer A B X) :
    ∃ a : Vec (Fin q), ∃ b : Vec (Fin n), ∀ i j,
      X (i,j) = u i * a j + b i * v j := by
  apply mixed_decompose_of_spans (z := z) (u := u) (v := v) (A := A) (B := B) ?_ ?_ hx
  · intro x hker i
    obtain ⟨c, rfl⟩ := (ha x).mp hker
    simp only [huz, Int.mul_one]
    exact Int.mul_comm _ _
  · exact fun x hker => (hb x).mp hker

theorem mixed_decompose {A : Mat m n} {B : Mat p q}
    {u : Vec (Fin n)} {v : Vec (Fin q)} {z : Fin n} {w : Fin q}
    (ha : Generated A u z) (hb : Generated B v w)
    {X : Vec (Fin n × Fin q)} (hx : mixKer A B X) :
    ∃ a : Vec (Fin q), ∃ b : Vec (Fin n), ∀ i j,
      X (i,j) = u i * a j + b i * v j := by
  apply mixed_decompose_of_spans ha ?_ hx
  intro x hker
  exact ⟨x w, funext fun j => (hb x hker j).trans (Int.mul_comm _ _)⟩

theorem mixed_normalize {A : Mat m n} {B : Mat p q}
    {u : Vec (Fin n)} {v : Vec (Fin q)} {z i₁ : Fin n} {w : Fin q}
    (ha : Generated A u z) (hb : Generated B v w) (h1 : u i₁ = 1)
    {X : Vec (Fin n × Fin q)} (hx : mixKer A B X) :
    ∃ a : Vec (Fin q), ∃ b : Vec (Fin n),
      b i₁ = 0 ∧ (∀ j, a j = X (i₁,j)) ∧
      ∀ i j, X (i,j) = u i * a j + b i * v j := by
  obtain ⟨a,b,he⟩ := mixed_decompose ha hb hx
  refine ⟨fun j => a j + b i₁ * v j, fun i => b i - u i * b i₁, ?_, ?_, ?_⟩
  · simp [h1]
  · intro j
    rw [he,h1,Int.one_mul]
  · intro i j
    rw [he]
    grind

theorem normalized_grid {H d : Nat}
    {X : Vec (Col H × Col (2*H))}
    (hH : 2 ≤ H) (hx : mixKer (family H) (family (2*H)) X) (hbd : Bdd X d) :
    ∃ a : Vec (Col (2*H)), ∃ b : Vec (Col H),
      Bdd a d ∧ b (P H 1) = 0 ∧
      (∀ i j, X (i,j) = gen H i * a j + b i * gen (2*H) j) ∧
      ∀ i j, 1 ≤ i → i ≤ H → 1 ≤ j → j ≤ 2*H →
        ((i:Int) * a (P (2*H) j) + b (P H i) * (j:Int)).natAbs ≤ d := by
  obtain ⟨a,b,hb,ha,he⟩ := mixed_normalize
    (family_generated (H := H)) (family_generated (H := 2*H))
    (gen_P (H := H) (i := 1) (by omega) (by omega)) hx
  refine ⟨a,b,fun j => ?_,hb,he,?_⟩
  · rw [ha]
    exact hbd _
  · intro i j hi hiH hj hjH
    have hh := hbd (P H i,P (2*H) j)
    rw [he,gen_P hi hiH,gen_P hj hjH] at hh
    exact hh

theorem top_nonzero_even {H d : Nat}
    {X : Vec (Col H × Col (2*H))}
    (hH : 2 ≤ H) (hd : d < H) (hn : NZ X) (hbd : Bdd X d)
    {a : Vec (Col (2*H))} {b : Vec (Col H)}
    (he : ∀ i j, X (i,j) = gen H i * a j + b i * gen (2*H) j) :
    a (P (2*H) (2*H)) ≠ 0 ∧ a (P (2*H) (2*H)) % 2 = 0 := by
  let i₀ := P H H
  let j₀ := P (2*H) (2*H)
  have hi : gen H i₀ = (H:Int) := gen_P (by omega) (by omega)
  have hj : gen (2*H) j₀ = (2*H:Int) := by
    dsimp [j₀]
    rw [gen_P (by omega) (by omega)]
    omega
  change a j₀ ≠ 0 ∧ a j₀ % 2 = 0
  constructor
  · intro hz
    have bz (i : Col H) : b i = 0 := by
      have h := hbd (i,j₀)
      rw [he,hz,hj,Int.mul_zero,Int.zero_add,Int.mul_comm] at h
      apply short_multiple (x := (2*H:Int))
      omega
    have az (j : Col (2*H)) : a j = 0 := by
      have h := hbd (i₀,j)
      rw [he,hi,bz,Int.zero_mul,Int.add_zero] at h
      apply short_multiple (x := (H:Int))
      omega
    obtain ⟨⟨i,j⟩,h⟩ := hn
    apply h
    rw [he,az,bz,Int.mul_zero,Int.zero_mul,Int.add_zero]
  · have h := hbd (i₀,j₀)
    rw [he,hi,hj] at h
    have hw : (H:Int) * (a j₀ + 2 * b i₀) =
        (H:Int)*a j₀ + b i₀*(2*H:Int) := by grind
    rw [←hw] at h
    have hz : a j₀ + 2*b i₀ = 0 := by
      apply short_multiple (x := (H:Int))
      omega
    omega

end SquareHeight.Mixed.RatioTwo

#print axioms SquareHeight.Mixed.RatioTwo.integral_decomposition
#print axioms SquareHeight.Mixed.RatioTwo.mixed_decompose
#print axioms SquareHeight.Mixed.RatioTwo.mixed_normalize
#print axioms SquareHeight.Mixed.RatioTwo.normalized_grid

#print axioms SquareHeight.Mixed.RatioTwo.top_nonzero_even
