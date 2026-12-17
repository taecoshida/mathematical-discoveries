import Std
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace ITB1Bridge

def F (x : Int) : List Int → Int
  | [] => 1
  | a :: A => (x-a)*F x A

def D (x : Int) : List Int → Int
  | [] => 0
  | a :: A => F x A+(x-a)*D x A

theorem product_eq (A : List Int) (x : Int) :
    F x A = (A.map fun a => x-a).prod := by
  induction A with
  | nil => rfl
  | cons a A ih => simp [F, ih]

theorem taylor (A : List Int) (x h : Int) :
    ∃ z : Int, F (x+h) A = F x A + h*D x A + h*h*z := by
  induction A with
  | nil => exact ⟨0, by simp [F,D]⟩
  | cons a A ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨D x A+(x+h-a)*z, ?_⟩
    simp only [F,D,hz]
    grind

theorem derivative_shift (A : List Int) (x h : Int) :
    ∃ z : Int, D (x+h) A = D x A + h*z := by
  induction A with
  | nil => exact ⟨0, by simp [D]⟩
  | cons a A ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨w,hw⟩ := taylor A x h
    refine ⟨2*D x A+h*w+(x+h-a)*z, ?_⟩
    simp only [D,hz,hw]
    grind

-- A strong Hensel step. s = p^d, m = p^n. The value and derivative
-- equations and t*q = 1 mod p are carried as explicit witnesses.
structure State (A : List Int) (C p s t m : Int) where
  x : Int
  z : Int
  v : Int
  value : F x A-C = s*s*p*m*z
  deriv : D x A = s*(t+p*v)

theorem step (A : List Int) (C p s t q u m : Int)
    (hinv : t*q = 1+p*u) (b : State A C p s t m) :
    ∃ a : State A C p s t (p*m), a.x-b.x = s*p*m*(-q*b.z) := by
  let h : Int := s*p*m*(-q*b.z)
  obtain ⟨w,hw⟩ := taylor A b.x h
  obtain ⟨k,hk⟩ := derivative_shift A b.x h
  refine ⟨⟨b.x+h, -(u+q*b.v)*b.z+m*q*q*b.z*b.z*w,
      b.v-m*q*b.z*k, ?_, ?_⟩, ?_⟩
  · rw [hw]
    have hv := b.value
    have hd := b.deriv
    calc
      F b.x A + h * D b.x A + h*h*w-C =
          (F b.x A-C)+h*D b.x A+h*h*w := by omega
      _ = s*s*p*m*b.z+h*(s*(t+p*b.v))+h*h*w := by rw [hv,hd]
      _ = s*s*p*m*(b.z-(t*q)*b.z-p*b.v*q*b.z+p*m*q*q*b.z*b.z*w) := by
        dsimp [h]
        clear hinv hv hd hw hk
        grind
      _ = _ := by
        rw [hinv]
        clear hinv hv hd hw hk
        grind
  · rw [hk]
    have hd := b.deriv
    rw [hd]
    dsimp [h]
    clear hinv hd hk hw
    grind
  · change b.x+h-b.x = h
    omega

def modulus (p : Int) : Nat → Int
  | 0 => 1
  | n+1 => p*modulus p n

theorem modulus_eq (p : Int) (n : Nat) : modulus p n = p^n := by
  induction n with
  | zero => simp [modulus]
  | succ n ih => simp [modulus, ih, Int.pow_succ, Int.mul_comm]

noncomputable def tower (A : List Int) (C p s t q u : Int)
    (hinv : t*q = 1+p*u) (b : State A C p s t 1) :
    (n : Nat) → State A C p s t (modulus p n)
  | 0 => b
  | n+1 => Classical.choose
    (step A C p s t q u (modulus p n) hinv (tower A C p s t q u hinv b n))

noncomputable def rootApprox (A : List Int) (C p s t q u : Int)
    (hinv : t*q = 1+p*u) (b : State A C p s t 1) (n : Nat) : Int :=
  (tower A C p s t q u hinv b n).x

theorem rootApprox_zero (A : List Int) (C p s t q u : Int)
    (hinv : t*q = 1+p*u) (b : State A C p s t 1) :
    rootApprox A C p s t q u hinv b 0 = b.x := by
  rfl

theorem rootApprox_next (A : List Int) (C p s t q u : Int)
    (hinv : t*q = 1+p*u) (b : State A C p s t 1) (n : Nat) :
    (s*p*p^n) ∣ (rootApprox A C p s t q u hinv b (n+1) -
      rootApprox A C p s t q u hinv b n) := by
  let B := tower A C p s t q u hinv b n
  have H := Classical.choose_spec (step A C p s t q u (modulus p n) hinv B)
  refine ⟨-q*B.z, ?_⟩
  unfold rootApprox
  rw [tower]
  change (Classical.choose (step A C p s t q u (modulus p n) hinv B)).x - B.x = _
  calc
    _ = s*p*modulus p n*(-q*B.z) := H
    _ = _ := congrArg (fun m => s*p*m*(-q*B.z)) (modulus_eq p n)

theorem rootApprox_value (A : List Int) (C p s t q u : Int)
    (hinv : t*q = 1+p*u) (b : State A C p s t 1) (n : Nat) :
    p^(n+1) ∣ F (rootApprox A C p s t q u hinv b n) A-C := by
  let B := tower A C p s t q u hinv b n
  refine ⟨s*s*B.z, ?_⟩
  change F B.x A-C = _
  calc
    _ = s*s*p*modulus p n*B.z := B.value
    _ = s*s*p*p^n*B.z := congrArg (fun m => s*s*p*m*B.z) (modulus_eq p n)
    _ = _ := by rw [Int.pow_succ]; grind

theorem rootApprox_center (A : List Int) (C p s t q u : Int)
    (hinv : t*q = 1+p*u) (b : State A C p s t 1) (n : Nat) :
    (s*p) ∣ rootApprox A C p s t q u hinv b n - b.x := by
  induction n with
  | zero => rw [rootApprox_zero]; simp
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨w,hw⟩ := rootApprox_next A C p s t q u hinv b n
    refine ⟨a+p^n*w, ?_⟩
    calc
      _ = (rootApprox A C p s t q u hinv b (n+1) -
            rootApprox A C p s t q u hinv b n) +
           (rootApprox A C p s t q u hinv b n-b.x) := by omega
      _ = _ := by rw [ha,hw]; grind

-- Direct semantic statement about integer representatives of an inverse
-- system. The relationship to Mathlib.PadicInt is a separate bridge.
def CompatibleRoot (A : List Int) (C p s r : Int) (xs : Nat → Int) : Prop :=
  xs 0 = r ∧
  (∀ n, p^(n+1) ∣ F (xs n) A-C) ∧
  (∀ n, (s*p*p^n) ∣ xs (n+1)-xs n) ∧
  (∀ n, (s*p) ∣ xs n-r)

theorem strongLift (A : List Int) (C p s r z t q u : Int)
    (hv : F r A-C = s*s*p*z) (hd : D r A = s*t)
    (hi : t*q = 1+p*u) :
    ∃ xs : Nat → Int, CompatibleRoot A C p s r xs := by
  let b : State A C p s t 1 := ⟨r,z,0,by simpa using hv,by simpa using hd⟩
  exact ⟨rootApprox A C p s t q u hi b,rootApprox_zero A C p s t q u hi b,
    rootApprox_value A C p s t q u hi b,
    rootApprox_next A C p s t q u hi b,
    rootApprox_center A C p s t q u hi b⟩

theorem disjoint_centers (A : List Int) (C p s₁ s₂ r₁ r₂ m : Int)
    (xs ys : Nat → Int)
    (hx : CompatibleRoot A C p s₁ r₁ xs)
    (hy : CompatibleRoot A C p s₂ r₂ ys)
    (h₁ : m ∣ s₁*p) (h₂ : m ∣ s₂*p)
    (hsep : ¬m ∣ r₁-r₂) :
    ∀ n, ¬m ∣ xs n-ys n := by
  intro n hh
  apply hsep
  have ha := Int.dvd_trans h₁ (hx.2.2.2 n)
  have hb := Int.dvd_trans h₂ (hy.2.2.2 n)
  have hc := Int.dvd_add (Int.dvd_sub hh ha) hb
  have he : xs n-ys n-(xs n-r₁)+(ys n-r₂) = r₁-r₂ := by omega
  simpa only [he] using hc

-- All finite-precision certificates are connected to actual compatible
-- towers by the Boolean equality checker, with no unproved existence premise.
def inputGood (A : List Int) (C p : Int) (r : Int) (d : Nat) (q : Int) : Bool :=
  let s := p^d
  let z := (F r A-C)/(s*s*p)
  let t := D r A/s
  let u := (t*q-1)/p
  (F r A-C == s*s*p*z) && (D r A == s*t) && (t*q == 1+p*u)

theorem input_lifts (A : List Int) (C p r : Int) (d : Nat) (q : Int)
    (h : inputGood A C p r d q = true) :
    ∃ xs, CompatibleRoot A C p (p^d) r xs := by
  simp only [inputGood, Bool.and_eq_true, beq_iff_eq] at h
  exact strongLift A C p (p^d) r ((F r A-C)/(p^d*p^d*p))
    (D r A/p^d) q ((D r A/p^d*q-1)/p) h.1.1 h.1.2 h.2

structure Witness where
  r : Int
  d : Nat
  q : Int
  deriving Inhabited

def primeAt (j : Fin 8) : Int := ([2, 3, 5, 7, 11, 13, 17, 19] : List Int)[j.val]!
def constantAt (j : Fin 8) : Int := ([2048, 729, 125, 49, 11, 13, 17, 19] : List Int)[j.val]!
def AAt (j : Fin 8) : List Int := ([[0, 1, 2, 11, 12, 14, 16, 18, 19, 37, 39], [0, 7, 13, 21, 34, 35, 37, 48, 54, 77, 107], [43, 53, 55, 59, 76, 91, 147, 150, 164, 176, 192], [28, 38, 54, 57, 76, 113, 116, 129, 139, 175, 177], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]] : List (List Int))[j.val]!
def table (j : Fin 8) (i : Fin 11) : Witness :=
  ([[⟨1, 5, 1⟩, ⟨7, 6, 1⟩, ⟨27, 7, 1⟩, ⟨35, 7, 1⟩, ⟨37, 5, 1⟩, ⟨60, 7, 1⟩, ⟨254, 7, 1⟩, ⟨330, 9, 1⟩, ⟨456, 9, 1⟩, ⟨474, 9, 1⟩, ⟨792, 9, 1⟩],
    [⟨23, 2, 1⟩, ⟨25, 4, 1⟩, ⟨57, 4, 2⟩, ⟨62, 3, 1⟩, ⟨64, 3, 1⟩, ⟨67, 3, 2⟩, ⟨80, 3, 2⟩, ⟨90, 4, 2⟩, ⟨97, 4, 2⟩, ⟨99, 4, 1⟩, ⟨120, 4, 1⟩],
    [⟨0, 1, 1⟩, ⟨3, 1, 4⟩, ⟨5, 1, 4⟩, ⟨9, 1, 3⟩, ⟨14, 1, 2⟩, ⟨17, 1, 4⟩, ⟨18, 1, 1⟩, ⟨22, 1, 1⟩, ⟨96, 2, 4⟩, ⟨236, 3, 3⟩, ⟨386, 3, 2⟩],
    [⟨0, 1, 5⟩, ⟨1, 1, 4⟩, ⟨2, 0, 6⟩, ⟨4, 0, 5⟩, ⟨5, 0, 3⟩, ⟨6, 1, 6⟩, ⟨7, 1, 2⟩, ⟨13, 1, 1⟩, ⟨22, 1, 3⟩, ⟨24, 1, 4⟩, ⟨45, 1, 3⟩],
    [⟨0, 0, 10⟩, ⟨1, 0, 10⟩, ⟨2, 0, 10⟩, ⟨3, 0, 10⟩, ⟨4, 0, 10⟩, ⟨5, 0, 10⟩, ⟨6, 0, 10⟩, ⟨7, 0, 10⟩, ⟨8, 0, 10⟩, ⟨9, 0, 10⟩, ⟨10, 0, 10⟩],
    [⟨0, 0, 11⟩, ⟨1, 0, 7⟩, ⟨2, 0, 1⟩, ⟨3, 0, 6⟩, ⟨4, 0, 9⟩, ⟨5, 0, 10⟩, ⟨6, 0, 9⟩, ⟨7, 0, 6⟩, ⟨8, 0, 1⟩, ⟨9, 0, 7⟩, ⟨10, 0, 11⟩],
    [⟨0, 0, 11⟩, ⟨1, 0, 9⟩, ⟨2, 0, 2⟩, ⟨3, 0, 6⟩, ⟨4, 0, 15⟩, ⟨5, 0, 16⟩, ⟨6, 0, 15⟩, ⟨7, 0, 6⟩, ⟨8, 0, 2⟩, ⟨9, 0, 9⟩, ⟨10, 0, 11⟩],
    [⟨0, 0, 17⟩, ⟨1, 0, 1⟩, ⟨2, 0, 5⟩, ⟨3, 0, 12⟩, ⟨4, 0, 17⟩, ⟨5, 0, 10⟩, ⟨6, 0, 17⟩, ⟨7, 0, 12⟩, ⟨8, 0, 5⟩, ⟨9, 0, 1⟩, ⟨10, 0, 17⟩]] : List (List Witness))[j.val]![i.val]!

theorem allInputs : ∀ j : Fin 8, ∀ i : Fin 11,
    inputGood (AAt j) (constantAt j) (primeAt j) (table j i).r (table j i).d (table j i).q = true :=
  by decide +kernel

def sepMod (j : Fin 8) (i k : Fin 11) : Int :=
  (primeAt j)^(min (table j i).d (table j k).d+1)

theorem allSeparations : ∀ j : Fin 8, ∀ i k : Fin 11, i ≠ k →
    sepMod j i k ∣ (primeAt j)^(table j i).d * primeAt j ∧
    sepMod j i k ∣ (primeAt j)^(table j k).d * primeAt j ∧
    sepMod j i k ∣ (primeAt j)^11 ∧
    ¬sepMod j i k ∣ (table j i).r-(table j k).r :=
  by decide +kernel

theorem allLocalTowers (j : Fin 8) :
    ∃ roots : Fin 11 → Nat → Int,
      (∀ i, CompatibleRoot (AAt j) (constantAt j) (primeAt j)
         ((primeAt j)^(table j i).d) (table j i).r (roots i)) ∧
      (∀ i k, i ≠ k → ¬(primeAt j)^11 ∣ roots i 10-roots k 10) := by
  let roots : Fin 11 → Nat → Int :=
    fun i => Classical.choose (input_lifts (AAt j) (constantAt j) (primeAt j)
      (table j i).r (table j i).d (table j i).q (allInputs j i))
  have hr : ∀ i, CompatibleRoot (AAt j) (constantAt j) (primeAt j)
      ((primeAt j)^(table j i).d) (table j i).r (roots i) :=
    fun i => Classical.choose_spec (input_lifts (AAt j) (constantAt j) (primeAt j)
      (table j i).r (table j i).d (table j i).q (allInputs j i))
  refine ⟨roots, hr, ?_⟩
  intro i k hneq hh
  obtain ⟨ha,hb,hc,hd⟩ := allSeparations j i k hneq
  exact disjoint_centers (AAt j) (constantAt j) (primeAt j) _ _ _ _ _
    (roots i) (roots k) (hr i) (hr k) ha hb hd 10 (Int.dvd_trans hc hh)

-- An integer separation consequence of the CRT construction. Every
-- original factor divides C if x is an integer root of F-C.
theorem factor_dvd (A : List Int) (x a : Int) (ha : a ∈ A) :
    (x-a) ∣ F x A := by
  induction A with
  | nil => simp at ha
  | cons b B ih =>
    simp only [List.mem_cons] at ha
    rcases ha with h | h
    · subst b; exact ⟨F x B, rfl⟩
    · obtain ⟨k,hk⟩ := ih h
      exact ⟨(x-b)*k, by simp [F,hk]; grind⟩

theorem noIntegerRootOfGap (A : List Int) (a b C x : Int)
    (ha : a ∈ A) (hb : b ∈ A) (hC : C ≠ 0)
    (hgap : 2 * (C.natAbs : Int) < b-a) :
    F x A ≠ C := by
  intro hc
  have hda := factor_dvd A x a ha
  have hdb := factor_dvd A x b hb
  rw [hc] at hda hdb
  have h1 : (x-a).natAbs ≤ C.natAbs := by
    by_cases h : (x-a).natAbs ≤ C.natAbs
    · exact h
    · exact False.elim (hC (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hda (by omega)))
  have h2 : (x-b).natAbs ≤ C.natAbs := by
    by_cases h : (x-b).natAbs ≤ C.natAbs
    · exact h
    · exact False.elim (hC (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdb (by omega)))
  omega

-- Multiplicative scaling of the exact root polynomial.
theorem scaleF (A : List Int) (u x : Int) :
    F (u*x) (A.map (fun a => u*a)) = u^A.length*F x A := by
  induction A with
  | nil => simp [F]
  | cons a A ih =>
    simp only [List.map_cons,F,List.length_cons,Int.pow_succ,ih]
    grind

theorem scaleD (A : List Int) (u x : Int) :
    u*D (u*x) (A.map (fun a => u*a)) = u^A.length*D x A := by
  induction A with
  | nil => simp [D]
  | cons a A ih =>
    simp only [List.map_cons,D,List.length_cons,Int.pow_succ,scaleF]
    calc
      _ = u^A.length*u*F x A+(u*x-u*a)*(u*D (u*x) (List.map (fun a => u*a) A)) := by grind
      _ = _ := by rw [ih]; grind

-- Two-modulus Chinese remainder construction and gap enlargement.
theorem crt_two (m n a b u v : Int) (h : m*u+n*v=1) :
    ∃ x : Int, m ∣ x-a ∧ n ∣ x-b := by
  refine ⟨a+(b-a)*m*u, ⟨(b-a)*u, by grind⟩, ⟨(a-b)*v, ?_⟩⟩
  calc
    _ = (b-a)*(m*u-1) := by grind
    _ = (b-a)*(-(n*v)) := by
      have h' : m*u-1 = -(n*v) := by omega
      rw [h']
    _ = _ := by grind

theorem keep_congruence (m N a k : Int) (h : m ∣ N) :
    m ∣ (a+N*k)-a := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z*k, by rw [hz]; grind⟩

theorem enlarge_gap (N a b D : Int) (hn : 0 < N) :
    ∃ k : Int, D < (b+N*k)-a := by
  refine ⟨((D+a-b).natAbs : Int)+1, ?_⟩
  have h : 1 ≤ N := by omega
  have h2 : 0 ≤ ((D+a-b).natAbs : Int) := by omega
  have h3 : 0 ≤ (N-1)*(((D+a-b).natAbs : Int)+1) :=
    Int.mul_nonneg (by omega) (by omega)
  have h4 : D+a-b ≤ ((D+a-b).natAbs : Int) := by omega
  grind

-- The small finite rings needed in the minimum-exponent branch.
-- The inverse exponents are determined by the Euler group orders.
def smallP (j : Fin 4) : Int := ([2,3,5,7] : List Int)[j.val]!
def unitModulus (j : Fin 4) : Int := ([256,27,625,7] : List Int)[j.val]!
def inverseExponent (j : Fin 4) : Nat := ([35,5,91,5] : List Nat)[j.val]!
def modPow (a m : Int) : Nat → Int
  | 0 => 1 % m
  | n+1 => (a*modPow a m n)%m

theorem modPow_correct (a m : Int) (n : Nat) :
    modPow a m n = a^n % m := by
  induction n with
  | zero => simp [modPow]
  | succ n ih => rw [modPow, ih, Int.pow_succ, Int.mul_comm (a^n) a]
                 calc
                   _ = (a % m * ((a^n % m) % m)) % m := Int.mul_emod _ _ _
                   _ = (a % m * (a^n % m)) % m := by simp
                   _ = _ := (Int.mul_emod _ _ _).symm

-- The finite unit check certifies the inverse exponent on representatives.
theorem unitPowerCheck :
    ∀ j : Fin 4, ∀ w : Fin 625,
      (w.val : Int) < unitModulus j →
      (w.val : Int) % smallP j ≠ 0 →
      modPow (modPow (w.val : Int) (unitModulus j) (inverseExponent j))
        (unitModulus j) 11 = (w.val : Int) :=
  by decide +kernel

theorem smallModulusFacts : ∀ j : Fin 4,
      0 < unitModulus j ∧ unitModulus j ≤ 625 ∧ smallP j ∣ unitModulus j :=
  by decide +kernel

theorem anySignedUnit (j : Fin 4) (w : Int) (hw : w % smallP j ≠ 0) :
    ∃ u : Int, u^11 % unitModulus j = w % unitModulus j := by
  obtain ⟨hp,hb,hd⟩ := smallModulusFacts j
  let r := w % unitModulus j
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr1 : r < unitModulus j := Int.emod_lt_of_pos _ hp
  let k : Fin 625 := ⟨r.toNat, by omega⟩
  have hk : (k.val : Int) = r := by exact Int.toNat_of_nonneg hr0
  have hrp : r % smallP j ≠ 0 := by
    dsimp [r]
    rwa [Int.emod_emod_of_dvd w hd]
  have H := unitPowerCheck j k (by rw [hk]; exact hr1)
    (by rw [hk]; exact hrp)
  refine ⟨modPow r (unitModulus j) (inverseExponent j), ?_⟩
  rw [hk, modPow_correct] at H
  exact H

-- Forgetting the stronger center precision gives the standard inverse-
-- limit compatibility and the zero condition at every modulus p^(n+1).
theorem compatibleOrdinary (A : List Int) (C p s r : Int)
    (xs : Nat → Int) (h : CompatibleRoot A C p s r xs) :
    (∀ n, p^(n+1) ∣ xs (n+1)-xs n) ∧
    (∀ n, p^(n+1) ∣ F (xs n) A-C) := by
  refine ⟨?_,h.2.1⟩
  intro n
  obtain ⟨z,hz⟩ := h.2.2.1 n
  refine ⟨s*z, ?_⟩
  rw [hz, Int.pow_succ]
  grind

#print axioms compatibleOrdinary
#print axioms smallModulusFacts
#print axioms anySignedUnit
#print axioms modPow_correct
#print axioms unitPowerCheck
#print axioms crt_two
#print axioms keep_congruence
#print axioms enlarge_gap
#print axioms factor_dvd
#print axioms noIntegerRootOfGap
#print axioms scaleF
#print axioms scaleD
#print axioms allInputs
#print axioms allSeparations
#print axioms allLocalTowers
#print axioms strongLift
#print axioms disjoint_centers
#print axioms input_lifts
#print axioms rootApprox_zero
#print axioms rootApprox_next
#print axioms rootApprox_value
#print axioms rootApprox_center
#print axioms product_eq
#print axioms taylor
#print axioms derivative_shift
#print axioms step
#print axioms tower
end ITB1Bridge
