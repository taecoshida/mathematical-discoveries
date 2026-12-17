import Std

/-!
  Heights of integer kernels under Kronecker squaring.
  Independent derivation. Lean 4, standard library only.
  The product indices use pairs, i.e. no flattening convention is needed.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SquareHeight

abbrev Mat (m n : Nat) := Fin m → Fin n → Int
abbrev Vec (I : Type) := I → Int
abbrev Condition (I : Type) := Vec I → Prop
variable {I : Type} {m n H : Nat}

def Bdd (x : Vec I) (b : Nat) : Prop := ∀ i, (x i).natAbs ≤ b
def NZ (x : Vec I) : Prop := ∃ i, x i ≠ 0
def Attains (K : Condition I) (b : Nat) : Prop :=
  ∃ x, K x ∧ NZ x ∧ Bdd x b
def IsHeight (K : Condition I) (b : Nat) : Prop :=
  Attains K b ∧ ∀ d, Attains K d → b ≤ d

theorem least_of_attains {K : Condition I} {b : Nat} (p : Attains K b) :
    ∃ d, IsHeight K d ∧ d ≤ b := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases h : ∃ c, c < b ∧ Attains K c
    · obtain ⟨c, hc, pc⟩ := h
      obtain ⟨d, hd, le⟩ := ih c hc pc
      exact ⟨d, hd, by omega⟩
    · refine ⟨b, ⟨p, ?_⟩, Nat.le_refl _⟩
      intro d pd
      apply Classical.byContradiction; intro h'
      exact h ⟨d, by omega, pd⟩

theorem height_unique {K : Condition I} {b d : Nat}
    (p : IsHeight K b) (q : IsHeight K d) : b = d :=
  Nat.le_antisymm (p.2 _ q.1) (q.2 _ p.1)

theorem height_positive {K : Condition I} {b : Nat} (p : IsHeight K b) :
    0 < b := by
  obtain ⟨x, _, ⟨i, hi⟩, hx⟩ := p.1
  specialize hx i
  omega

def sumOn (L : List I) (f : I → Int) := (L.map f).sum
def fs {n : Nat} (f : Fin n → Int) := sumOn (List.finRange n) f

theorem s_sub (f g : Fin n → Int) :
    fs (fun i => f i - g i) = fs f - fs g := by
  unfold fs sumOn
  induction List.finRange n with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem s_scale (f : Fin n → Int) (c : Int) :
    fs (fun i => c * f i) = c * fs f := by
  unfold fs sumOn
  induction List.finRange n with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

theorem sum_zero_aux (L : List I) (f : I → Int) (h : ∀ i ∈ L, f i = 0) :
    sumOn L f = 0 := by
  induction L with
  | nil => simp [sumOn]
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (by intro i hi; exact h i (by simp [hi]))
    simpa [sumOn, ha] using hl

theorem s_zero (f : Fin n → Int) (h : ∀ i, f i = 0) : fs f = 0 :=
  sum_zero_aux _ _ (fun i _ => h i)

def act (A : Mat m n) (x : Vec (Fin n)) (r : Fin m) : Int :=
  fs (fun i => A r i * x i)

def ker (A : Mat m n) : Condition (Fin n) := fun x => ∀ r, act A x r = 0

theorem has_height (A : Mat m n) (h : ∃ x, ker A x ∧ NZ x) :
    ∃ d, IsHeight (ker A) d := by
  obtain ⟨x,hx,nx⟩ := h
  have b : ∀ L : List (Fin n), ∃ d : Nat, ∀ i ∈ L, (x i).natAbs ≤ d := by
    intro L
    induction L with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨d, hd⟩ := ih
      refine ⟨max (x a).natAbs d, ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · omega
      · have := hd i hi
        omega
  obtain ⟨d, hd⟩ := b (List.finRange n)
  obtain ⟨e, he, _⟩ := least_of_attains (K := ker A) (b := d)
    ⟨x, hx, nx, fun i => hd i (List.mem_finRange i)⟩
  exact ⟨e, he⟩

def kron (A : Mat m n) (r : Fin m × Fin m) (p : Fin n × Fin n) : Int :=
  A r.1 p.1 * A r.2 p.2

def sqKer (A : Mat m n) : Condition (Fin n × Fin n) := fun X =>
  ∀ r : Fin m × Fin m, fs (fun i => fs (fun j => kron A r (i,j) * X (i,j))) = 0

theorem sq_iff (A : Mat m n) (X : Vec (Fin n × Fin n)) :
    sqKer A X ↔ ∀ r s, act A (fun i => act A (fun j => X (i,j)) s) r = 0 := by
  have he : ∀ r s, fs (fun i => fs (fun j => kron A (r,s) (i,j) * X (i,j))) =
      act A (fun i => act A (fun j => X (i,j)) s) r := by
    intro r s
    simp only [kron, act, Int.mul_assoc, s_scale]
  constructor
  · intro h r s
    rw [← he]
    exact h (r,s)
  · intro h p
    obtain ⟨r,s⟩ := p
    rw [he]
    exact h r s

theorem act_comb (A : Mat m n) (x y : Vec (Fin n)) (a b : Int) (r : Fin m) :
    act A (fun i => a * x i - b * y i) r = a * act A x r - b * act A y r := by
  unfold act
  have he : (fun i => A r i * (a * x i - b * y i)) =
      (fun i => a * (A r i * x i) - b * (A r i * y i)) := by
    funext i
    grind
  rw [he, s_sub, s_scale, s_scale]

theorem act_scale (A : Mat m n) (x : Vec (Fin n)) (a : Int) (r : Fin m) :
    act A (fun i => a * x i) r = a * act A x r := by
  simpa using act_comb A x x a 0 r

def wedge (u v : Vec I) : Vec (I × I) :=
  fun p => u p.1 * v p.2 - v p.1 * u p.2

theorem wedge_mem {A : Mat m n} {u : Vec (Fin n)} (hu : ker A u)
    (v : Vec (Fin n)) : sqKer A (wedge u v) := by
  rw [sq_iff]
  intro r s
  have he : (fun i => act A (fun j => wedge u v (i,j)) s) =
      (fun i => act A v s * u i) := by
    funext i
    unfold wedge
    rw [act_comb A v u (u i) (v i) s, hu s]
    simp [Int.mul_comm]
  rw [he, act_scale, hu r, Int.mul_zero]

def half (x : Int) : Int := if x < 0 then -((-x)/2) else x/2
theorem half_abs (x : Int) : (half x).natAbs = x.natAbs / 2 := by
  unfold half
  split <;> omega

theorem half_neg (x : Int) : half (-x) = -half x := by
  unfold half
  split <;> split <;> omega

theorem det_nonneg_inputs (x y : Int) (px : 0 ≤ x) (py : 0 ≤ y)
    (hx : x.natAbs ≤ H) (hy : y.natAbs ≤ H) :
    (x * half y - half x * y).natAbs ≤ H / 2 := by
  have ex : x = 2 * half x ∨ x = 2 * half x + 1 := by
    unfold half; split <;> omega
  have ey : y = 2 * half y ∨ y = 2 * half y + 1 := by
    unfold half; split <;> omega
  have hb : -(H:Int) ≤ 2*(x * half y - half x * y) ∧
      2*(x * half y - half x * y) ≤ (H:Int) := by
    rcases ex with ex | ex <;> rcases ey with ey | ey
    · have : 2*(x * half y - half x * y) = 0 := by grind
      omega
    · have : 2*(x * half y - half x * y) = -x := by grind
      omega
    · have : 2*(x * half y - half x * y) = y := by grind
      omega
    · have : 2*(x * half y - half x * y) = y - x := by grind
      omega
  omega

theorem det_bound (x y : Int) (hx : x.natAbs ≤ H) (hy : y.natAbs ≤ H) :
    (x * half y - half x * y).natAbs ≤ H / 2 := by
  by_cases px : 0 ≤ x
  · by_cases py : 0 ≤ y
    · exact det_nonneg_inputs x y px py hx hy
    · have h := det_nonneg_inputs x (-y) px (by omega) hx (by simpa using hy)
      rw [half_neg, Int.mul_neg, Int.mul_neg, show ∀ a b : Int, -a - -b = -(a-b) from by intros; omega, Int.natAbs_neg] at h
      exact h
  · by_cases py : 0 ≤ y
    · have h := det_nonneg_inputs (-x) y (by omega) py (by simpa using hx) hy
      rw [half_neg, Int.neg_mul, Int.neg_mul, show ∀ a b : Int, -a - -b = -(a-b) from by intros; omega, Int.natAbs_neg] at h
      exact h
    · have h := det_nonneg_inputs (-x) (-y) (by omega) (by omega)
        (H := H) (by simpa using hx) (by simpa using hy)
      simpa only [half_neg, Int.neg_mul_neg] using h

theorem small_witness (A : Mat m n) (ha : IsHeight (ker A) H) (h2 : 2 ≤ H) :
    Attains (sqKer A) (H/2) := by
  obtain ⟨u, hu, nu, bu⟩ := ha.1
  let v := fun i => half (u i)
  have bv : Bdd v (H/2) := by
    intro i
    dsimp [v]
    rw [half_abs]
    have := bu i
    omega
  have nv : NZ v := by
    apply Classical.byContradiction; intro hf
    have b1 : Bdd u 1 := by
      intro i
      have hz : v i = 0 := Classical.byContradiction (fun h => hf ⟨i,h⟩)
      have he := half_abs (u i)
      dsimp [v] at hz
      omega
    have := ha.2 1 ⟨u,hu,nu,b1⟩
    omega
  refine ⟨wedge u v, wedge_mem hu v, ?_, fun p => det_bound _ _ (bu p.1) (bu p.2)⟩
  apply Classical.byContradiction; intro hf
  obtain ⟨i, hi⟩ := nu
  have he : (fun j => u i * v j) = (fun j => v i * u j) := by
    funext j
    have hz : wedge u v (i,j) = 0 := Classical.byContradiction (fun h => hf ⟨(i,j),h⟩)
    exact Int.sub_eq_zero.mp hz
  have hv : ker A v := by
    intro r
    have ep := congrArg (fun w => act A w r) he
    change act A (fun j => u i * v j) r = act A (fun j => v i * u j) r at ep
    rw [act_scale, act_scale, hu r, Int.mul_zero] at ep
    exact (Int.mul_eq_zero.mp ep).resolve_left hi
  have := ha.2 (H/2) ⟨v,hv,nv,bv⟩
  omega

theorem theorem_A (A : Mat m n) (ha : IsHeight (ker A) H) (h2 : 2 ≤ H) :
    ∃ d, IsHeight (sqKer A) d ∧ d ≤ H/2 :=
  least_of_attains (small_witness A ha h2)


end SquareHeight
namespace SquareHeight
variable {m n H i : Nat}

def delta (a j : Fin n) : Int := if a = j then 1 else 0

theorem delta_sum (a : Fin n) (x : Vec (Fin n)) (L : List (Fin n))
    (nodup : L.Nodup) (mem : a ∈ L) :
    sumOn L (fun i => delta a i * x i) = x a := by
  induction L with
  | nil => simp at mem
  | cons b l ih =>
    obtain ⟨nb, nd⟩ := List.nodup_cons.mp nodup
    change (List.map _ (b :: l)).sum = x a
    rw [List.map_cons, List.sum_cons]
    by_cases he : a = b
    · subst b
      have hz : sumOn l (fun i => delta a i * x i) = 0 := by
        apply sum_zero_aux
        intro i hi
        have hne : a ≠ i := by intro e; subst i; exact nb hi
        simp [delta,hne]
      unfold sumOn at hz
      rw [hz]
      simp [delta]
    · have ma : a ∈ l := (List.mem_cons.mp mem).resolve_left he
      have hh := ih nd ma
      unfold sumOn at hh
      rw [hh]
      simp [delta, he]

def pair (a b : Fin n) : Vec (Fin n) := fun j => delta a j + delta b j
def triple (a b c : Fin n) : Vec (Fin n) := fun j => pair a b j + delta c j

theorem dot_delta (a : Fin n) (x : Vec (Fin n)) :
    fs (fun i => delta a i * x i) = x a :=
  delta_sum a x _ (List.nodup_finRange _) (List.mem_finRange a)

theorem s_add (f g : Fin n → Int) :
    fs (fun i => f i + g i) = fs f + fs g := by
  unfold fs sumOn
  induction List.finRange n with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem dot_pair (a b : Fin n) (x : Vec (Fin n)) :
    fs (fun i => pair a b i * x i) = x a + x b := by
  simp only [pair, Int.add_mul, s_add, dot_delta]

theorem dot_triple (a b c : Fin n) (x : Vec (Fin n)) :
    fs (fun i => triple a b c i * x i) = x a + x b + x c := by
  simp only [triple, Int.add_mul, s_add, dot_delta, dot_pair]

theorem binary_pair (a b j : Fin n) (h : a ≠ b) :
    pair a b j = 0 ∨ pair a b j = 1 := by
  unfold pair delta
  split <;> split <;> grind

theorem binary_triple (a b c j : Fin n) (h : a ≠ b) (g : a ≠ c) (f : b ≠ c) :
    triple a b c j = 0 ∨ triple a b c j = 1 := by
  unfold triple pair delta
  split <;> split <;> split <;> grind

-- The three groups of columns are P₁ … P_H, Q₁ … Q_H, and Z.
-- P and Q outside their indicated range are never used in a defining row.
abbrev Col (H : Nat) := Fin (2*H+1)
abbrev slot (H k : Nat) : Col H := ⟨min k (2*H), by omega⟩
abbrev P (H i : Nat) : Col H := slot H (i-1)
abbrev Q (H i : Nat) : Col H := slot H (H+i-1)
abbrev Z (H : Nat) : Col H := slot H (2*H)
def firstRow (H i : Nat) := pair (P H i) (Q H i)
def secondRow (H i : Nat) :=
  if 1 < i then triple (Z H) (Q H i) (P H (i-1)) else pair (Z H) (Q H i)
def family (H : Nat) : Mat (2*H) (2*H+1) := fun r =>
  if r.val < H then firstRow H (r.val+1) else secondRow H (r.val+1-H)
def gen (H : Nat) : Vec (Col H) := fun j =>
  if j.val < H then (j.val:Int) + 1
  else if j.val < 2*H then -((j.val:Int)+1-(H:Int)) else 1
def Binary (A : Mat m n) : Prop := ∀ r i, A r i = 0 ∨ A r i = 1

theorem family_binary (H : Nat) : Binary (family H) := by
  intro r j
  unfold family
  split
  · apply binary_pair
    simp only [P,Q,slot, ne_eq, Fin.mk.injEq]
    omega
  · unfold secondRow
    split
    · apply binary_triple <;> simp only [Z,Q,P,slot, ne_eq, Fin.mk.injEq] <;> omega
    · apply binary_pair
      simp only [Z,Q,slot, ne_eq, Fin.mk.injEq]
      omega

theorem gen_P (h1 : 1 ≤ i) (hH : i ≤ H) : gen H (P H i) = (i:Int) := by
  simp only [gen]
  rw [ite_eq_left (show min (i-1) (2*H) < H by omega)]
  omega

theorem gen_Q (h1 : 1 ≤ i) (hH : i ≤ H) : gen H (Q H i) = -(i:Int) := by
  simp only [gen]
  rw [ite_eq_right (show ¬ min (H+i-1) (2*H) < H by omega),
      ite_eq_left (show min (H+i-1) (2*H) < 2*H by omega)]
  omega

theorem gen_Z (H : Nat) : gen H (Z H) = 1 := by
  simp only [gen]
  rw [ite_eq_right (show ¬ min (2*H) (2*H) < H by omega),
      ite_eq_right (show ¬ min (2*H) (2*H) < 2*H by omega)]

theorem gen_bound (hH : 1 ≤ H) : Bdd (gen H) H := by
  intro j
  unfold gen
  split
  · omega
  · split <;> omega

theorem cols_cover (j : Col H) :
    (∃ i, 1 ≤ i ∧ i ≤ H ∧ j = P H i) ∨
    (∃ i, 1 ≤ i ∧ i ≤ H ∧ j = Q H i) ∨ j = Z H := by
  by_cases a : j.val < H
  · left
    refine ⟨j.val+1, by omega, by omega, ?_⟩
    apply Fin.ext
    simp only []; omega
  by_cases b : j.val < 2*H
  · right; left
    refine ⟨j.val+1-H, by omega, by omega, ?_⟩
    apply Fin.ext
    simp only []; omega
  right; right; apply Fin.ext; simp only []; omega

theorem family_mem : ker (family H) (gen H) := by
  intro r
  unfold act family
  by_cases a : r.val < H
  · simp only [ite_eq_left a,firstRow,dot_pair]
    rw [gen_P (by omega) (by omega),gen_Q (by omega) (by omega)]
    omega
  · simp only [ite_eq_right a,secondRow]
    split
    · rw [dot_triple,gen_Z,gen_Q (by omega) (by omega),gen_P (by omega) (by omega)]
      omega
    · rw [dot_pair,gen_Z,gen_Q (by omega) (by omega)]
      omega

theorem pair_eq {x : Vec (Col H)} (hx : ker (family H) x)
    (h1 : 1 ≤ i) (hh : i ≤ H) : x (P H i) + x (Q H i) = 0 := by
  have hr := hx ⟨i-1,by omega⟩
  have hr' : i-1 < H := by omega
  simpa only [act, family, ite_eq_left hr', Nat.sub_add_cancel h1, firstRow,dot_pair] using hr

theorem next_eq {x : Vec (Col H)} (hx : ker (family H) x)
    (h1 : 1 ≤ i) (hh : i ≤ H) :
    x (P H i) = x (Z H) + (if 1 < i then x (P H (i-1)) else 0) := by
  have hr := hx ⟨H+i-1,by omega⟩
  have hr' : ¬ H+i-1 < H := by omega
  have hi : H+i-1+1-H = i := by omega
  have hp := pair_eq hx h1 hh
  simp only [act,family,ite_eq_right hr',hi, secondRow] at hr
  by_cases b : 1 < i
  · simp only [ite_eq_left b,dot_triple] at hr
    rw [ite_eq_left b]
    omega
  · simp only [ite_eq_right b,dot_pair] at hr
    rw [ite_eq_right b]
    omega

theorem p_eq {x : Vec (Col H)} (hx : ker (family H) x)
    (h1 : 1 ≤ i) (hh : i ≤ H) : x (P H i) = (i:Int) * x (Z H) := by
  induction i with
  | zero => omega
  | succ j ih =>
    rw [next_eq hx h1 hh]
    by_cases a : 1 < j+1
    · rw [ite_eq_left a, Nat.add_sub_cancel, ih (by omega) (by omega)]
      simp only [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.add_comm]
    · rw [ite_eq_right a]
      have h : j = 0 := by omega
      subst j
      simp

def Generated (A : Mat m n) (u : Vec (Fin n)) (z : Fin n) : Prop :=
  ∀ x, ker A x → ∀ j, x j = u j * x z

theorem family_generated : Generated (family H) (gen H) (Z H) := by
  intro x hx j
  rcases cols_cover j with ⟨i,h1,hh,rfl⟩ | ⟨i,h1,hh,rfl⟩ | rfl
  · rw [gen_P h1 hh]
    exact p_eq hx h1 hh
  · rw [gen_Q h1 hh,Int.neg_mul]
    have := pair_eq hx h1 hh
    have := p_eq hx h1 hh
    omega
  · rw [gen_Z,Int.one_mul]

theorem family_height (h1 : 1 ≤ H) : IsHeight (ker (family H)) H := by
  refine ⟨⟨gen H, family_mem, ⟨Z H, by rw [gen_Z]; decide⟩, gen_bound h1⟩, ?_⟩
  rintro d ⟨x,hx,⟨j, hj⟩,hb⟩
  have hz : x (Z H) ≠ 0 := by
    intro hz
    rw [family_generated x hx j, hz, Int.mul_zero] at hj
    exact hj rfl
  have hh := hb (P H H)
  rw [p_eq hx h1 (Nat.le_refl H),Int.natAbs_mul,Int.natAbs_natCast] at hh
  have he := Nat.mul_le_mul_left H (show 1 ≤ (x (Z H)).natAbs by omega)
  omega


end SquareHeight
namespace SquareHeight
variable {I : Type} {m n H d : Nat}

/-- Integral decomposition, with no field or saturation assumption. -/
theorem decompose {A : Mat m n} {u : Vec (Fin n)} {z : Fin n}
    (hg : Generated A u z) {X : Vec (Fin n × Fin n)} (hx : sqKer A X) :
    ∃ a b : Vec (Fin n), ∀ i j, X (i,j) = u i * a j + b i * u j := by
  have hr (s : Fin m) : ker A (fun i => act A (fun j => X (i,j)) s) :=
    fun r => (sq_iff A X).mp hx r s
  let a := fun j => X (z,j)
  let w := fun i j => 1 * X (i,j) - u i * a j
  have hw (i : Fin n) : ker A (w i) := by
    intro s
    unfold w
    rw [act_comb A (fun j => X (i,j)) a 1 (u i) s, Int.one_mul]
    exact Int.sub_eq_zero.mpr (hg _ (hr s) i)
  refine ⟨a, fun i => w i z, ?_⟩
  intro i j
  have eq := hg _ (hw i) j
  change 1 * X (i,j) - u i * a j = u j * w i z at eq
  rw [Int.one_mul] at eq
  change X (i,j) = u i * a j + w i z * u j
  rw [Int.mul_comm (w i z)]
  omega

theorem short_multiple {x y : Int} (h : (x*y).natAbs < x.natAbs) : y = 0 := by
  by_cases hz : y = 0
  · exact hz
  · rw [Int.natAbs_mul] at h
    have := Nat.mul_le_mul_left x.natAbs (show 1 ≤ y.natAbs by omega)
    omega

theorem small_skew {A : Mat m n} {u : Vec (Fin n)} {z p : Fin n}
    (hg : Generated A u z) (hp : u p = (H:Int))
    {X : Vec (Fin n × Fin n)} (hx : sqKer A X) (hb : Bdd X d) (hd : 2*d < H) :
    ∃ a, X = wedge u a := by
  obtain ⟨a,b,he⟩ := decompose hg hx
  have ep : a p + b p = 0 := by
    apply short_multiple (x := (H:Int))
    have b0 := hb (p,p)
    have hp0 : X (p,p) = (H:Int)*(a p + b p) := by
      rw [he, hp, Int.mul_add, Int.mul_comm (b p)]
    rw [← hp0,Int.natAbs_natCast]
    omega
  have ei (i) : a i + b i = 0 := by
    apply short_multiple (x := (H:Int))
    have hsum : X (p,i) + X (i,p) = (H:Int)*(a i + b i) := by
      rw [he, he, hp]
      have hp' : b p = -a p := by omega
      rw [hp']
      grind
    rw [← hsum, Int.natAbs_natCast]
    have := hb (p,i)
    have := hb (i,p)
    omega
  refine ⟨a, ?_⟩
  funext x
  obtain ⟨i,j⟩ := x
  have hn : b i = -a i := by have := ei i; omega
  change X (i,j) = u i * a j - a i * u j
  rw [he,hn,Int.neg_mul]
  omega

/-- Replacing a by a - c·u does not change its minors with u.
    Normalise the entries at heights H and H-1 to be equal. -/
theorem normalize {u a : Vec I} {p q : I} (hp : u p = (H:Int))
    (hq : u q = (H:Int)-1) :
    ∃ v : Vec I, wedge u a = wedge u v ∧ v p = v q := by
  let c := a p - a q
  refine ⟨fun i => a i - c * u i, ?_, ?_⟩
  · funext x
    obtain ⟨i,j⟩ := x
    simp only [wedge]
    grind
  · simp only [hp, hq]
    unfold c
    grind

theorem sum_le_prod_succ {k t : Nat} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    k + t ≤ k*t+1 := by
  have := Nat.mul_le_mul_left (k-1) ht
  rw [Nat.mul_one, Nat.sub_mul, Nat.one_mul] at this
  have := Nat.mul_le_mul_right t hk
  omega

theorem minor_top {u v : Vec I} {p j : I} {k : Nat}
    (hp : u p = (H:Int)) (hj : u j = (H:Int) - (k:Int))
    (hj' : v j = v p) (hb : Bdd (wedge u v) d) : k * (v p).natAbs ≤ d := by
  have h := hb (p,j)
  have eq : wedge u v (p,j) = (k:Int) * v p := by
    simp only [wedge,hp,hj,hj']
    grind
  rw [eq, Int.natAbs_mul, Int.natAbs_natCast] at h
  exact h

theorem propagate {u v : Vec I} {p j j' : I} {k : Nat}
    (hp : u p = (H:Int)) (hj : u j = (H:Int) - (k:Int))
    (hj' : u j' = (H:Int) - (k:Int) - 1)
    (hk : 1 ≤ k) (hv : v j = v p) (ht : v p ≠ 0)
    (hb : Bdd (wedge u v) d) (hd : d < H/2) : v j' = v p := by
  have btop := minor_top hp hj hv hb
  have le := sum_le_prod_succ hk (show 1 ≤ (v p).natAbs by omega)
  have bnext := hb (j,j')
  have eq : wedge u v (j,j') = ((H:Int)-(k:Int)) * (v j' - v p) + v p := by
    simp only [wedge,hj,hj',hv]
    grind
  rw [eq] at bnext
  have hz : v j' - v p = 0 := by
    apply short_multiple (x := (H:Int) - (k:Int))
    omega
  omega

/-- Only the top block of consecutive entries is required. -/
theorem block_rigidity {u a : Vec I} (J : Nat → I)
    (hu : ∀ k, k ≤ H/2 → u (J k) = (H:Int) - (k:Int))
    (hb : Bdd (wedge u a) d) (hd : d < H/2) :
    ∀ x, wedge u a x = 0 := by
  have hp : u (J 0) = (H:Int) := by simpa using hu 0 (by omega)
  have hq : u (J 1) = (H:Int)-1 := by simpa using hu 1 (by omega)
  obtain ⟨v, he, hv⟩ := normalize (a := a) hp hq
  rw [he] at hb ⊢
  have hz : v (J 0) = 0 := by
    apply Classical.byContradiction
    intro ht
    have chain (k : Nat) (hk : k ≤ H/2) : v (J k) = v (J 0) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst k; exact hv.symm
        · have hu' : u (J (k+1)) = (H:Int) - (k:Int) - 1 := by
            rw [hu _ hk]; omega
          exact propagate hp (hu k (by omega)) hu' (by omega) (ih (by omega)) ht hb hd
    have b := minor_top hp (hu (H/2) (Nat.le_refl _)) (chain _ (Nat.le_refl _)) hb
    have := Nat.mul_le_mul_left (H/2) (show 1 ≤ (v (J 0)).natAbs by omega)
    omega
  have allzero (i : I) : v i = 0 := by
    apply short_multiple (x := (H:Int))
    have b := hb (J 0,i)
    simp only [wedge,hp,hz,Int.zero_mul,Int.sub_zero] at b
    rw [Int.natAbs_natCast]
    omega
  intro x
  simp [wedge, allzero]

theorem sharp_lower {A : Mat m n} {u : Vec (Fin n)} {z : Fin n}
    (hg : Generated A u z) (J : Nat → Fin n)
    (hu : ∀ k, k ≤ H/2 → u (J k) = (H:Int) - (k:Int))
    (hx : Attains (sqKer A) d) : H/2 ≤ d := by
  apply Classical.byContradiction
  intro h
  obtain ⟨X, hx, ⟨x,hx0⟩, hb⟩ := hx
  have hp : u (J 0) = (H:Int) := by simpa using hu 0 (by omega)
  obtain ⟨a,rfl⟩ := small_skew hg hp hx hb (by omega)
  exact hx0 (block_rigidity J hu hb (by omega) x)

theorem sharp_equality {A : Mat m n} {u : Vec (Fin n)} {z : Fin n}
    (hg : Generated A u z) (J : Nat → Fin n)
    (hu : ∀ k, k ≤ H/2 → u (J k) = (H:Int) - (k:Int))
    (hA : IsHeight (ker A) H) (h2 : 2 ≤ H) :
    IsHeight (sqKer A) (H/2) :=
  ⟨small_witness A hA h2, fun _ hx => sharp_lower hg J hu hx⟩

theorem family_sq_height (h2 : 2 ≤ H) :
    IsHeight (sqKer (family H)) (H/2) := by
  refine sharp_equality family_generated (fun k => P H (H-k)) ?_
    (family_height (by omega)) h2
  intro k hk
  rw [gen_P (by omega) (by omega)]
  omega

theorem theorem_B (H : Nat) (h2 : 2 ≤ H) :
    ∃ A : Mat (2*H) (2*H+1), Binary A ∧ IsHeight (ker A) H ∧
      IsHeight (sqKer A) (H/2) :=
  ⟨family H, family_binary H, family_height (by omega), family_sq_height h2⟩


end SquareHeight
namespace SquareHeight
variable {I : Type} {m n H d : Nat}

/-- The value on empty feasible sets is a convention only and is not used
    in any theorem about a matrix with a nontrivial kernel. -/
noncomputable def height (K : Condition I) : Nat := by
  classical
  exact if h : ∃ b, IsHeight K b then Classical.choose h else 0

theorem value {K : Condition I} (p : IsHeight K H) : height K = H := by
  have h : ∃ b, IsHeight K b := ⟨H,p⟩
  unfold height
  rw [dite_eq_left h]
  exact height_unique (Classical.choose_spec h) p

theorem main_A (A : Mat m n) (hne : ∃ x, ker A x ∧ NZ x)
    (h2 : 2 ≤ height (ker A)) :
    IsHeight (sqKer A) (height (sqKer A)) ∧
    height (sqKer A) ≤ height (ker A) / 2 := by
  obtain ⟨H, ha⟩ := has_height A hne
  rw [value ha] at h2 ⊢
  obtain ⟨b,hb,le⟩ := theorem_A A ha h2
  rw [value hb]
  exact ⟨hb,le⟩

theorem main_B (H : Nat) (h2 : 2 ≤ H) :
    ∃ A : Mat (2*H) (2*H+1), Binary A ∧
      height (ker A) = H ∧ height (sqKer A) = H / 2 := by
  obtain ⟨A,b,ha,hb⟩ := theorem_B H h2
  exact ⟨A,b,value ha,value hb⟩

theorem boundary_one (A : Mat m n) (ha : IsHeight (ker A) 1) :
    IsHeight (sqKer A) 1 := by
  obtain ⟨x,hx,⟨i,hi⟩,hb⟩ := ha.1
  let X : Vec (Fin n × Fin n) := fun p => x p.1 * x p.2
  have hm : sqKer A X := by
    rw [sq_iff]
    intro r s
    apply s_zero
    intro k
    change A r k * act A (fun j => x k * x j) s = 0
    rw [act_scale, hx s, Int.mul_zero, Int.mul_zero]
  have bX : Bdd X 1 := by
    intro p
    dsimp [X]
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (hb p.1) (hb p.2)
  refine ⟨⟨X,hm,⟨(i,i), ?_⟩,bX⟩,?_⟩
  · exact fun eq => (Int.mul_eq_zero.mp eq).elim hi hi
  · rintro b ⟨v,_,⟨j,hj⟩,bv⟩
    have := bv j
    omega

/-- The box is the alphabet {0,...,d}. The product matrix uses the same
    definition of injectivity with paired input and output indices. -/
def Detects (A : Mat m n) (d : Nat) : Prop :=
  ∀ x y : Vec (Fin n), (∀ i, 0 ≤ x i ∧ x i ≤ (d:Int)) →
    (∀ i, 0 ≤ y i ∧ y i ≤ (d:Int)) → act A x = act A y → x = y

theorem act_diff (A : Mat m n) (x y : Vec (Fin n)) (r : Fin m) :
    act A (fun i => x i - y i) r = act A x r - act A y r := by
  simpa using act_comb A x y 1 1 r

theorem detects_iff (A : Mat m n) (ha : IsHeight (ker A) H) (d : Nat) :
    Detects A d ↔ d < H := by
  constructor
  · intro det
    apply Classical.byContradiction
    intro h
    obtain ⟨v,hv,⟨i,hi⟩,bv⟩ := ha.1
    let x := fun j => max (v j) 0
    let y := fun j => max (-(v j)) 0
    have he : (fun j => x j - y j) = v := by
      funext j
      dsimp [x,y]
      omega
    have hac : act A x = act A y := by
      funext r
      have h' := act_diff A x y r
      rw [he,hv r] at h'
      omega
    have hxy := det x y (by intro j; have := bv j; dsimp [x]; omega)
      (by intro j; have := bv j; dsimp [y]; omega) hac
    have eq := congrFun he i
    rw [hxy] at eq
    omega
  · intro hd x y bx by' eq
    apply Classical.byContradiction
    intro ne
    have nz : NZ (fun j => x j - y j) := by
      apply Classical.byContradiction
      intro h
      apply ne
      funext i
      exact Int.sub_eq_zero.mp (Classical.byContradiction (fun h' => h ⟨i,h'⟩))
    have k : ker A (fun j => x j - y j) := by
      intro r
      rw [act_diff, eq, Int.sub_self]
    have b : Bdd (fun j => x j - y j) d := by
      intro j
      have := bx j
      have := by' j
      change (x j - y j).natAbs ≤ d
      omega
    have := ha.2 d ⟨_,k,nz,b⟩
    omega


end SquareHeight
open SquareHeight

set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
#check main_A
#check main_B
#check theorem_A
#check theorem_B
#check sharp_equality
#check boundary_one
#check detects_iff
#print axioms main_A
#print axioms main_B
#print axioms theorem_A
#print axioms theorem_B
#print axioms sharp_equality
#print axioms family_binary
#print axioms family_height
#print axioms family_sq_height
#print axioms boundary_one
#print axioms detects_iff

