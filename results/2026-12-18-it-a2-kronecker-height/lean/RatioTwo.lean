import Mixed

/-!
  Improved universal upper bounds when the second height is twice the first.
  All statements here concern the actual integer matrix-product kernel.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace SquareHeight.Mixed.RatioTwo

open SquareHeight SquareHeight.Mixed
variable {m n p q H J : Nat}

def roundedCross (f g : Int → Int) (u : Vec (Fin n)) (v : Vec (Fin q)) :
    Vec (Fin n × Fin q) :=
  fun c => u c.1 * g (v c.2) - f (u c.1) * v c.2

theorem rounded_mem {A : Mat m n} {B : Mat p q}
    {u : Vec (Fin n)} {v : Vec (Fin q)}
    (hu : ker A u) (hv : ker B v) (f g : Int → Int) :
    mixKer A B (roundedCross f g u v) := by
  rw [mix_iff]
  intro r s
  have he : (fun i => act B (fun j => roundedCross f g u v (i,j)) s) =
      (fun i => act B (fun j => g (v j)) s * u i) := by
    funext i
    unfold roundedCross
    rw [act_comb B (fun j => g (v j)) v (u i) (f (u i)) s,hv s]
    simp [Int.mul_comm]
  rw [he,act_scale,hu r,Int.mul_zero]

theorem rounded_witness (A : Mat m n) (B : Mat p q)
    (ha : IsHeight (ker A) H) (hb : IsHeight (ker B) J)
    (f g : Int → Int) (c d : Nat) (hc : c < J)
    (gzero : ∀ x, g x = 0 → x.natAbs ≤ c)
    (gbound : ∀ x, x.natAbs ≤ J → (g x).natAbs ≤ c)
    (entry_bound : ∀ x y : Int, x.natAbs ≤ H → y.natAbs ≤ J →
      (x * g y - f x * y).natAbs ≤ d) :
    Attains (mixKer A B) d := by
  obtain ⟨u,hu,nu,bu⟩ := ha.1
  obtain ⟨v,hv,nv,bv⟩ := hb.1
  let w := fun j => g (v j)
  have bw : Bdd w c := fun j => gbound _ (bv j)
  have nw : NZ w := by
    apply Classical.byContradiction
    intro hf
    have bc : Bdd v c := by
      intro j
      exact gzero _ (Classical.byContradiction (fun h => hf ⟨j,h⟩))
    have := hb.2 c ⟨v,hv,nv,bc⟩
    omega
  refine ⟨roundedCross f g u v,rounded_mem hu hv f g,?_,?_⟩
  · apply Classical.byContradiction
    intro hf
    obtain ⟨i,hi⟩ := nu
    have he : (fun j => u i * w j) = (fun j => f (u i) * v j) := by
      funext j
      have hz : roundedCross f g u v (i,j) = 0 :=
        Classical.byContradiction (fun h => hf ⟨(i,j),h⟩)
      exact Int.sub_eq_zero.mp hz
    have hw : ker B w := by
      intro r
      have ep := congrArg (fun z => act B z r) he
      change act B (fun j => u i * w j) r =
        act B (fun j => f (u i) * v j) r at ep
      rw [act_scale,act_scale,hv r,Int.mul_zero] at ep
      exact (Int.mul_eq_zero.mp ep).resolve_left hi
    have := hb.2 c ⟨w,hw,nw,bw⟩
    omega
  · intro ij
    exact entry_bound _ _ (bu ij.1) (bv ij.2)

def prevHalf (x : Int) : Int :=
  if x < 0 then -((-x-1)/2) else if x = 0 then 0 else (x-1)/2

theorem prevHalf_neg (x : Int) : prevHalf (-x) = -prevHalf x := by
  by_cases hp : 0 < x
  · have hn : -x < 0 := by omega
    have hnn : ¬ x < 0 := by omega
    have hz : x ≠ 0 := by omega
    simp only [prevHalf, ite_eq_left hn, ite_eq_right hnn, ite_eq_right hz, Int.neg_neg]
  · by_cases hz : x = 0
    · simp [hz, prevHalf]
    · have hn : x < 0 := by omega
      have hnn : ¬ -x < 0 := by omega
      have hnz : -x ≠ 0 := by omega
      simp only [prevHalf, ite_eq_left hn, ite_eq_right hnn, ite_eq_right hnz, Int.neg_neg]

theorem prevHalf_small (x : Int) (hH : 2 ≤ H) (hx : x.natAbs ≤ 2*H) :
    (prevHalf x).natAbs ≤ H := by
  by_cases hn : x < 0
  · simp only [prevHalf, ite_eq_left hn, Int.natAbs_neg]
    omega
  · by_cases hz : x = 0
    · subst x
      simp [prevHalf]
    · simp only [prevHalf, ite_eq_right hn, ite_eq_right hz]
      omega

theorem prevHalf_zero_small (x : Int) (hH : 2 ≤ H) (hx : prevHalf x = 0) :
    x.natAbs ≤ H := by
  by_cases hn : x < 0
  · simp only [prevHalf, ite_eq_left hn] at hx
    have hz : (-x-1)/2 = 0 := by omega
    omega
  · by_cases hz : x = 0
    · omega
    · simp only [prevHalf, ite_eq_right hn, ite_eq_right hz] at hx
      omega

theorem odd_det_nonneg (x y : Int) (px : 0 ≤ x) (py : 0 ≤ y)
    (hx : x.natAbs ≤ H) (hy : y.natAbs ≤ 2*H) (hod : H % 2 = 1) :
    (x * prevHalf y - half x * y).natAbs ≤ H-1 := by
  by_cases zx : x = 0
  · subst x
    simp [half]
  by_cases zy : y = 0
  · subst y
    simp [prevHalf]
  have ex : x = 2*half x ∨ x = 2*half x + 1 := by
    unfold half
    split <;> omega
  have ey : y = 2*prevHalf y + 1 ∨ y = 2*prevHalf y + 2 := by
    simp only [prevHalf, ite_eq_right (show ¬y < 0 by omega), ite_eq_right zy]
    omega
  have cH : 2 * (H:Int) - 2 = 2 * ((H-1 : Nat):Int) := by omega
  have hb : -2*((H-1 : Nat):Int) ≤ 2*(x * prevHalf y - half x * y) ∧
      2*(x * prevHalf y - half x * y) ≤ 2*((H-1 : Nat):Int) := by
    rcases ex with ex | ex <;> rcases ey with ey | ey
    · have : 2*(x * prevHalf y - half x * y) = -x := by grind
      omega
    · have : 2*(x * prevHalf y - half x * y) = -2*x := by grind
      omega
    · have : 2*(x * prevHalf y - half x * y) = y-x := by grind
      omega
    · have : 2*(x * prevHalf y - half x * y) = y-2*x := by grind
      omega
  omega

theorem odd_det_bound (x y : Int) (hx : x.natAbs ≤ H) (hy : y.natAbs ≤ 2*H)
    (hod : H % 2 = 1) :
    (x * prevHalf y - half x * y).natAbs ≤ H-1 := by
  by_cases px : 0 ≤ x
  · by_cases py : 0 ≤ y
    · exact odd_det_nonneg x y px py hx hy hod
    · have h := odd_det_nonneg x (-y) px (by omega) hx (by simpa using hy) hod
      rw [prevHalf_neg, Int.mul_neg, Int.mul_neg,
        show ∀ a b : Int, -a - -b = -(a-b) from by intros; omega, Int.natAbs_neg] at h
      exact h
  · by_cases py : 0 ≤ y
    · have h := odd_det_nonneg (-x) y (by omega) py (by simpa using hx) hy hod
      rw [half_neg, Int.neg_mul, Int.neg_mul,
        show ∀ a b : Int, -a - -b = -(a-b) from by intros; omega, Int.natAbs_neg] at h
      exact h
    · have h := odd_det_nonneg (-x) (-y) (by omega) (by omega)
        (H := H) (by simpa using hx) (by simpa using hy) hod
      simpa only [half_neg,prevHalf_neg,Int.neg_mul_neg] using h

def third (x : Int) : Int :=
  if x < 0 then -((-x+1)/3) else (x+1)/3

theorem third_neg (x : Int) : third (-x) = -third x := by
  unfold third
  split <;> split <;> omega

theorem third_small (x : Int) (hH : 2 ≤ H) (hx : x.natAbs ≤ 2*H) :
    (third x).natAbs ≤ H := by
  unfold third
  split <;> omega

theorem third_zero_small (x : Int) (hH : 2 ≤ H) (hx : third x = 0) :
    x.natAbs ≤ H := by
  unfold third at hx
  split at hx <;> omega

theorem third_det_nonneg (x y : Int) (px : 0 ≤ x) (py : 0 ≤ y)
    (hx : x.natAbs ≤ H) (hy : y.natAbs ≤ 2*H)
    (h3 : H % 3 = 0) (hH : 2 ≤ H) :
    (x * third y - third x * y).natAbs ≤ H-1 := by
  have ex : x-3*third x = -1 ∨ x-3*third x = 0 ∨ x-3*third x = 1 := by
    unfold third
    split <;> omega
  have ey : y-3*third y = -1 ∨ y-3*third y = 0 ∨ y-3*third y = 1 := by
    unfold third
    split <;> omega
  have he : 3*(x * third y - third x * y) =
      (x-3*third x)*y - x*(y-3*third y) := by grind
  have hs : x+y ≤ 3*(H:Int)-1 ∨ (x = (H:Int) ∧ y = 2*(H:Int)) := by omega
  rcases hs with hs | ⟨xmax,ymax⟩
  · rcases ex with ex | ex | ex <;> rcases ey with ey | ey | ey <;>
      rw [ex,ey] at he <;> simp at he <;> omega
  · have ex0 : x-3*third x = 0 := by
      unfold third
      split <;> omega
    have ey0 : y-3*third y = 0 := by
      unfold third
      split <;> omega
    rw [ex0,ey0] at he
    simp at he
    omega

theorem third_det_bound (x y : Int) (hx : x.natAbs ≤ H) (hy : y.natAbs ≤ 2*H)
    (h3 : H % 3 = 0) (hH : 2 ≤ H) :
    (x * third y - third x * y).natAbs ≤ H-1 := by
  by_cases px : 0 ≤ x
  · by_cases py : 0 ≤ y
    · exact third_det_nonneg x y px py hx hy h3 hH
    · have h := third_det_nonneg x (-y) px (by omega) hx (by simpa using hy) h3 hH
      rw [third_neg, Int.mul_neg, Int.mul_neg,
        show ∀ a b : Int, -a - -b = -(a-b) from by intros; omega, Int.natAbs_neg] at h
      exact h
  · by_cases py : 0 ≤ y
    · have h := third_det_nonneg (-x) y (by omega) py (by simpa using hx) hy h3 hH
      rw [third_neg, Int.neg_mul, Int.neg_mul,
        show ∀ a b : Int, -a - -b = -(a-b) from by intros; omega, Int.natAbs_neg] at h
      exact h
    · have h := third_det_nonneg (-x) (-y) (by omega) (by omega)
        (H := H) (by simpa using hx) (by simpa using hy) h3 hH
      simpa only [third_neg,Int.neg_mul_neg] using h

theorem ratio_two_improved (A : Mat m n) (B : Mat p q)
    (ha : IsHeight (ker A) H) (hb : IsHeight (ker B) (2*H))
    (hH : 2 ≤ H) (hr : H%2=1 ∨ H%3=0) :
    ∃ d, IsHeight (mixKer A B) d ∧ d ≤ H-1 := by
  have c : H < 2*H := by omega
  rcases hr with odd | three
  · exact least_of_attains (rounded_witness A B ha hb half prevHalf H (H-1) c
      (fun x hx => prevHalf_zero_small x hH hx)
      (fun x hx => prevHalf_small x hH hx)
      (fun x y hx hy => odd_det_bound x y hx hy odd))
  · exact least_of_attains (rounded_witness A B ha hb third third H (H-1) c
      (fun x hx => third_zero_small x hH hx)
      (fun x hx => third_small x hH hx)
      (fun x y hx hy => third_det_bound x y hx hy three hH))

end SquareHeight.Mixed.RatioTwo

#check SquareHeight.Mixed.RatioTwo.ratio_two_improved
#print axioms SquareHeight.Mixed.RatioTwo.rounded_witness
#print axioms SquareHeight.Mixed.RatioTwo.odd_det_bound
#print axioms SquareHeight.Mixed.RatioTwo.third_det_bound
#print axioms SquareHeight.Mixed.RatioTwo.ratio_two_improved
