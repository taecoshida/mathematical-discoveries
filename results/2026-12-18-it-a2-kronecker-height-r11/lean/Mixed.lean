import Spectrum

/-!
  Mixed Kronecker products: two integer matrices with possibly different
  dimensions and heights. Reuses the frozen square-height development.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SquareHeight.Mixed

open SquareHeight
variable {m n p q H J : Nat}

def mixKron (A : Mat m n) (B : Mat p q)
    (r : Fin m × Fin p) (c : Fin n × Fin q) : Int :=
  A r.1 c.1 * B r.2 c.2

def mixKer (A : Mat m n) (B : Mat p q) : Condition (Fin n × Fin q) :=
  fun X => ∀ r : Fin m × Fin p,
    fs (fun i => fs (fun j => mixKron A B r (i,j) * X (i,j))) = 0

theorem mix_iff (A : Mat m n) (B : Mat p q) (X : Vec (Fin n × Fin q)) :
    mixKer A B X ↔
    ∀ r s, act A (fun i => act B (fun j => X (i,j)) s) r = 0 := by
  have he : ∀ r s,
      fs (fun i => fs (fun j => mixKron A B (r,s) (i,j) * X (i,j))) =
      act A (fun i => act B (fun j => X (i,j)) s) r := by
    intro r s
    simp only [mixKron, act, Int.mul_assoc, s_scale]
  constructor
  · intro h r s
    rw [← he]
    exact h (r,s)
  · intro h rs
    obtain ⟨r,s⟩ := rs
    rw [he]
    exact h r s

theorem mix_square (A : Mat m n) : mixKer A A = sqKer A := rfl

def crossHalf (u : Vec (Fin n)) (v : Vec (Fin q)) : Vec (Fin n × Fin q) :=
  fun c => u c.1 * half (v c.2) - half (u c.1) * v c.2

theorem cross_mem {A : Mat m n} {B : Mat p q}
    {u : Vec (Fin n)} {v : Vec (Fin q)}
    (hu : ker A u) (hv : ker B v) : mixKer A B (crossHalf u v) := by
  rw [mix_iff]
  intro r s
  have he : (fun i => act B (fun j => crossHalf u v (i,j)) s) =
      (fun i => act B (fun j => half (v j)) s * u i) := by
    funext i
    unfold crossHalf
    rw [act_comb B (fun j => half (v j)) v (u i) (half (u i)) s, hv s]
    simp [Int.mul_comm]
  rw [he, act_scale, hu r, Int.mul_zero]

theorem mixed_half_witness (A : Mat m n) (B : Mat p q)
    (ha : IsHeight (ker A) H) (hb : IsHeight (ker B) J) (hJ : 2 ≤ J) :
    Attains (mixKer A B) (max H J / 2) := by
  obtain ⟨u,hu,nu,bu⟩ := ha.1
  obtain ⟨v,hv,nv,bv⟩ := hb.1
  let w := fun j => half (v j)
  have bw : Bdd w (J/2) := by
    intro j
    dsimp [w]
    rw [half_abs]
    have := bv j
    omega
  have nw : NZ w := by
    apply Classical.byContradiction
    intro hf
    have b1 : Bdd v 1 := by
      intro j
      have hz : w j = 0 := Classical.byContradiction (fun h => hf ⟨j,h⟩)
      have he := half_abs (v j)
      dsimp [w] at hz
      omega
    have := hb.2 1 ⟨v,hv,nv,b1⟩
    omega
  refine ⟨crossHalf u v, cross_mem hu hv, ?_, ?_⟩
  · apply Classical.byContradiction
    intro hf
    obtain ⟨i,hi⟩ := nu
    have he : (fun j => u i * w j) = (fun j => half (u i) * v j) := by
      funext j
      have hz : crossHalf u v (i,j) = 0 :=
        Classical.byContradiction (fun h => hf ⟨(i,j),h⟩)
      exact Int.sub_eq_zero.mp hz
    have hw : ker B w := by
      intro r
      have ep := congrArg (fun f => act B f r) he
      change act B (fun j => u i * w j) r =
        act B (fun j => half (u i) * v j) r at ep
      rw [act_scale, act_scale, hv r, Int.mul_zero] at ep
      exact (Int.mul_eq_zero.mp ep).resolve_left hi
    have := hb.2 (J/2) ⟨w,hw,nw,bw⟩
    omega
  · intro c
    exact det_bound _ _ (Nat.le_trans (bu c.1) (Nat.le_max_left H J))
      (Nat.le_trans (bv c.2) (Nat.le_max_right H J))

theorem left_witness (A : Mat m n) (B : Mat p q)
    (ha : IsHeight (ker A) H) (j0 : Fin q) : Attains (mixKer A B) H := by
  obtain ⟨u,hu,⟨i,hi⟩,bu⟩ := ha.1
  let X : Vec (Fin n × Fin q) := fun c => u c.1 * delta j0 c.2
  refine ⟨X, ?_, ⟨(i,j0),?_⟩, ?_⟩
  · rw [mix_iff]
    intro r s
    have he : (fun i => act B (fun j => X (i,j)) s) =
        (fun i => act B (delta j0) s * u i) := by
      funext i
      dsimp [X]
      rw [act_scale]
      exact Int.mul_comm _ _
    rw [he, act_scale, hu r, Int.mul_zero]
  · simpa [X, delta] using hi
  · intro c
    dsimp [X,delta]
    split
    · simpa using bu c.1
    · simp

theorem right_witness (A : Mat m n) (B : Mat p q)
    (hb : IsHeight (ker B) J) (i0 : Fin n) : Attains (mixKer A B) J := by
  obtain ⟨v,hv,⟨j,hj⟩,bv⟩ := hb.1
  let X : Vec (Fin n × Fin q) := fun c => delta i0 c.1 * v c.2
  refine ⟨X, ?_, ⟨(i0,j),?_⟩, ?_⟩
  · rw [mix_iff]
    intro r s
    have he : ∀ i, act B (fun j => X (i,j)) s = 0 := by
      intro i
      dsimp [X]
      rw [act_scale,hv s,Int.mul_zero]
    apply s_zero
    intro i
    change A r i * act B (fun j => X (i,j)) s = 0
    rw [he,Int.mul_zero]
  · simpa [X,delta] using hj
  · intro c
    dsimp [X,delta]
    split
    · simpa using bv c.2
    · simp

theorem mixed_bound (A : Mat m n) (B : Mat p q)
    (ha : IsHeight (ker A) H) (hb : IsHeight (ker B) J)
    (_hH : 2 ≤ H) (hJ : 2 ≤ J) :
    ∃ d, IsHeight (mixKer A B) d ∧
      d ≤ min (min H J) (max H J / 2) := by
  obtain ⟨d,hd,dh⟩ := least_of_attains (mixed_half_witness A B ha hb hJ)
  obtain ⟨u,_,⟨i,_⟩,_⟩ := ha.1
  obtain ⟨v,_,⟨j,_⟩,_⟩ := hb.1
  have dH := hd.2 H (left_witness A B ha j)
  have dJ := hd.2 J (right_witness A B hb i)
  have hh : d ≤ min H J := Nat.le_min.mpr ⟨dH,dJ⟩
  exact ⟨d,hd,Nat.le_min.mpr ⟨hh,dh⟩⟩

theorem mixed_boundary (A : Mat m n) (B : Mat p q)
    (ha : IsHeight (ker A) H) (hb : IsHeight (ker B) J)
    (h1 : H = 1 ∨ J = 1) : IsHeight (mixKer A B) 1 := by
  obtain ⟨u,_,⟨i,_⟩,_⟩ := ha.1
  obtain ⟨v,_,⟨j,_⟩,_⟩ := hb.1
  have att : Attains (mixKer A B) 1 := by
    rcases h1 with h | h
    · simpa [h] using left_witness A B ha j
    · simpa [h] using right_witness A B hb i
  refine ⟨att,?_⟩
  rintro d ⟨X,_,⟨c,hc⟩,bX⟩
  have := bX c
  omega

theorem mixed_main (A : Mat m n) (B : Mat p q)
    (hneA : ∃ x, ker A x ∧ NZ x) (hneB : ∃ x, ker B x ∧ NZ x)
    (hA : 2 ≤ height (ker A)) (hB : 2 ≤ height (ker B)) :
    IsHeight (mixKer A B) (height (mixKer A B)) ∧
      height (mixKer A B) ≤
        min (min (height (ker A)) (height (ker B)))
          (max (height (ker A)) (height (ker B)) / 2) := by
  obtain ⟨H,ha⟩ := has_height A hneA
  obtain ⟨J,hb⟩ := has_height B hneB
  rw [value ha] at hA ⊢
  rw [value hb] at hB ⊢
  obtain ⟨d,hd,le⟩ := mixed_bound A B ha hb hA hB
  rw [value hd]
  exact ⟨hd,le⟩

theorem full_rank_preserves (A : Mat m n) (B : Mat p q)
    (trivialA : ∀ x, ker A x → ∀ i, x i = 0)
    (i0 : Fin n) (hb : IsHeight (ker B) J) :
    IsHeight (mixKer A B) J := by
  refine ⟨right_witness A B hb i0, ?_⟩
  rintro d ⟨X,hX,⟨c,hc⟩,bX⟩
  obtain ⟨i,j⟩ := c
  have hx : ker B (fun j => X (i,j)) := by
    intro s
    have rk : ker A (fun i => act B (fun j => X (i,j)) s) := by
      intro r
      exact (mix_iff A B X).mp hX r s
    exact trivialA _ rk i
  exact hb.2 d ⟨(fun j => X (i,j)),hx,⟨j,hc⟩,fun j => bX (i,j)⟩

theorem equal_height_spectrum (H K : Nat) (hH : 2 ≤ H) :
    (∃ A B : Mat (2*H) (2*H+1),
      Binary A ∧ Binary B ∧ IsHeight (ker A) H ∧ IsHeight (ker B) H ∧
      IsHeight (mixKer A B) K) ↔ 1 ≤ K ∧ K ≤ H/2 := by
  constructor
  · rintro ⟨A,B,_,_,ha,hb,hk⟩
    obtain ⟨d,hd,le⟩ := mixed_bound A B ha hb hH hH
    have eq := height_unique hk hd
    refine ⟨height_positive hk,?_⟩
    simpa [eq] using (Nat.le_trans le (Nat.min_le_right (min H H) (max H H/2)))
  · intro hK
    obtain ⟨A,ba,ha,hk⟩ := (Spectrum.spectrum H K hH).mpr hK
    exact ⟨A,A,ba,ba,ha,ha,by simpa [mix_square] using hk⟩

end SquareHeight.Mixed

#check SquareHeight.Mixed.mixed_main
#check SquareHeight.Mixed.mixed_boundary
#check SquareHeight.Mixed.full_rank_preserves
#check SquareHeight.Mixed.equal_height_spectrum
#print axioms SquareHeight.Mixed.mixed_half_witness
#print axioms SquareHeight.Mixed.mixed_bound
#print axioms SquareHeight.Mixed.mixed_main
#print axioms SquareHeight.Mixed.mixed_boundary
#print axioms SquareHeight.Mixed.full_rank_preserves
#print axioms SquareHeight.Mixed.equal_height_spectrum
