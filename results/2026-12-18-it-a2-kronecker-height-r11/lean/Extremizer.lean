import RatioLower

/-! Universal extremizer at arbitrary finite factor heights. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace SquareHeight.Mixed.RatioTwo
open SquareHeight SquareHeight.Mixed
variable {m n p q H J : Nat}

def signedGrid (a : Vec (Col H)) (x : Int) : Int :=
  if x = 0 then 0 else if x < 0 then -a (P H x.natAbs) else a (P H x.natAbs)

theorem signedGrid_abs_le {a : Vec (Col H)} (ha : Bdd a J) (x : Int) :
    (signedGrid a x).natAbs ≤ J := by
  unfold signedGrid
  split
  · simp
  · split
    · simpa only [Int.natAbs_neg] using ha (P H x.natAbs)
    · exact ha _

theorem signedGrid_neg (a : Vec (Col H)) (x : Int) :
    signedGrid a (-x) = -signedGrid a x := by
  by_cases hz : x = 0
  · subst x
    simp [signedGrid]
  · have hzn : -x ≠ 0 := by omega
    by_cases hp : 0 < x
    · simp only [signedGrid, ite_eq_right hz, ite_eq_right hzn,
        ite_eq_left (show -x < 0 by omega),
        ite_eq_right (show ¬x < 0 by omega), Int.natAbs_neg]
    · simp only [signedGrid, ite_eq_right hz, ite_eq_right hzn,
        ite_eq_right (show ¬-x < 0 by omega),
        ite_eq_left (show x < 0 by omega), Int.natAbs_neg, Int.neg_neg]

theorem signedGrid_nonzero {a : Vec (Col H)} {x : Int}
    (h : x.natAbs = H) (hH : 1 ≤ H) (ha : a (P H H) ≠ 0) :
    signedGrid a x ≠ 0 := by
  unfold signedGrid
  have h0 : x ≠ 0 := by omega
  rw [ite_eq_right h0, h]
  split <;> omega

theorem top_ne_general {H J d : Nat}
    {X : Vec (Col H × Col J)} (hH : 1 ≤ H) (hJ : H ≤ J)
    (hd : d < H) (hn : NZ X) (hbd : Bdd X d)
    {a : Vec (Col J)} {b : Vec (Col H)}
    (he : ∀ i j, X (i,j) = gen H i * a j + b i * gen J j) :
    a (P J J) ≠ 0 := by
  intro hz
  let i₀ := P H H
  let j₀ := P J J
  have hi : gen H i₀ = (H:Int) := gen_P (by omega) (by omega)
  have hj : gen J j₀ = (J:Int) := gen_P (by omega) (by omega)
  have bz (i : Col H) : b i = 0 := by
    have h := hbd (i,j₀)
    change a j₀ = 0 at hz
    rw [he,hz,hj,Int.mul_zero,Int.zero_add,Int.mul_comm] at h
    apply short_multiple (x := (J:Int))
    omega
  have az (j : Col J) : a j = 0 := by
    have h := hbd (i₀,j)
    rw [he,hi,bz,Int.zero_mul,Int.add_zero] at h
    apply short_multiple (x := (H:Int))
    omega
  obtain ⟨⟨i,j⟩,h⟩ := hn
  apply h
  rw [he,az,bz,Int.mul_zero,Int.zero_mul,Int.add_zero]

theorem grid_bound_nonneg {a : Vec (Col J)} {b : Vec (Col H)}
    {d : Nat} (hgrid : ∀ i j, 1 ≤ i → i ≤ H → 1 ≤ j → j ≤ J →
        ((i:Int)*a (P J j)+b (P H i)*(j:Int)).natAbs ≤ d)
    (x y : Int) (px : 0 ≤ x) (py : 0 ≤ y) (hx : x.natAbs ≤ H) (hy : y.natAbs ≤ J) :
    (x * signedGrid a y + signedGrid b x * y).natAbs ≤ d := by
  by_cases zx : x = 0
  · subst x
    simp [signedGrid]
  by_cases zy : y = 0
  · subst y
    simp [signedGrid]
  simp only [signedGrid, ite_eq_right zx, ite_eq_right zy,
    ite_eq_right (show ¬x < 0 by omega), ite_eq_right (show ¬y < 0 by omega)]
  have h := hgrid x.natAbs y.natAbs (by omega) hx (by omega) hy
  have ex : (x.natAbs:Int) = x := by omega
  have ey : (y.natAbs:Int) = y := by omega
  rw [ex,ey] at h
  exact h

theorem grid_bound {a : Vec (Col J)} {b : Vec (Col H)}
    {d : Nat} (hgrid : ∀ i j, 1 ≤ i → i ≤ H → 1 ≤ j → j ≤ J →
        ((i:Int)*a (P J j)+b (P H i)*(j:Int)).natAbs ≤ d)
    (x y : Int) (hx : x.natAbs ≤ H) (hy : y.natAbs ≤ J) :
    (x * signedGrid a y + signedGrid b x * y).natAbs ≤ d := by
  by_cases px : 0 ≤ x
  · by_cases py : 0 ≤ y
    · exact grid_bound_nonneg hgrid x y px py hx hy
    · have h := grid_bound_nonneg hgrid x (-y) px (by omega) hx (by simpa using hy)
      rw [signedGrid_neg,Int.mul_neg,Int.mul_neg,←Int.neg_add,Int.natAbs_neg] at h
      exact h
  · by_cases py : 0 ≤ y
    · have h := grid_bound_nonneg hgrid (-x) y (by omega) py (by simpa using hx) hy
      rw [signedGrid_neg,Int.neg_mul,Int.neg_mul,←Int.neg_add,Int.natAbs_neg] at h
      exact h
    · have h := grid_bound_nonneg hgrid (-x) (-y) (by omega) (by omega)
        (by simpa using hx) (by simpa using hy)
      simpa only [signedGrid_neg,Int.neg_mul_neg] using h

theorem height_has_max {K : Condition (Fin q)} {v : Vec (Fin q)}
    (h : IsHeight K J) (hv : K v) (hn : NZ v) (hb : Bdd v J)
    (hJ : 1 ≤ J) : ∃ j, (v j).natAbs = J := by
  apply Classical.byContradiction
  intro hx
  have hb' : Bdd v (J-1) := by
    intro j
    have hj := hb j
    have hn : (v j).natAbs ≠ J := fun he => hx ⟨j,he⟩
    omega
  have := h.2 (J-1) ⟨v,hv,hn,hb'⟩
  omega

theorem extremizer_transfer (A : Mat m n) (B : Mat p q)
    (ha : IsHeight (ker A) H) (hb : IsHeight (ker B) J)
    (hH : 1 ≤ H) (hHJ : H ≤ J) {d : Nat}
    (hd : IsHeight (mixKer (family H) (family J)) d) :
    ∃ e, IsHeight (mixKer A B) e ∧ e ≤ d := by
  obtain ⟨u,hu,nu,bu⟩ := ha.1
  obtain ⟨v,hv,nv,bv⟩ := hb.1
  obtain ⟨X,hX,nX,bX⟩ := hd.1
  by_cases h : d < H
  · obtain ⟨a,b,_,ha',he⟩ := mixed_normalize
      (family_generated (H := H)) (family_generated (H := J))
      (gen_P (H := H) (i := 1) (by omega) (by omega)) hX
    have ba : Bdd a d := fun j => by rw [ha']; exact bX _
    have aJ := top_ne_general hH hHJ h nX bX he
    have hg : ∀ i j, 1 ≤ i → i ≤ H → 1 ≤ j → j ≤ J →
        ((i:Int)*a (P J j)+b (P H i)*(j:Int)).natAbs ≤ d := by
      intro i j hi hiH hj hjJ
      have hh := bX (P H i,P J j)
      rw [he,gen_P hi hiH,gen_P hj hjJ] at hh
      exact hh
    let f := fun x => -signedGrid b x
    let g := signedGrid a
    let Y := roundedCross f g u v
    have Ymem : mixKer A B Y := rounded_mem hu hv f g
    have Ybd : Bdd Y d := by
      intro ij
      have hh := grid_bound hg (u ij.1) (v ij.2) (bu ij.1) (bv ij.2)
      dsimp [Y,roundedCross,f,g]
      rw [Int.neg_mul,Int.sub_neg]
      exact hh
    have Ynz : NZ Y := by
      apply Classical.byContradiction
      intro hy
      obtain ⟨i,hi⟩ := nu
      let z := fun j => g (v j)
      have nz : NZ z := by
        obtain ⟨j,hj⟩ := height_has_max hb hv nv bv (by omega)
        exact ⟨j,signedGrid_nonzero hj (by omega) aJ⟩
      have bz : Bdd z d := fun j => signedGrid_abs_le ba _
      have eq : (fun j => u i * z j) = (fun j => f (u i) * v j) := by
        funext j
        have hzero : Y (i,j) = 0 := Classical.byContradiction (fun hn => hy ⟨(i,j),hn⟩)
        exact Int.sub_eq_zero.mp hzero
      have kz : ker B z := by
        intro r
        have ep := congrArg (fun z => act B z r) eq
        change act B (fun j => u i * z j) r = act B (fun j => f (u i) * v j) r at ep
        rw [act_scale,act_scale,hv r,Int.mul_zero] at ep
        exact (Int.mul_eq_zero.mp ep).resolve_left hi
      have := hb.2 d ⟨z,kz,nz,bz⟩
      omega
    exact least_of_attains ⟨Y,Ymem,Ynz,Ybd⟩
  · obtain ⟨j,_⟩ := nv
    obtain ⟨e,he,hle⟩ := least_of_attains (left_witness A B ha j)
    exact ⟨e,he,by omega⟩

theorem universal_extremizer (H J : Nat) (hH : 1 ≤ H) (hHJ : H ≤ J) :
    ∃ d, IsHeight (mixKer (family H) (family J)) d ∧
      Binary (family H) ∧ Binary (family J) ∧
      IsHeight (ker (family H)) H ∧ IsHeight (ker (family J)) J ∧
      ∀ (m n p q : Nat) (A : Mat m n) (B : Mat p q),
        IsHeight (ker A) H → IsHeight (ker B) J →
        ∃ e, IsHeight (mixKer A B) e ∧ e ≤ d := by
  have ha := family_height (H := H) hH
  have hb := family_height (H := J) (by omega)
  obtain ⟨_,_,⟨j,_⟩,_⟩ := hb.1
  obtain ⟨d,hd,_⟩ := least_of_attains (left_witness (family H) (family J) ha j)
  exact ⟨d,hd,family_binary H,family_binary J,ha,hb,
    fun _ _ _ _ A B hA hB => extremizer_transfer A B hA hB hH hHJ hd⟩

end SquareHeight.Mixed.RatioTwo
#print axioms SquareHeight.Mixed.RatioTwo.extremizer_transfer
#print axioms SquareHeight.Mixed.RatioTwo.universal_extremizer
