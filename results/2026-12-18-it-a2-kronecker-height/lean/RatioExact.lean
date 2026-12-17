import Grid
import Init.Data.Nat.ExtendedGcd

/-! Exact worst-case height at ratio two. All residue arguments are integer
    identities; no real numbers, finite test assumptions, or extra axioms. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace SquareHeight.Mixed.RatioTwo
open SquareHeight SquareHeight.Mixed

theorem residue_exists (S T : Nat) (hc : Nat.gcd S T = 1)
    (k : Int) (hk : 0 < k) (hkT : k < (T:Int)) :
    ∃ r c : Int, 1 ≤ r ∧ r < T ∧ (S:Int)*r = (T:Int)*c+k := by
  have hz := Nat.extendedGcd_bezout S T
  rw [hc, Int.natCast_one] at hz
  let u := (Nat.extendedGcd S T).coeffA
  let v := (Nat.extendedGcd S T).coeffB
  let w := k*u
  let r := w % (T:Int)
  let q := w / (T:Int)
  have ht : (0:Int) < T := by omega
  have hn : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr : r < (T:Int) := by
    dsimp [r]
    have := Int.emod_lt w (show (T:Int) ≠ 0 by omega)
    simpa using this
  have hw : w = (T:Int)*q + r := by
    have := Int.emod_add_mul_ediv w (T:Int)
    dsimp [r,q]
    omega
  have he : (S:Int)*r = (T:Int)*(-k*v-(S:Int)*q)+k := by
    change 1 = (S:Int)*u+(T:Int)*v at hz
    have h1 : k = (S:Int)*w + (T:Int)*(k*v) := by
      dsimp [w]
      grind
    grind
  have hpos : 1 ≤ r := by
    apply Classical.byContradiction
    intro h
    have h0 : r = 0 := by omega
    rw [h0, Int.mul_zero] at he
    have hc0 : (T:Int) * (-k*v-(S:Int)*q) = -k := by omega
    have ha : ((T:Int)*(-k*v-(S:Int)*q)).natAbs < T := by
      rw [hc0]
      omega
    have hh := short_multiple (x := (T:Int)) (y := -k*v-(S:Int)*q) (by simpa using ha)
    rw [hh, Int.mul_zero] at hc0
    omega
  exact ⟨r,-k*v-(S:Int)*q,hpos,hr,he⟩

-- Any number congruent to k or -k mod T has distance at least k from zero,
-- when k is the positive residue no larger than T/2.
theorem residue_abs (T k z c : Int) (hT : 0 < T) (hk : 0 < k) (hkT : 2*k ≤ T)
    (he : z = T*c+k ∨ z = T*c-k) : k ≤ z.natAbs := by
  rcases he with he | he
  · by_cases hc : 0 ≤ c
    · have hm := Int.mul_nonneg (by omega : 0 ≤ T) hc
      omega
    · have hm := Int.mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) (show 0 ≤ T by omega)
      omega
  · by_cases hc : c ≤ 0
    · have hm := Int.mul_le_mul_of_nonneg_left hc (show 0 ≤ T by omega)
      omega
    · have hm := Int.mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) (show 0 ≤ T by omega)
      omega

theorem residue_unique (T k z c : Int) (hT : 0 < T) (hk : 0 < k) (hkT : 2*k < T)
    (hz : -T < 2*z ∧ 2*z < T) (he : z = T*c+k) : z = k := by
  by_cases h : c = 0
  · simp [h] at he
    exact he
  · by_cases hp : 0 < c
    · have hm := Int.mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) (show 0 ≤ T by omega)
      omega
    · have hm := Int.mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) (show 0 ≤ T by omega)
      omega

theorem residue_unique_neg (T k z c : Int) (hT : 0 < T) (hk : 0 < k) (hkT : 2*k < T)
    (hz : -T < 2*z ∧ 2*z < T) (he : z = T*c-k) : z = -k := by
  have hh : -z = T*(-c)+k := by grind
  have := residue_unique T k (-z) (-c) hT hk hkT (by omega) hh
  omega

-- The core lower bound uses a reduced rational slope S/T.
-- The signed errors are represented after multiplication by T.
theorem ratio_scaled_bound (S T : Nat) (hc : Nat.gcd S T = 1)
    (hS : 0 < S) (hST : 2*S < T)
    (G H d : Int) (hg : 0 < G) (hH : H = G*T) (hd : d < H)
    (a b : Int → Int) (ht : a (2*H) = 2*G*S)
    (hgrid : ∀ i j : Int, 1 ≤ i → i ≤ H → 1 ≤ j → j ≤ 2*H →
      (i*a j+j*b i).natAbs ≤ d) :
    T % 2 = 1 ∧ 2*d ≥ (3*G-1)*((T:Int)-1) := by
  have hT : 0 < (T:Int) := by omega
  have hT3 : 3 ≤ (T:Int) := by omega
  have hGT : (T:Int) ≤ H := by
    have hm := Int.mul_le_mul_of_nonneg_right (show 1 ≤ G by omega) (show 0 ≤ (T:Int) by omega)
    omega
  let E := fun i : Int => (T:Int)*b i+(S:Int)*i
  have eBound (i : Int) (hi : 1 ≤ i) (hiH : i ≤ H) :
      -(T:Int) < 2*E i ∧ 2*E i < (T:Int) := by
    have hb := hgrid i (2*H) hi hiH (by omega) (by omega)
    rw [ht] at hb
    have he : i*(2*G*S)+2*H*b i = G*(2*E i) := by
      dsimp [E]
      grind
    rw [he] at hb
    have hup : G*(2*E i) < G*(T:Int) := by omega
    have hlo : G*(-(T:Int)) < G*(2*E i) := by
      rw [Int.mul_neg]
      omega
    exact ⟨Int.lt_of_mul_lt_mul_left hlo (by omega),Int.lt_of_mul_lt_mul_left hup (by omega)⟩
  have hodd : T % 2 = 1 := by
    apply Classical.byContradiction
    intro hn
    let k : Int := (T:Int)/2
    have hk : 2*k = (T:Int) := by dsimp [k]; omega
    obtain ⟨r,c,hr,hrT,he⟩ := residue_exists S T hc k (by omega) (by omega)
    obtain ⟨hl,hu⟩ := eBound r hr (by omega)
    have he' : E r = (T:Int)*(b r+c)+k := by dsimp [E]; grind
    have hab := residue_abs (T:Int) k (E r) (b r+c) hT (by omega) (by omega) (Or.inl he')
    omega
  let k : Int := ((T:Int)-1)/2
  have hk : 2*k = (T:Int)-1 := by dsimp [k]; omega
  have hkpos : 0 < k := by omega
  obtain ⟨r,c,hr,hrT,he⟩ := residue_exists S T hc k hkpos (by omega)
  let i₁ := H-(T:Int)+r
  let i₂ := H-r
  let j := 2*H-min r ((T:Int)-r)
  have h1 : 1 ≤ i₁ ∧ i₁ ≤ H := by dsimp [i₁]; omega
  have h2 : 1 ≤ i₂ ∧ i₂ ≤ H := by dsimp [i₂]; omega
  have hj : 1 ≤ j ∧ j ≤ 2*H := by dsimp [j]; omega
  have hsum1 : 3*H-(T:Int) ≤ i₁+j := by dsimp [i₁,j]; omega
  have hsum2 : 3*H-(T:Int) ≤ i₂+j := by dsimp [i₂,j]; omega
  have e1 : E i₁ = k := by
    apply residue_unique (T:Int) k (E i₁) (b i₁+(S:Int)*(G-1)+c) hT hkpos (by omega)
      (eBound i₁ h1.1 h1.2)
    dsimp [E,i₁]
    grind
  have e2 : E i₂ = -k := by
    apply residue_unique_neg (T:Int) k (E i₂) (b i₂+(S:Int)*G-c) hT hkpos (by omega)
      (eBound i₂ h2.1 h2.2)
    dsimp [E,i₂]
    grind
  let D := (T:Int)*a j-(S:Int)*j
  have Dabs : k ≤ D.natAbs := by
    by_cases hrt : r ≤ (T:Int)-r
    · have hj' : j = 2*H-r := by dsimp [j]; omega
      apply residue_abs (T:Int) k D (a j-2*G*S+c) hT hkpos (by omega)
      left
      dsimp [D]
      rw [hj']
      -- Do not rewrite the index of a j; the expression is still the same.
      grind
    · have hj' : j = 2*H-(T:Int)+r := by dsimp [j]; omega
      apply residue_abs (T:Int) k D (a j-(2*G-1)*S-c) hT hkpos (by omega)
      right
      dsimp [D]
      rw [hj']
      grind
  have identity (i : Int) : (T:Int)*(i*a j+j*b i) = i*D+j*E i := by
    dsimp [D,E]
    grind
  have bound : (3*H-(T:Int))*k ≤ (T:Int)*d := by
    by_cases hp : 0 ≤ D
    · have hd' : k ≤ D := by omega
      have hb := hgrid i₁ j h1.1 h1.2 hj.1 hj.2
      have hp1 : i₁*D+j*k ≤ (T:Int)*d := by
        have he' := identity i₁
        rw [e1] at he'
        have hmul := Int.mul_le_mul_of_nonneg_left (show i₁*a j+j*b i₁ ≤ d by omega) (show 0 ≤ (T:Int) by omega)
        omega
      have hm := Int.mul_le_mul_of_nonneg_left hd' (show 0 ≤ i₁ by omega)
      have hm2 := Int.mul_le_mul_of_nonneg_right hsum1 (show 0 ≤ k by omega)
      have he' : (i₁+j)*k = i₁*k+j*k := by grind
      omega
    · have hd' : D ≤ -k := by omega
      have hb := hgrid i₂ j h2.1 h2.2 hj.1 hj.2
      have hp2 : (T:Int)*(-d) ≤ i₂*D+j*(-k) := by
        have he' := identity i₂
        rw [e2] at he'
        have hm := Int.mul_le_mul_of_nonneg_left (show -d ≤ i₂*a j+j*b i₂ by omega) (show 0 ≤ (T:Int) by omega)
        omega
      have hm := Int.mul_le_mul_of_nonneg_left hd' (show 0 ≤ i₂ by omega)
      have hm2 := Int.mul_le_mul_of_nonneg_right hsum2 (show 0 ≤ k by omega)
      have he' : (i₂+j)*k = i₂*k+j*k := by grind
      rw [Int.mul_neg] at hp2 hm
      rw [Int.mul_neg] at hp2
      omega
  have htwice := Int.mul_le_mul_of_nonneg_left bound (show (0:Int) ≤ 2 by omega)
  have hL : 2*((3*H-(T:Int))*k) = (T:Int)*((3*G-1)*((T:Int)-1)) := by grind
  have hR : 2*((T:Int)*d) = (T:Int)*(2*d) := by grind
  rw [hL,hR] at htwice
  exact ⟨hodd,Int.le_of_mul_le_mul_left htwice hT⟩

theorem ratio_grid_lower {H d : Nat} (hH : 2 ≤ H) (hd : d < H)
    (hf : GridFeasible H (2*H) d) :
    H-1 ≤ d ∧ (H % 2 = 1 ∨ H % 3 = 0) := by
  obtain ⟨a₀,b₀,_,hpos,hupper,hf⟩ := hf
  let a := fun j : Int => a₀ (P (2*H) j.toNat)
  let b := fun i : Int => b₀ (P H i.toNat)
  let t := a₀ (P (2*H) (2*H))
  have ht : a (2*(H:Int)) = t := by
    dsimp [a,t]
    congr 2
  have hgrid (i j : Int) (hi : 1 ≤ i) (hiH : i ≤ (H:Int))
      (hj : 1 ≤ j) (hjJ : j ≤ 2*(H:Int)) :
      (i*a j+j*b i).natAbs ≤ (d:Int) := by
    have hh := hf i.toNat j.toNat (by omega) (by omega) (by omega) (by omega)
    have hi' : (i.toNat:Int) = i := by omega
    have hj' : (j.toNat:Int) = j := by omega
    change ((i.toNat:Int)*a j+b i*(j.toNat:Int)).natAbs ≤ d at hh
    rw [hi',hj',Int.mul_comm (b i)] at hh
    omega
  have htpos : 1 ≤ t := hpos
  have htd : t ≤ d := hupper
  have htop := hgrid H (2*(H:Int)) (by omega) (by omega) (by omega) (by omega)
  rw [ht] at htop
  have hfac : (H:Int)*t+2*(H:Int)*b H = (H:Int)*(t+2*b H) := by grind
  rw [hfac] at htop
  have heven : t+2*b H = 0 := by
    apply short_multiple (x := (H:Int))
    omega
  let s : Nat := t.toNat/2
  have hs : t = 2*(s:Int) := by dsimp [s]; omega
  have hspos : 0 < s := by omega
  have hsH : 2*s < H := by omega
  let g := Nat.gcd s H
  let S := s/g
  let T := H/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left H hspos
  have hSg : s = g*S := by
    dsimp [S,g]
    have h := Nat.div_mul_cancel (Nat.gcd_dvd_left s H)
    rw [Nat.mul_comm] at h
    exact h.symm
  have hTg : H = g*T := by
    dsimp [T,g]
    have h := Nat.div_mul_cancel (Nat.gcd_dvd_right s H)
    rw [Nat.mul_comm] at h
    exact h.symm
  have hc : Nat.gcd S T = 1 := Nat.gcd_div_gcd_div_gcd_of_pos_left hspos
  have hS : 0 < S := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,Nat.mul_zero] at hSg
    omega
  have hST : 2*S < T := by
    apply Nat.lt_of_mul_lt_mul_left (a := g)
    calc
      g*(2*S) = 2*s := by rw [hSg]; grind
      _ < H := hsH
      _ = g*T := hTg
  have ht' : a (2*(H:Int)) = 2*(g:Int)*(S:Int) := by
    rw [ht,hs]
    exact_mod_cast (show 2*s = 2*g*S by rw [hSg]; grind)
  have hH' : (H:Int) = (g:Int)*(T:Int) := by exact_mod_cast hTg
  obtain ⟨hodd,hbound⟩ := ratio_scaled_bound S T hc hS hST g H d (by omega)
    hH' (by omega) a b ht' hgrid
  have hT3 : 3 ≤ (T:Int) := by omega
  have hid : (3*(g:Int)-1)*((T:Int)-1) =
      2*(H:Int)-2+((g:Int)-1)*((T:Int)-3) := by grind
  rw [hid] at hbound
  have hn := Int.mul_nonneg (show 0 ≤ (g:Int)-1 by omega) (show 0 ≤ (T:Int)-3 by omega)
  refine ⟨by omega,?_⟩
  apply Classical.byContradiction
  intro hn'
  have hHeven : H % 2 = 0 := by omega
  have hHthree : H % 3 ≠ 0 := by omega
  have hge : g % 2 = 0 := by
    have hh := congrArg (fun n : Nat => n%2) hTg
    rw [Nat.mul_mod, hodd, Nat.mul_one, Nat.mod_mod] at hh
    omega
  have hTne : T ≠ 3 := by
    intro h
    rw [h] at hTg
    have hh := congrArg (fun n : Nat => n%3) hTg
    rw [Nat.mul_mod] at hh
    simp at hh
    omega
  have hg2 : 2 ≤ g := by omega
  have hT5 : 5 ≤ T := by omega
  have hm := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ (g:Int)-1 by omega)
      (show 0 ≤ (T:Int)-3 by omega)
  omega

def ratioValue (H : Nat) : Nat :=
  if H%2=1 ∨ H%3=0 then H-1 else H

theorem ratio_two_exact (H : Nat) (hH : 2 ≤ H) :
    IsHeight (mixKer (family H) (family (2*H))) (ratioValue H) := by
  have ha := family_height (H := H) (by omega)
  have hb := family_height (H := 2*H) (by omega)
  obtain ⟨d,hd,hup⟩ := mixed_bound (family H) (family (2*H)) ha hb hH (by omega)
  have hdH : d ≤ H := by omega
  have hlow : ratioValue H ≤ d := by
    by_cases h : d < H
    · have hf := (grid_iff (H := H) (J := 2*H) (d := d) (by omega) (by omega) h).mp hd.1
      obtain ⟨hl,hr⟩ := ratio_grid_lower hH h hf
      simpa [ratioValue,hr] using hl
    · unfold ratioValue
      split <;> omega
  have hupper : d ≤ ratioValue H := by
    unfold ratioValue
    split
    · rename_i hr
      obtain ⟨e,he,hbound⟩ := ratio_two_improved (family H) (family (2*H)) ha hb hH hr
      rw [height_unique hd he]
      exact hbound
    · exact hdH
  have hEq : d = ratioValue H := Nat.le_antisymm hupper hlow
  simpa only [hEq] using hd

theorem ratio_two_universal {m n p q H : Nat}
    (A : Mat m n) (B : Mat p q) (ha : IsHeight (ker A) H)
    (hb : IsHeight (ker B) (2*H)) (hH : 2 ≤ H) :
    ∃ d, IsHeight (mixKer A B) d ∧ d ≤ ratioValue H :=
  extremizer_transfer A B ha hb (by omega) (by omega) (ratio_two_exact H hH)

end SquareHeight.Mixed.RatioTwo

#print axioms SquareHeight.Mixed.RatioTwo.residue_exists
#print axioms SquareHeight.Mixed.RatioTwo.residue_abs
#print axioms SquareHeight.Mixed.RatioTwo.residue_unique

#print axioms SquareHeight.Mixed.RatioTwo.ratio_scaled_bound
#print axioms SquareHeight.Mixed.RatioTwo.ratio_grid_lower
#print axioms SquareHeight.Mixed.RatioTwo.ratio_two_exact
#print axioms SquareHeight.Mixed.RatioTwo.ratio_two_universal
