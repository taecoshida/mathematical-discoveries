import Gap

/-! Classification of the unit gap. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace SquareHeight.Mixed.RatioTwo
open SquareHeight SquareHeight.Mixed

def IntGrid (H J d : Int) : Prop :=
  ∃ a b : Int → Int, b 1 = 0 ∧ 1 ≤ a J ∧ a J ≤ d ∧
    ∀ i j : Int, 1 ≤ i → i ≤ H → 1 ≤ j → j ≤ J →
      (i*a j+j*b i).natAbs ≤ d

theorem int_grid_iff {H J d : Nat} (hH : 1 ≤ H) (hJ : 1 ≤ J) :
    GridFeasible H J d ↔ IntGrid H J d := by
  constructor
  · rintro ⟨a₀,b₀,hb,hpos,hu,hf⟩
    let a := fun j : Int => a₀ (P J j.toNat)
    let b := fun i : Int => b₀ (P H i.toNat)
    refine ⟨a,b,?_,?_,?_,?_⟩
    · exact hb
    · simpa [a] using hpos
    · simpa [a] using hu
    · intro i j hi hiH hj hjJ
      have hh := hf i.toNat j.toNat (by omega) (by omega) (by omega) (by omega)
      have hi' : (i.toNat:Int) = i := by omega
      have hj' : (j.toNat:Int) = j := by omega
      change ((i.toNat:Int)*a j+b i*(j.toNat:Int)).natAbs ≤ d at hh
      rw [hi',hj',Int.mul_comm (b i)] at hh
      omega
  · rintro ⟨a,b,hb,hpos,hu,hg⟩
    let a₀ := fun c : Col J => a (gen J c)
    let b₀ := fun c : Col H => b (gen H c)
    refine ⟨a₀,b₀,?_,?_,?_,?_⟩
    · dsimp [b₀]; rw [gen_P (by omega) (by omega)]; exact hb
    · dsimp [a₀]; rw [gen_P (by omega) (by omega)]; exact hpos
    · dsimp [a₀]; rw [gen_P (by omega) (by omega)]; exact hu
    · intro i j hi hiH hj hjJ
      dsimp [a₀,b₀]
      rw [gen_P hi hiH,gen_P hj hjJ,Int.mul_comm (b _)]
      have := hg i j (by omega) (by omega) (by omega) (by omega)
      omega

-- Positive and negative scaled error estimates, used independently of the ratio.
theorem positive_pair (T d i j k D E z : Int) (hT : 0 < T)
    (hi : 0 ≤ i) (_hj : 0 ≤ j) (hD : k ≤ D) (hE : E = k)
    (hz : z.natAbs ≤ d) (he : T*z=i*D+j*E) :
    (i+j)*k ≤ T*d := by
  have hb := Int.mul_le_mul_of_nonneg_left (show z ≤ d by omega) (show 0 ≤ T by omega)
  have hm := Int.mul_le_mul_of_nonneg_left hD hi
  rw [hE] at he
  have hh : (i+j)*k = i*k+j*k := by grind
  omega

theorem negative_pair (T d i j k D E z : Int) (hT : 0 < T)
    (hi : 0 ≤ i) (_hj : 0 ≤ j) (hD : D ≤ -k) (hE : E = -k)
    (hz : z.natAbs ≤ d) (he : T*z=i*D+j*E) :
    (i+j)*k ≤ T*d := by
  have hb := Int.mul_le_mul_of_nonneg_left (show -d ≤ z by omega) (show 0 ≤ T by omega)
  have hm := Int.mul_le_mul_of_nonneg_left hD hi
  rw [Int.mul_neg] at hb hm
  rw [hE,Int.mul_neg] at he
  have hh : (i+j)*k = i*k+j*k := by grind
  omega

theorem scaled_column (T S G H J d : Int) (hG : 0 < G)
    (hJ : J = G*T) (hd : 2*d < J)
    (a b : Int → Int) (ht : a J = G*S)
    (hg : ∀ i j : Int, 1 ≤ i → i ≤ H → 1 ≤ j → j ≤ J →
      (i*a j+j*b i).natAbs ≤ d) (hJpos : 1 ≤ J)
    (i : Int) (hi : 1 ≤ i) (hiH : i ≤ H) :
    -T < 2*(T*b i+S*i) ∧ 2*(T*b i+S*i) < T := by
  have he := hg i J hi hiH hJpos (by omega)
  rw [ht] at he
  have hx : i*(G*S)+J*b i = G*(T*b i+S*i) := by grind
  rw [hx] at he
  have heq : G*(2*(T*b i+S*i)) = 2*(G*(T*b i+S*i)) := by grind
  have hu : G*(2*(T*b i+S*i)) < G*T := by omega
  have hl : G*(-T) < G*(2*(T*b i+S*i)) := by rw [Int.mul_neg]; omega
  exact ⟨Int.lt_of_mul_lt_mul_left hl (by omega),Int.lt_of_mul_lt_mul_left hu (by omega)⟩

theorem grid_identity (T S : Int) (a b : Int → Int) (i j : Int) :
    T*(i*a j+j*b i) = i*(T*a j-S*j)+j*(T*b i+S*i) := by grind

theorem reduced_slope (u v : Nat) (hu : 0 < u) (huv : 2*u < v) :
    ∃ g S T : Nat, 0 < g ∧ 0 < S ∧ 2*S < T ∧
      Nat.gcd S T = 1 ∧ u = g*S ∧ v = g*T := by
  let g := Nat.gcd u v
  let S := u/g
  let T := v/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left v hu
  have hSg : u = g*S := by
    dsimp [S,g]
    have h := Nat.div_mul_cancel (Nat.gcd_dvd_left u v)
    rw [Nat.mul_comm] at h
    exact h.symm
  have hTg : v = g*T := by
    dsimp [T,g]
    have h := Nat.div_mul_cancel (Nat.gcd_dvd_right u v)
    rw [Nat.mul_comm] at h
    exact h.symm
  have hc : Nat.gcd S T = 1 := Nat.gcd_div_gcd_div_gcd_of_pos_left hu
  have hS : 0 < S := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,Nat.mul_zero] at hSg
    omega
  have hST : 2*S < T := by
    apply Nat.lt_of_mul_lt_mul_left (a := g)
    calc
      g*(2*S) = 2*u := by rw [hSg]; grind
      _ < v := huv
      _ = g*T := hTg
  exact ⟨g,S,T,hg,hS,hST,hc,hSg,hTg⟩

-- With J=2L+1, no grid at d=L-1 is possible at H=L.
theorem odd_adjacent_no_grid (L : Nat) (hL : 2 ≤ L) :
    ¬ GridFeasible L (2*L+1) (L-1) := by
  intro hf
  obtain ⟨a,b,_,htpos,htup,hg⟩ := (int_grid_iff (H := L) (J := 2*L+1)
    (d := L-1) (by omega) (by omega)).mp hf
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one] at htpos htup hg
  have hdcast : ((L-1:Nat):Int) = (L:Int)-1 := by omega
  rw [hdcast] at htup
  simp only [hdcast] at hg
  change 1 ≤ a (2*(L:Int)+1) at htpos
  change a (2*(L:Int)+1) ≤ (L:Int)-1 at htup
  change ∀ i j : Int, 1 ≤ i → i ≤ (L:Int) → 1 ≤ j → j ≤ 2*(L:Int)+1 → (i*a j+j*b i).natAbs ≤ (L:Int)-1 at hg
  let u := (a (2*(L:Int)+1)).toNat
  have hu : 0 < u := by dsimp [u]; omega
  have huv : 2*u < 2*L+1 := by dsimp [u]; omega
  obtain ⟨g,S,T,hgpos,hS,hST,hc,hus,hvt⟩ := reduced_slope u (2*L+1) hu huv
  have hJ : 2*(L:Int)+1 = (g:Int)*(T:Int) := by exact_mod_cast hvt
  have ht : a (2*(L:Int)+1) = (g:Int)*(S:Int) := by
    have huc : (u:Int) = a (2*(L:Int)+1) := by dsimp [u]; omega
    rw [←huc]; exact_mod_cast hus
  have hgodd : g%2=1 := by
    have h := congrArg (fun n : Nat => n%2) hvt
    rw [Nat.mul_mod] at h
    by_cases hz : g%2=0
    · simp [hz] at h
    · omega
  have hTodd : T%2=1 := by
    have h := congrArg (fun n : Nat => n%2) hvt
    rw [Nat.mul_mod] at h
    by_cases hz : T%2=0
    · simp [hz] at h
    · omega
  have hT3 : 3 ≤ (T:Int) := by omega
  let k : Int := ((T:Int)-1)/2
  have hk : 2*k = (T:Int)-1 := by dsimp [k]; omega
  have hkpos : 0 < k := by omega
  obtain ⟨r,c,hr,hrT,hrEq⟩ := residue_exists S T hc k hkpos (by omega)
  let E := fun i : Int => (T:Int)*b i+(S:Int)*i
  have eBound (i : Int) (hi : 1 ≤ i) (hiL : i ≤ (L:Int)) :
      -(T:Int) < 2*E i ∧ 2*E i < (T:Int) :=
    scaled_column T S g L (2*(L:Int)+1) ((L:Int)-1) (by omega) hJ (by omega)
      a b ht hg (by omega) i hi hiL
  have etop (i : Int) (hi : 1 ≤ i) (hiL : i ≤ L) :
      ((g:Int)*E i).natAbs ≤ (L:Int)-1 := by
    have h := hg i (2*(L:Int)+1) hi hiL (by omega) (by omega)
    rw [ht] at h
    have he : i*((g:Int)*S)+(2*(L:Int)+1)*b i = (g:Int)*E i := by dsimp [E]; grind
    rwa [he] at h
  by_cases g1 : g = 1
  · have hLT : (T:Int)=2*(L:Int)+1 := by simpa [g1] using hJ.symm
    have hkl : k = L := by omega
    by_cases hrl : r ≤ (L:Int)
    · have e : E r = k := by
        apply residue_unique T k (E r) (b r+c) (by omega) hkpos (by omega) (eBound r hr hrl)
        dsimp [E]; grind
      have h := etop r hr hrl
      rw [e,hkl,g1] at h
      simp at h
      omega
    · let i := (T:Int)-r
      have hi : 1 ≤ i ∧ i ≤ (L:Int) := by dsimp [i]; omega
      have e : E i = -k := by
        apply residue_unique_neg T k (E i) (b i+S-c) (by omega) hkpos (by omega) (eBound i hi.1 hi.2)
        dsimp [E,i]; grind
      have h := etop i hi.1 hi.2
      rw [e,hkl,g1] at h
      simp at h
      omega
  · have hg3 : 3 ≤ (g:Int) := by omega
    let G : Int := ((g:Int)-1)/2
    have hG : 1 ≤ G := by dsimp [G]; omega
    have hgG : (g:Int) = 2*G+1 := by dsimp [G]; omega
    have hL' : (L:Int) = G*T+k := by grind
    let w := min r ((T:Int)-r)
    have hw : 1 ≤ w ∧ w ≤ k := by dsimp [w]; omega
    let i₁ := G*T+w
    let i₂ := G*T-w
    let j := (g:Int)*T-w
    have hi1 : 1 ≤ i₁ ∧ i₁ ≤ (L:Int) := by
      dsimp [i₁]
      have h := Int.mul_nonneg (show 0 ≤ G by omega) (show 0 ≤ (T:Int) by omega)
      omega
    have hi2 : 1 ≤ i₂ ∧ i₂ ≤ (L:Int) := by
      dsimp [i₂]
      have h := Int.mul_le_mul_of_nonneg_right hG (show 0 ≤ (T:Int) by omega)
      omega
    have hj : 1 ≤ j ∧ j ≤ 2*(L:Int)+1 := by dsimp [j]; omega
    let D := (T:Int)*a j-(S:Int)*j
    have hsum1 : ((G+(g:Int)-1)*T+1) ≤ i₁+j := by dsimp [i₁,j]; grind
    have hsum2 : ((G+(g:Int)-1)*T+1) ≤ i₂+j := by dsimp [i₂,j]; grind
    have hwres : ∃ c' : Int, (S:Int)*w = (T:Int)*c'+k ∨ (S:Int)*w = (T:Int)*c'-k := by
      by_cases hh : r ≤ (T:Int)-r
      · have he : w=r := by dsimp [w]; omega
        exact ⟨c,Or.inl (by rw [he,hrEq])⟩
      · have he : w=(T:Int)-r := by dsimp [w]; omega
        exact ⟨(S:Int)-c,Or.inr (by rw [he]; grind)⟩
    obtain ⟨c',hres⟩ := hwres
    have lower : ((G+(g:Int)-1)*T+1)*k ≤ (T:Int)*((L:Int)-1) := by
      have h1 := hg i₁ j hi1.1 hi1.2 hj.1 hj.2
      have h2 := hg i₂ j hi2.1 hi2.2 hj.1 hj.2
      have id1 := grid_identity T S a b i₁ j
      have id2 := grid_identity T S a b i₂ j
      change (T:Int)*(i₁*a j+j*b i₁) = i₁*D+j*E i₁ at id1
      change (T:Int)*(i₂*a j+j*b i₂) = i₂*D+j*E i₂ at id2
      have hm1 := Int.mul_le_mul_of_nonneg_right hsum1 (show 0 ≤ k by omega)
      have hm2 := Int.mul_le_mul_of_nonneg_right hsum2 (show 0 ≤ k by omega)
      rcases hres with hres | hres
      · have e1 : E i₁ = k := by
          apply residue_unique T k (E i₁) (b i₁+(S:Int)*G+c') (by omega) hkpos (by omega)
            (eBound i₁ hi1.1 hi1.2)
          dsimp [E,i₁]; grind
        have e2 : E i₂ = -k := by
          apply residue_unique_neg T k (E i₂) (b i₂+(S:Int)*G-c') (by omega) hkpos (by omega)
            (eBound i₂ hi2.1 hi2.2)
          dsimp [E,i₂]; grind
        have hD : k ≤ D.natAbs := by
          apply residue_abs T k D (a j-(g:Int)*S+c') (by omega) hkpos (by omega)
          left; dsimp [D,j]; grind
        by_cases hp : 0 ≤ D
        · have h := positive_pair T ((L:Int)-1) i₁ j k D (E i₁) (i₁*a j+j*b i₁)
            (by omega) (by omega) (by omega) (by omega) e1 h1 id1
          omega
        · have h := negative_pair T ((L:Int)-1) i₂ j k D (E i₂) (i₂*a j+j*b i₂)
            (by omega) (by omega) (by omega) (by omega) e2 h2 id2
          omega
      · have e1 : E i₁ = -k := by
          apply residue_unique_neg T k (E i₁) (b i₁+(S:Int)*G+c') (by omega) hkpos (by omega)
            (eBound i₁ hi1.1 hi1.2)
          dsimp [E,i₁]; grind
        have e2 : E i₂ = k := by
          apply residue_unique T k (E i₂) (b i₂+(S:Int)*G-c') (by omega) hkpos (by omega)
            (eBound i₂ hi2.1 hi2.2)
          dsimp [E,i₂]; grind
        have hD : k ≤ D.natAbs := by
          apply residue_abs T k D (a j-(g:Int)*S+c') (by omega) hkpos (by omega)
          right; dsimp [D,j]; grind
        by_cases hp : 0 ≤ D
        · have h := positive_pair T ((L:Int)-1) i₂ j k D (E i₂) (i₂*a j+j*b i₂)
            (by omega) (by omega) (by omega) (by omega) e2 h2 id2
          omega
        · have h := negative_pair T ((L:Int)-1) i₁ j k D (E i₁) (i₁*a j+j*b i₁)
            (by omega) (by omega) (by omega) (by omega) e1 h1 id1
          omega
    have hl := Int.mul_le_mul_of_nonneg_left lower (show (0:Int) ≤ 4 by omega)
    have hid : 4*(((G+(g:Int)-1)*T+1)*k) - 4*((T:Int)*((L:Int)-1)) =
        ((g:Int)-3)*(T:Int)*((T:Int)-3)+2*(T:Int)-2 := by grind
    have hnonneg := Int.mul_nonneg (show 0 ≤ ((g:Int)-3)*(T:Int) by
        exact Int.mul_nonneg (by omega) (by omega)) (show 0 ≤ (T:Int)-3 by omega)
    omega

end SquareHeight.Mixed.RatioTwo

#print axioms SquareHeight.Mixed.RatioTwo.int_grid_iff
#print axioms SquareHeight.Mixed.RatioTwo.reduced_slope
#print axioms SquareHeight.Mixed.RatioTwo.odd_adjacent_no_grid
