import Classification

/-! Even larger height: necessity and sufficiency of the sharp threshold. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace SquareHeight.Mixed.RatioTwo
open SquareHeight SquareHeight.Mixed

theorem pos_weight (T d i j m k D E z : Int) (hT : 0 < T)
    (hi : 0 ≤ i) (hD : m ≤ D) (hE : E = k)
    (hz : z.natAbs ≤ d) (he : T*z=i*D+j*E) :
    i*m+j*k ≤ T*d := by
  have hb := Int.mul_le_mul_of_nonneg_left (show z ≤ d by omega) (show 0 ≤ T by omega)
  have hm := Int.mul_le_mul_of_nonneg_left hD hi
  rw [hE] at he
  omega

theorem neg_weight (T d i j m k D E z : Int) (hT : 0 < T)
    (hi : 0 ≤ i) (hD : D ≤ -m) (hE : E = -k)
    (hz : z.natAbs ≤ d) (he : T*z=i*D+j*E) :
    i*m+j*k ≤ T*d := by
  have hb := Int.mul_le_mul_of_nonneg_left (show -d ≤ z by omega) (show 0 ≤ T by omega)
  have hm := Int.mul_le_mul_of_nonneg_left hD hi
  rw [Int.mul_neg] at hb hm
  rw [hE,Int.mul_neg] at he
  omega

theorem even_strict_necessary (L H : Nat) (hL : 2 ≤ L) (hLH : L < H)
    (hf : GridFeasible H (2*L) (L-1)) : L%2=1 ∧ 4*H ≤ 5*L := by
  obtain ⟨a,b,_,htpos,htup,hgrid⟩ := (int_grid_iff (H := H) (J := 2*L)
    (d := L-1) (by omega) (by omega)).mp hf
  simp only [Int.natCast_mul] at htpos htup hgrid
  have hdcast : ((L-1:Nat):Int) = (L:Int)-1 := by omega
  rw [hdcast] at htup
  simp only [hdcast] at hgrid
  change 1 ≤ a (2*(L:Int)) at htpos
  change a (2*(L:Int)) ≤ (L:Int)-1 at htup
  change ∀ i j : Int, 1 ≤ i → i ≤ (H:Int) → 1 ≤ j → j ≤ 2*(L:Int) →
      (i*a j+j*b i).natAbs ≤ (L:Int)-1 at hgrid
  let t := a (2*(L:Int))
  have ht0 : 1 ≤ t := htpos
  have htL : t ≤ (L:Int)-1 := htup
  have htop := hgrid L (2*(L:Int)) (by omega) (by omega) (by omega) (by omega)
  change ((L:Int)*t+2*(L:Int)*b L).natAbs ≤ (L:Int)-1 at htop
  have he : (L:Int)*t+2*(L:Int)*b L = (L:Int)*(t+2*b L) := by grind
  rw [he] at htop
  have heven : t+2*b L=0 := by apply short_multiple (x := (L:Int)); omega
  let s := t.toNat/2
  have ht : t=2*(s:Int) := by dsimp [s]; omega
  have hs : 0 < s := by omega
  have hsL : 2*s < L := by omega
  obtain ⟨g,S,T,hg,hS,hST,hc,hsEq,hLEq⟩ := reduced_slope s L hs hsL
  have hL' : (L:Int)=(g:Int)*(T:Int) := by exact_mod_cast hLEq
  have ht' : a (2*(L:Int))=2*(g:Int)*S := by
    change t=_
    rw [ht]
    exact_mod_cast (show 2*s=2*g*S by rw [hsEq]; grind)
  obtain ⟨hTodd,hbound⟩ := ratio_scaled_bound S T hc hS hST g L ((L:Int)-1) (by omega)
    hL' (by omega) a b ht'
    (fun i j hi hil hj hjl => hgrid i j hi (by omega) hj hjl)
  have hT3 : 3 ≤ T := by omega
  have hequiv : (3*(g:Int)-1)*((T:Int)-1) =
      2*(L:Int)-2+((g:Int)-1)*((T:Int)-3) := by grind
  rw [hequiv] at hbound
  have hcases : g=1 ∨ T=3 := by
    by_cases hg1 : g=1
    · exact Or.inl hg1
    · right
      apply Classical.byContradiction
      intro hn
      have hp := Int.mul_pos (show (0:Int)<(g:Int)-1 by omega) (show (0:Int)<(T:Int)-3 by omega)
      omega
  let E := fun i : Int => (T:Int)*b i+(S:Int)*i
  let D := fun j : Int => (T:Int)*a j-(S:Int)*j
  have eBound (i : Int) (hi : 1 ≤ i) (hiH : i ≤ (H:Int)) :
      -(T:Int)<2*E i ∧ 2*E i<(T:Int) :=
    scaled_column T S (2*(g:Int)) H (2*(L:Int)) ((L:Int)-1)
      (by omega) (by grind) (by omega) a b ht' hgrid (by omega) i hi hiH
  have id (i j : Int) : (T:Int)*(i*a j+j*b i)=i*D j+j*E i :=
    grid_identity T S a b i j
  have hTne : T≠3 := by
    intro hT
    have hSone : S=1 := by omega
    let i₁ := (L:Int)+1
    let i₂ := (L:Int)-1
    let j := 2*(L:Int)-1
    have hi1 : 1 ≤ i₁ ∧ i₁ ≤ (H:Int) := by dsimp [i₁]; omega
    have hi2 : 1 ≤ i₂ ∧ i₂ ≤ (H:Int) := by dsimp [i₂]; omega
    have hj : 1 ≤ j ∧ j ≤ 2*(L:Int) := by dsimp [j]; omega
    have e1 : E i₁=1 := by
      apply residue_unique T 1 (E i₁) (b i₁+g) (by omega) (by omega) (by omega)
        (eBound i₁ hi1.1 hi1.2)
      dsimp [E,i₁]
      simp [hSone,hT] at *
      omega
    have e2 : E i₂= -1 := by
      apply residue_unique_neg T 1 (E i₂) (b i₂+g) (by omega) (by omega) (by omega)
        (eBound i₂ hi2.1 hi2.2)
      dsimp [E,i₂]
      simp [hSone,hT] at *
      omega
    have hD : (1:Int) ≤ (D j).natAbs := by
      apply residue_abs T 1 (D j) (a j-2*g) (by omega) (by omega) (by omega)
      left
      dsimp [D,j]
      simp [hSone,hT] at *
      omega
    by_cases hp : 0 ≤ D j
    · have hh := positive_pair T ((L:Int)-1) i₁ j 1 (D j) (E i₁) (i₁*a j+j*b i₁)
        (by omega) (by omega) (by omega) (by omega) e1
        (hgrid i₁ j hi1.1 hi1.2 hj.1 hj.2) (id i₁ j)
      rw [hT] at hh
      dsimp [i₁,j] at hh
      omega
    · have hh := negative_pair T ((L:Int)-1) i₂ j 1 (D j) (E i₂) (i₂*a j+j*b i₂)
        (by omega) (by omega) (by omega) (by omega) e2
        (hgrid i₂ j hi2.1 hi2.2 hj.1 hj.2) (id i₂ j)
      rw [hT] at hh
      dsimp [i₂,j] at hh
      omega
  have hg1 : g=1 := hcases.resolve_right hTne
  have hLT : L=T := by simpa [hg1] using hLEq
  have hLodd : L%2=1 := by omega
  refine ⟨hLodd,?_⟩
  let k : Int := ((T:Int)-1)/2
  have hk : 2*k=(T:Int)-1 := by dsimp [k]; omega
  have hkpos : 0<k := by omega
  obtain ⟨r,c,hr,hrT,hrEq⟩ := residue_exists S T hc k hkpos (by omega)
  let i₂ := (L:Int)-r
  let j₀ := 2*(L:Int)-1
  have hrH : r ≤ (H:Int) := by omega
  have hi2 : 1 ≤ i₂ ∧ i₂ ≤ (H:Int) := by dsimp [i₂]; omega
  have hj0 : 1 ≤ j₀ ∧ j₀ ≤ 2*(L:Int) := by dsimp [j₀]; omega
  have e1 : E r=k := by
    apply residue_unique T k (E r) (b r+c) (by omega) hkpos (by omega) (eBound r hr hrH)
    dsimp [E]; grind
  have e2 : E i₂= -k := by
    apply residue_unique_neg T k (E i₂) (b i₂+S-c) (by omega) hkpos (by omega) (eBound i₂ hi2.1 hi2.2)
    dsimp [E,i₂]
    grind
  have hDrep : D j₀ = (T:Int)*(a j₀-2*(S:Int))+S := by dsimp [D,j₀]; grind
  have hDpos : (S:Int) ≤ D j₀ := by
    by_cases hp : 0≤a j₀-2*(S:Int)
    · have hm := Int.mul_nonneg (show 0≤(T:Int) by omega) hp
      omega
    · have hm := Int.mul_le_mul_of_nonneg_left (show a j₀-2*(S:Int)≤ -1 by omega)
        (show 0≤(T:Int) by omega)
      have hh := neg_weight T ((L:Int)-1) i₂ j₀ ((T:Int)-S) k (D j₀) (E i₂) (i₂*a j₀+j₀*b i₂)
        (by omega) (by omega) (by omega) e2 (hgrid i₂ j₀ hi2.1 hi2.2 hj0.1 hj0.2) (id i₂ j₀)
      have hm1 := Int.mul_le_mul_of_nonneg_right hi2.1 (show 0≤(T:Int)-S by omega)
      have hrel : (T:Int)*((L:Int)-1)-j₀*k=k := by dsimp [j₀]; grind
      omega
  have hh := pos_weight T ((L:Int)-1) r j₀ S k (D j₀) (E r) (r*a j₀+j₀*b r)
    (by omega) (by omega) hDpos e1 (hgrid r j₀ hr hrH hj0.1 hj0.2) (id r j₀)
  have hrel : (T:Int)*((L:Int)-1)-j₀*k=k := by dsimp [j₀]; grind
  have hrsle : r*(S:Int)≤k := by omega
  have hrS : r*(S:Int)=k := by
    by_cases hp : 0≤c
    · have hm := Int.mul_nonneg (show 0≤(T:Int) by omega) hp
      have heq : r*(S:Int)=(S:Int)*r := Int.mul_comm _ _
      omega
    · have hm := Int.mul_le_mul_of_nonneg_left (show c≤ -1 by omega) (show 0≤(T:Int) by omega)
      have hpos := Int.mul_nonneg (show 0≤(S:Int) by omega) (show 0≤r by omega)
      omega
  have hHr : (H:Int)<(L:Int)+r := by
    apply Classical.byContradiction
    intro hn
    let i := (L:Int)+r
    have hi : 1≤i ∧ i≤(H:Int) := by dsimp [i]; omega
    have ei : E i=k := by
      apply residue_unique T k (E i) (b i+S+c) (by omega) hkpos (by omega) (eBound i hi.1 hi.2)
      dsimp [E,i]; grind
    have hh := pos_weight T ((L:Int)-1) i j₀ S k (D j₀) (E i) (i*a j₀+j₀*b i)
      (by omega) (by omega) hDpos ei (hgrid i j₀ hi.1 hi.2 hj0.1 hj0.2) (id i j₀)
    have hpos := Int.mul_pos (show 0<(L:Int) by omega) (show 0<(S:Int) by omega)
    have hmul : i*(S:Int)=(L:Int)*S+k := by dsimp [i]; grind
    omega
  by_cases hSone : S=1
  · have hrk : r=k := by simpa [hSone] using hrS
    let j₁ := 2*(L:Int)-k
    have hj1 : 1≤j₁ ∧ j₁≤2*(L:Int) := by dsimp [j₁]; omega
    have hdrep : D j₁=(T:Int)*(a j₁-2)+k := by
      dsimp [D,j₁]
      rw [hSone]
      grind
    have hdpos : k≤D j₁ := by
      by_cases hp : 0≤a j₁-2
      · have hm := Int.mul_nonneg (show 0≤(T:Int) by omega) hp
        omega
      · have hm := Int.mul_le_mul_of_nonneg_left (show a j₁-2≤ -1 by omega) (show 0≤(T:Int) by omega)
        have hh := neg_weight T ((L:Int)-1) i₂ j₁ ((T:Int)-k) k (D j₁) (E i₂) (i₂*a j₁+j₁*b i₂)
          (by omega) (by omega) (by omega) e2 (hgrid i₂ j₁ hi2.1 hi2.2 hj1.1 hj1.2) (id i₂ j₁)
        have hcalc : i₂*((T:Int)-k)+j₁*k = (T:Int)*(L:Int) := by dsimp [i₂,j₁]; grind
        have hpos : 0<(T:Int) := by omega
        rw [hcalc] at hh
        have := Int.le_of_mul_le_mul_left hh hpos
        omega
    let x := (H:Int)-(L:Int)
    have hx : 1≤x ∧ x<k := by dsimp [x]; omega
    have eH : E H=x := by
      apply residue_unique T x (E H) (b H+1) (by omega) (by omega) (by omega)
        (eBound H (by omega) (by omega))
      dsimp [E,x]
      rw [hSone]
      grind
    have hh := pos_weight T ((L:Int)-1) H j₁ k x (D j₁) (E H) ((H:Int)*a j₁+j₁*b H)
      (by omega) (by omega) hdpos eH (hgrid H j₁ (by omega) (by omega) hj1.1 hj1.2) (id H j₁)
    have hcalc : (H:Int)*k+j₁*x=(T:Int)*(k+2*x) := by dsimp [j₁,x]; grind
    rw [hcalc] at hh
    have hh' := Int.le_of_mul_le_mul_left hh (show 0<(T:Int) by omega)
    dsimp [x] at hh'
    omega
  · have hm := Int.mul_le_mul_of_nonneg_left (show (2:Int)≤S by omega) (show 0≤r by omega)
    omega

-- A slope 1/L attains the unit gap up to the sharp threshold.
theorem even_odd_sufficient (L H : Nat) (hL : 2 ≤ L) (hodd : L%2=1)
    (hLH : L≤H) (hth : 4*H≤5*L) :
    GridFeasible H (2*L) (L-1) := by
  apply (int_grid_iff (H := H) (J := 2*L) (d := L-1) (by omega) (by omega)).mpr
  let k : Int := ((L:Int)-1)/2
  have hk : 2*k=(L:Int)-1 := by dsimp [k]; omega
  let a : Int → Int := fun j : Int => if j≤k then 0 else if j≤(L:Int)+k then 1 else 2
  let b := fun i : Int => if i≤k then 0 else -1
  refine ⟨a,b,?_,?_,?_,?_⟩
  · dsimp [b]
    split <;> omega
  · dsimp [a]
    split <;> omega
  · dsimp [a]
    split <;> omega
  · intro i j hi hiH hj hjJ
    by_cases h0 : j≤k
    · by_cases h1 : i≤k
      · simp [a,b,h0,h1]
      · simp only [a,b,h0,h1,ite_true,ite_false,Int.mul_zero,Int.zero_add,Int.mul_neg,Int.mul_one,Int.natAbs_neg]
        omega
    · by_cases h2 : j≤(L:Int)+k
      · by_cases h1 : i≤k
        · simp [a,b,h0,h2,h1]
          omega
        · simp [a,b,h0,h2,h1]
          omega
      · by_cases h1 : i≤k
        · simp [a,b,h0,h2,h1]
          omega
        · simp [a,b,h0,h2,h1]
          omega

end SquareHeight.Mixed.RatioTwo

#print axioms SquareHeight.Mixed.RatioTwo.even_strict_necessary
#print axioms SquareHeight.Mixed.RatioTwo.even_odd_sufficient
