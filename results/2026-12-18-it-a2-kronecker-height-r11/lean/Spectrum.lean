import IT_A2_Blind
/-!
  Post-freeze extension: for the SAME specified dimensions every allowed
  square height is attained. The original file is imported unmodified.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SquareHeight.Spectrum
variable {I : Type} {H K L i d : Nat}

-- The prefix adds P₁,…,Pᵣ to the equation Z+Qᵢ=0.
def start (H i : Nat) : Nat → Vec (Col H)
  | 0 => pair (Z H) (Q H i)
  | r+1 => fun j => start H i r j + delta (P H (r+1)) j

theorem start_zero {r k : Nat} (hi : 1 ≤ i) (hi' : i ≤ H)
    (hr : r < k) (hk : k ≤ H) : start H i r (P H k) = 0 := by
  induction r with
  | zero =>
    have hz : Z H ≠ P H k := by
      simp only [ne_eq, Fin.ext_iff]; omega
    have hq : Q H i ≠ P H k := by
      simp only [ne_eq, Fin.ext_iff]; omega
    simp [start, pair, delta, hz, hq]
  | succ r ih =>
    have hn : P H (r+1) ≠ P H k := by
      simp only [ne_eq, Fin.ext_iff]; omega
    simp only [start, ih (by omega)]
    simp [delta, hn]

theorem start_binary {r : Nat} (hi : 1 ≤ i) (hi' : i ≤ H)
    (hr : r ≤ H) (j : Col H) : start H i r j = 0 ∨ start H i r j = 1 := by
  induction r with
  | zero =>
    rw [start]
    apply binary_pair
    simp only [ne_eq, Fin.ext_iff]; omega
  | succ r ih =>
    by_cases he : P H (r+1) = j
    · subst j
      simp only [start, start_zero hi hi' (Nat.lt_succ_self _) hr]
      simp [delta]
    · rw [start]
      simpa [delta, he] using ih (by omega)

def dot (a x : Vec (Col H)) := fs (fun j => a j * x j)
theorem start_dot {r : Nat} (x : Vec (Col H))
    (hu : ∀ t, 1 ≤ t → t ≤ r → x (P H t) = x (Z H)) :
    dot (start H i r) x = x (Z H) + x (Q H i) + (r:Int)*x (Z H) := by
  unfold dot
  induction r with
  | zero => simp only [start, dot_pair]; simp
  | succ r ih =>
    have e := ih (fun t h1 h2 => hu t h1 (by omega))
    simp only [start, Int.add_mul, s_add, dot_delta]
    rw [e, hu (r+1) (by omega) (by omega)]
    simp only [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    omega

def lowerRow (H L i : Nat) : Vec (Col H) :=
  if i < L then pair (Z H) (Q H i)
  else if i = L then start H i (i-1)
  else triple (Z H) (Q H i) (P H (i-1))

def matrix (H L : Nat) : Mat (2*H) (2*H+1) := fun r =>
  if r.val < H then firstRow H (r.val+1) else lowerRow H L (r.val+1-H)

theorem binary (H L : Nat) : Binary (matrix H L) := by
  intro r j
  unfold matrix
  split
  · apply binary_pair
    simp only [ne_eq, Fin.ext_iff]; omega
  · unfold lowerRow
    split
    · apply binary_pair
      simp only [ne_eq, Fin.ext_iff]; omega
    · split
      · exact start_binary (by omega) (by omega) (by omega) j
      · apply binary_triple <;> simp only [ne_eq, Fin.ext_iff] <;> omega

def weight (L i : Nat) : Int := if i < L then 1 else (i:Int)
def step (L i : Nat) : Int := if i < L then 0 else 1

theorem rows {x : Vec (Col H)} (hx : ker (matrix H L) x)
    (hi : 1 ≤ i) (hh : i ≤ H) :
    x (P H i) + x (Q H i) = 0 ∧ dot (lowerRow H L i) x = 0 := by
  have h1 := hx ⟨i-1,by omega⟩
  have h2 := hx ⟨H+i-1,by omega⟩
  constructor
  · have a : i-1 < H := by omega
    simpa only [act,matrix,ite_eq_left a,Nat.sub_add_cancel hi,firstRow,dot_pair] using h1
  · have a : ¬ H+i-1 < H := by omega
    have b : H+i-1+1-H=i := by omega
    simpa only [act,matrix,ite_eq_right a,b,dot] using h2

theorem lower_dot (hL : 1 ≤ L) {x : Vec (Col H)}
    (hi : 1 ≤ i) (hu : ∀ k, 1 ≤ k → k < i → x (P H k) = weight L k * x (Z H)) :
    dot (lowerRow H L i) x = weight L i * x (Z H) + x (Q H i) := by
  unfold lowerRow weight
  split
  · simp only [dot,dot_pair,Int.one_mul]
  · split
    · have hu' (t) (a : 1 ≤ t) (b : t ≤ i-1) : x (P H t) = x (Z H) := by
        rw [hu t a (by omega),weight,ite_eq_left (show t < L by omega),Int.one_mul]
      rw [start_dot x hu']
      have e : ((i-1:Nat):Int) = (i:Int)-1 := by omega
      rw [e, Int.sub_mul, Int.one_mul]
      omega
    · have e : ¬ i-1 < L := by omega
      simp only [dot,dot_triple]
      rw [hu (i-1) (by omega) (by omega), weight, ite_eq_right e]
      have ee : ((i-1:Nat):Int) = (i:Int)-1 := by omega
      rw [ee, Int.sub_mul,Int.one_mul]
      omega

theorem weighted {x : Vec (Col H)} (hx : ker (matrix H L) x) (hL : 1 ≤ L)
    (hi : 1 ≤ i) (hh : i ≤ H) : x (P H i) = weight L i * x (Z H) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    obtain ⟨a,b⟩ := rows hx hi hh
    rw [lower_dot hL hi (fun k h1 h2 => ih k h2 h1 (by omega))] at b
    omega

def fill (H : Nat) (f : Nat → Int) (c : Int) : Vec (Col H) := fun j =>
  if j.val < H then f (j.val+1) else if j.val < 2*H then - f (j.val+1-H) else c
theorem fill_P (f : Nat → Int) (c : Int) (hi : 1 ≤ i) (hh : i ≤ H) :
    fill H f c (P H i) = f i := by
  simp only [fill]
  rw [ite_eq_left (show min (i-1) (2*H) < H by omega),
      show min (i-1) (2*H)+1 = i by omega]
theorem fill_Q (f : Nat → Int) (c : Int) (hi : 1 ≤ i) (hh : i ≤ H) :
    fill H f c (Q H i) = -f i := by
  simp only [fill]
  rw [ite_eq_right (show ¬ min (H+i-1) (2*H) < H by omega),
      ite_eq_left (show min (H+i-1) (2*H) < 2*H by omega),
      show min (H+i-1) (2*H)+1-H = i by omega]
theorem fill_Z (f : Nat → Int) (c : Int) : fill H f c (Z H) = c := by
  simp only [fill]
  rw [ite_eq_right (show ¬ min (2*H) (2*H) < H by omega),
      ite_eq_right (show ¬ min (2*H) (2*H) < 2*H by omega)]
abbrev U (H L : Nat) := fill H (weight L) 1
abbrev V (H L : Nat) := fill H (step L) 0

theorem mem (H : Nat) (hL : 1 ≤ L) : ker (matrix H L) (U H L) := by
  intro r
  unfold act matrix U
  split
  · unfold firstRow
    rw [dot_pair,fill_P _ _ (by omega) (by omega),fill_Q _ _ (by omega) (by omega)]
    omega
  · let i := r.val+1-H
    have hi : 1 ≤ i := by dsimp [i]; omega
    have hh : i ≤ H := by dsimp [i]; omega
    change dot (lowerRow H L i) (U H L) = 0
    rw [lower_dot hL hi]
    · unfold U
      rw [fill_Z, Int.mul_one, fill_Q _ _ hi hh]
      omega
    · intro k hk hi'
      unfold U
      rw [fill_P _ _ hk (by omega), fill_Z, Int.mul_one]

theorem generated (H : Nat) (hL : 1 ≤ L) :
    Generated (matrix H L) (U H L) (Z H) := by
  intro x hx j
  unfold U
  rcases cols_cover j with ⟨i,hi,hh,rfl⟩ | ⟨i,hi,hh,rfl⟩ | rfl
  · rw [fill_P _ _ hi hh]
    exact weighted hx hL hi hh
  · rw [fill_Q _ _ hi hh,Int.neg_mul]
    have := (rows hx hi hh).1
    have := weighted hx hL hi hh
    omega
  · rw [fill_Z,Int.one_mul]

theorem base_height (hL : 1 ≤ L) (hHL : L ≤ H) :
    IsHeight (ker (matrix H L)) H := by
  have hn : NZ (U H L) := ⟨Z H, by unfold U; rw [fill_Z]; decide⟩
  have hb : Bdd (U H L) H := by
    intro j
    unfold U
    rcases cols_cover j with ⟨i,hi,hh,rfl⟩ | ⟨i,hi,hh,rfl⟩ | rfl
    · rw [fill_P _ _ hi hh]; unfold weight; split <;> omega
    · rw [fill_Q _ _ hi hh]; unfold weight; split <;> omega
    · rw [fill_Z]; omega
  refine ⟨⟨_,mem H hL,hn,hb⟩,?_⟩
  rintro b ⟨x,hx,⟨j,hj⟩,bd⟩
  have hz : x (Z H) ≠ 0 := by
    intro hz
    rw [generated H hL x hx j, hz, Int.mul_zero] at hj
    exact hj rfl
  have e := bd (P H H)
  rw [weighted hx hL (by omega) (Nat.le_refl _),weight,
      ite_eq_right (show ¬ H < L by omega),Int.natAbs_mul, Int.natAbs_natCast] at e
  have := Nat.mul_le_mul_left H (show 1 ≤ (x (Z H)).natAbs by omega)
  omega

def Shape (L H : Nat) (x y : Int) : Prop :=
  (y=0 ∧ x.natAbs=1) ∨ (y=1 ∧ (L:Int) ≤ x ∧ x ≤ (H:Int)) ∨
    (y= -1 ∧ -(H:Int) ≤ x ∧ x ≤ -(L:Int))

theorem shapes (H L : Nat) (j : Col H) : Shape L H (U H L j) (V H L j) := by
  unfold U V
  rcases cols_cover j with ⟨i,hi,hh,rfl⟩ | ⟨i,hi,hh,rfl⟩ | rfl
  · rw [fill_P _ _ hi hh,fill_P _ _ hi hh]
    unfold weight step Shape
    split <;> omega
  · rw [fill_Q _ _ hi hh,fill_Q _ _ hi hh]
    unfold weight step Shape
    split <;> omega
  · rw [fill_Z, fill_Z]; left; exact ⟨rfl,rfl⟩

theorem cross {x y z w : Int} (a : Shape L H x y) (b : Shape L H z w)
    (h1 : 1 ≤ K) (he : L+K=H) : (x*w-y*z).natAbs ≤ K := by
  rcases a with ⟨rfl,h⟩ | ⟨rfl,h,r⟩ | ⟨rfl,h,r⟩ <;>
    rcases b with ⟨rfl,h'⟩ | ⟨rfl,h',r'⟩ | ⟨rfl,h',r'⟩ <;>
    simp only [Int.mul_zero, Int.zero_mul, Int.mul_one, Int.one_mul,
      Int.mul_neg, Int.neg_mul] <;> omega

theorem upper (hL : 1 ≤ L) (h1 : 1 ≤ K) (he : L+K=H) :
    Attains (sqKer (matrix H L)) K := by
  refine ⟨wedge (U H L) (V H L),wedge_mem (mem H hL) _,⟨(Z H,P H H),?_⟩,
    fun p => cross (shapes H L p.1) (shapes H L p.2) h1 he⟩
  change U H L (Z H)*V H L (P H H) - V H L (Z H)*U H L (P H H) ≠ 0
  unfold U V
  rw [fill_Z,fill_Z,fill_P _ _ (by omega) (Nat.le_refl H),step,
    ite_eq_right (show ¬ H<L by omega),Int.zero_mul]
  decide

theorem short_block (hk2 : K ≤ H/2) {u a : Vec I} (J : Nat → I)
    (hu : ∀ k, k ≤ K → u (J k) = (H:Int) - (k:Int))
    (hb : Bdd (wedge u a) d) (hd : d < K) :
    ∀ x, wedge u a x = 0 := by
  have hp : u (J 0) = (H:Int) := by simpa using hu 0 (by omega)
  have hq : u (J 1) = (H:Int)-1 := by simpa using hu 1 (by omega)
  obtain ⟨v, he, hv⟩ := normalize (a := a) hp hq
  rw [he] at hb ⊢
  have hz : v (J 0) = 0 := by
    apply Classical.byContradiction
    intro ht
    have chain (k : Nat) (hk : k ≤ K) : v (J k) = v (J 0) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst k; exact hv.symm
        · have hu' : u (J (k+1)) = (H:Int) - (k:Int) - 1 := by
            rw [hu _ hk]; omega
          exact propagate hp (hu k (by omega)) hu' (by omega) (ih (by omega)) ht hb (by omega)
    have b := minor_top hp (hu K (Nat.le_refl _)) (chain _ (Nat.le_refl _)) hb
    have := Nat.mul_le_mul_left K (show 1 ≤ (v (J 0)).natAbs by omega)
    omega
  have allzero (i : I) : v i = 0 := by
    apply short_multiple (x := (H:Int))
    have b := hb (J 0,i)
    simp only [wedge,hp,hz,Int.zero_mul,Int.sub_zero] at b
    rw [Int.natAbs_natCast]
    omega
  intro x
  simp [wedge, allzero]

theorem short_lower {m n : Nat} (hk2 : K ≤ H/2) {A : Mat m n} {u : Vec (Fin n)} {z : Fin n}
    (hg : Generated A u z) (J : Nat → Fin n)
    (hu : ∀ k, k ≤ K → u (J k) = (H:Int) - (k:Int))
    (hx : Attains (sqKer A) d) : K ≤ d := by
  apply Classical.byContradiction
  intro h
  obtain ⟨X, hx, ⟨x,hx0⟩, hb⟩ := hx
  have hp : u (J 0) = (H:Int) := by simpa using hu 0 (by omega)
  obtain ⟨a,rfl⟩ := small_skew hg hp hx hb (by omega)
  exact hx0 (short_block hk2 J hu hb (by omega) x)


theorem square_height (h1 : 1 ≤ K) (hk : K ≤ H/2) :
    IsHeight (sqKer (matrix H (H-K))) K := by
  have hl : 1 ≤ H-K := by omega
  refine ⟨upper hl h1 (by omega),?_⟩
  intro d hx
  refine short_lower hk (generated H hl) (fun k => P H (H-k)) ?_ hx
  intro k le
  unfold U
  rw [fill_P _ _ (by omega) (by omega), weight,
    ite_eq_right (show ¬ H-k < H-K by omega)]
  omega

/-- Exact set of attainable heights, even at the dimensions in the question. -/
theorem spectrum (H K : Nat) (h2 : 2 ≤ H) :
    (∃ A : Mat (2*H) (2*H+1), Binary A ∧ IsHeight (ker A) H ∧
        IsHeight (sqKer A) K) ↔ 1 ≤ K ∧ K ≤ H/2 := by
  constructor
  · rintro ⟨A,_,ha,hk⟩
    exact ⟨height_positive hk, hk.2 _ (small_witness A ha h2)⟩
  · rintro ⟨h1,hk⟩
    exact ⟨matrix H (H-K), binary _ _, base_height (by omega) (by omega),
      square_height h1 hk⟩

end SquareHeight.Spectrum
open SquareHeight.Spectrum
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
#check spectrum
#print axioms spectrum
#print axioms base_height
#print axioms square_height
#print axioms short_lower

