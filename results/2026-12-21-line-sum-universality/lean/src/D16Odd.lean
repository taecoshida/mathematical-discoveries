import D15Dimension

namespace GQ.Free
open GQ.Star
variable {q d V : ℕ} {G : Type*} [AddCommGroup G]

/-- Iterated integer rounding in the slice bound. -/
def sliceBound (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => q * sliceBound q d / 2

private def prepend (t : Fin q) (x : Grid q (Fin d)) : Grid q (Fin (d+1)) :=
  Fin.cons t x

private theorem slice_lines {f : Grid q (Fin (d+1)) → G} (hf : Lines f) (t : Fin q) :
    Lines (fun x : Grid q (Fin d) => f (prepend t x)) := by
  intro i x
  have e (a : Fin q) : prepend t (Function.update x i a) =
      Function.update (prepend t x) i.succ a := by
    funext j
    cases j using Fin.cases with
    | zero => simp [prepend,Function.update_of_ne (Ne.symm i.succ_ne_zero)]
    | succ j =>
      by_cases h : j = i
      · subst j; simp [prepend]
      · simp [prepend,h]
  simpa only [e] using (show (∑ a, f (Function.update (prepend t x) i.succ a)) = 0
    from hf _ _)

theorem disjoint_slice_bound (s : Finset (Fin V)) (f : Fin V → Grid q (Fin d) → G)
    (hl : ∀ v, Lines (f v)) (hn : ∀ v ∈ s, f v ≠ 0)
    (hd : ∀ i j x, f i x ≠ 0 → f j x ≠ 0 → i = j) :
    s.card ≤ sliceBound q d := by
  classical
  induction d generalizing s with
  | zero =>
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨x,hx⟩ := Function.ne_iff.mp (hn i hi)
    obtain ⟨y,hy⟩ := Function.ne_iff.mp (hn j hj)
    have e : x = y := funext fun k => Fin.elim0 k
    subst y
    exact hd i j x hx hy
  | succ d ih =>
    let g (t : Fin q) (v : Fin V) (x : Grid q (Fin d)) := f v (prepend t x)
    have upper (t : Fin q) :
        (s.filter fun v => g t v ≠ 0).card ≤ sliceBound q d :=
      ih _ (g t) (fun v => slice_lines (hl v) t)
        (fun _ h => (Finset.mem_filter.mp h).2) (fun i j x => hd i j (prepend t x))
    have lower (v : Fin V) (hv : v ∈ s) :
        2 ≤ (Finset.univ.filter fun t => g t v ≠ 0).card := by
      have mem (x : Grid q (Fin (d+1))) (hx : f v x ≠ 0) :
          x 0 ∈ Finset.univ.filter fun t => g t v ≠ 0 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => hx ?_⟩
        simpa [g,prepend] using congrFun h (Fin.tail x)
      obtain ⟨x,hx⟩ := Function.ne_iff.mp (hn v hv)
      obtain ⟨y,hy,he⟩ := (hl v).change_set (x := x) hx {0}
      exact Finset.one_lt_card.mpr ⟨_,mem y hy,_,mem x hx,(he 0).mpr (by simp)⟩
    rw [sliceBound,Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    calc
      s.card * 2 = ∑ _ ∈ s, 2 := by simp
      _ ≤ ∑ v ∈ s, (Finset.univ.filter fun t => g t v ≠ 0).card := Finset.sum_le_sum lower
      _ = ∑ t, (s.filter fun v => g t v ≠ 0).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
      _ ≤ ∑ _ : Fin q, sliceBound q d := Finset.sum_le_sum fun t _ => upper t
      _ = _ := by simp
theorem feasible_slice_bound [Nontrivial G] (h : Feasible q d V G) : V ≤ sliceBound q d := by
  obtain ⟨f,hl,hr,hs⟩ := h
  obtain ⟨a,ha⟩ := exists_ne (0 : G)
  let e (i j : Fin V) := if j = i then a else 0
  rw [← Fintype.card_fin V, ← Finset.card_univ]
  apply disjoint_slice_bound Finset.univ (fun i => f (e i)) (fun i => hl _)
  · intro i _ hh
    obtain ⟨x,hx⟩ := hr i
    simpa [hx,e,ha] using congrFun hh x
  · intro i j x hi hj
    rcases hs x with hz|⟨v,hv|hv⟩
    · exact (hi (hz _)).elim
    · simp [hv,e,ha] at hi hj
      exact hi.symm.trans hj
    · simp [hv,e,ha] at hi hj
      exact hi.symm.trans hj

theorem feasible_three_iff [Nontrivial G] : Feasible 3 d V G ↔ V ≤ 1 := by
  have e : sliceBound 3 d = 1 := by
    induction d with
    | zero => rfl
    | succ d ih => rw [sliceBound,ih]
  exact ⟨fun h => e ▸ feasible_slice_bound h,fun h => feasible_of_le (by simpa using h)⟩

/-- Any packing of binary boxes gives a signed-copy encoding. -/
theorem feasible_boxes (l h : Fin V → Grid q (Fin d))
    (hne : ∀ v i, l v i ≠ h v i)
    (hd : ∀ x : Grid q (Fin d), ∀ v w,
      (∀ i, x i = l v i ∨ x i = h v i) →
      (∀ i, x i = l w i ∨ x i = h w i) → v = w) : Feasible q d V G := by
  let b (v : Fin V) (x : Grid q (Fin d)) : ℤ := box (l v) (h v) x
  let f (y : Fin V → G) (x : Grid q (Fin d)) := ∑ v, b v x • y v
  have mem {v x} (hv : b v x ≠ 0) (i : Fin d) : x i = l v i ∨ x i = h v i := by
    by_contra! he
    exact hv (box_zero.mpr ⟨i,he⟩)
  have single {v x} (hv : b v x ≠ 0) (y : Fin V → G) : f y x = b v x • y v := by
    apply Finset.sum_eq_single v _ (by simp)
    intro w _ hw
    have e : b w x = 0 := by by_contra H; exact hw (hd x w v (mem H) (mem hv))
    simp [e]
  refine ⟨f,?_,?_,?_⟩
  · intro y i x
    unfold f b
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro v _
    rw [← Finset.sum_smul,box_lines (R := ℤ) _ _ (hne v) i x,zero_smul]
  · intro v
    refine ⟨l v,fun y => ?_⟩
    rw [single (v := v) (by simp [b])]
    simp [b]
  · intro x
    by_cases H : ∃ v, b v x ≠ 0
    · obtain ⟨v,hv⟩ := H
      have ha : |b v x| = 1 := (box_abs _ _ _).resolve_left hv
      rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp ha with e|e
      · exact .inr ⟨v,.inl fun y => by simp [single hv,e]⟩
      · exact .inr ⟨v,.inr fun y => by simp [single hv,e]⟩
    · push Not at H
      exact .inl fun y => by simp [f,H]

private theorem short_eq {a b : ℕ} (e : a % q = b % q) (h : a < b + q)
    (h' : b < a + q) : a = b := by
  have ea := Nat.mod_add_div a q
  have eb := Nat.mod_add_div b q
  rcases lt_trichotomy (a/q) (b/q) with l|l|l
  · have t := Nat.mul_le_mul_left q (show a/q+1 ≤ b/q from l)
    rw [Nat.mul_add, Nat.mul_one] at t
    omega
  · rw [l] at ea
    omega
  · have t := Nat.mul_le_mul_left q (show b/q+1 ≤ a/q from l)
    rw [Nat.mul_add, Nat.mul_one] at t
    omega

private theorem ordered_rect {m u v : ℕ} (hm : 0 < m) (hq : 2*m < q)
    (huv : u ≤ v) (hv : 2*v+1 < q*m)
    {r s a b : ℕ} (hr : r ≤ 1) (hs : s ≤ 1) (ha : a ≤ 1) (hb : b ≤ 1)
    (er : (2*u/m+r)%q = (2*v/m+s)%q)
    (ec : (2*u+a)%q = (2*v+b)%q) : u = v := by
  have hu' : 2*u/m < q := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
  have hv' : 2*v/m < q := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
  have t := Nat.mul_div_le (2*u) m
  have t' := Nat.lt_mul_div_succ (2*v) hm
  have dich : 2*v/m ≤ 2*u/m+1 ∨ (2*u/m = 0 ∧ 2*v/m+1 = q) := by
    by_cases h : 2*v/m+s < q
    · rw [Nat.mod_eq_of_lt h] at er
      by_cases k : 2*u/m+r < q
      · rw [Nat.mod_eq_of_lt k] at er; omega
      · omega
    · rw [show 2*v/m+s = q by omega,Nat.mod_self] at er
      by_cases k : 2*u/m+r < q
      · rw [Nat.mod_eq_of_lt k] at er
        exact Or.inr ⟨Nat.eq_zero_of_le_zero ((Nat.le_add_right _ _).trans er.le),
          le_antisymm hv' ((Nat.le_of_not_gt h).trans (Nat.add_le_add_left hs _))⟩
      · omega
  rcases dich with H|⟨H,K⟩
  · have L := Nat.mul_le_mul_left m H
    rw [Nat.mul_add,Nat.mul_one] at L t'
    have := short_eq ec (by omega) (by omega)
    omega
  · have lo := Nat.mul_div_le (2*v) m
    have hi := Nat.lt_mul_div_succ (2*u) hm
    rw [H,zero_add,Nat.mul_one] at hi
    have E : m * (2*v/m) + m = q*m := by rw [Nat.mul_comm q m, ← K, Nat.mul_add, Nat.mul_one]
    have e : (2*u+a+q*m)%q = (2*v+b)%q := by rw [Nat.add_mul_mod_self_left,ec]
    have := short_eq e (by omega) (by omega)
    omega

/-- A cyclic packing. The two endpoints in each axis are consecutive
modulo q, with starting coordinates floor(2v/m) and 2v. -/
theorem feasible_rectangles {m : ℕ} (hm : 0 < m) (hq : 2*m < q)
    (h : V ≤ q*m/2) : Feasible q 2 V G := by
  have pos : 0 < q := by omega
  let z (v : Fin V) (i : Fin 2) := if i = 0 then 2*v.val/m else 2*v.val
  let L (v : Fin V) (i : Fin 2) : Fin q := ⟨z v i % q,Nat.mod_lt _ pos⟩
  let H (v : Fin V) (i : Fin 2) : Fin q := ⟨(z v i+1) % q,Nat.mod_lt _ pos⟩
  apply feasible_boxes L H
  · intro v i e
    have E : z v i % q = (z v i+1) % q := congrArg Fin.val e
    have := short_eq E (by omega) (by omega)
    omega
  · intro x
    let P (v : Fin V) := ∀ i, x i = L v i ∨ x i = H v i
    have rep (v : Fin V) (hv : P v) (i : Fin 2) :
        ∃ a : ℕ, a ≤ 1 ∧ (x i).val = (z v i + a)%q := by
      rcases hv i with e|e
      · exact ⟨0,by decide,congrArg Fin.val e⟩
      · exact ⟨1,by decide,congrArg Fin.val e⟩
    have aux (u v : Fin V) (hu : P u) (hv : P v) (le : u.val ≤ v.val) : u = v := by
      obtain ⟨r,hr,er⟩ := rep u hu 0
      obtain ⟨s,hs,es⟩ := rep v hv 0
      obtain ⟨a,ha,ea⟩ := rep u hu 1
      obtain ⟨b,hb,eb⟩ := rep v hv 1
      exact Fin.ext (ordered_rect hm hq le (by omega) hr hs ha hb
        (by simpa [z] using er.symm.trans es) (by simpa [z] using ea.symm.trans eb))
    intro u v hu hv
    rcases le_total u.val v.val with le | le
    · exact aux u v hu hv le
    · exact (aux v u hv hu le).symm

theorem feasible_odd_two_iff [Nontrivial G] (hq : 3 ≤ q) (ho : q % 2 = 1) :
    Feasible q 2 V G ↔ V ≤ q*(q/2)/2 := by
  constructor
  · intro h
    simpa [sliceBound] using feasible_slice_bound h
  · exact feasible_rectangles (by omega) (by omega)

#print axioms feasible_odd_two_iff
#print axioms feasible_three_iff
#print axioms feasible_slice_bound
end GQ.Free
