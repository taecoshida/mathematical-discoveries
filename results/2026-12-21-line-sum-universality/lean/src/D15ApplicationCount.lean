import D15Application
import Mathlib.Data.ZMod.Basic
namespace GQ.Profile
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

theorem count_one (n d : ℕ) [NeZero n] :
    Nat.card {x : ZMod n // d • x = 0} = n.gcd d := by
  let a := n / n.gcd d
  have hn := NeZero.pos n
  have hg := Nat.gcd_pos_of_pos_left d hn
  have ha : a * n.gcd d = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n d)
  have hp : 0 < a := Nat.pos_of_mul_pos_right (ha.symm ▸ hn : 0 < a * n.gcd d)
  have law (x : ZMod n) : d • x = 0 ↔ a ∣ x.val := by
    rw [nsmul_eq_mul,← ZMod.natCast_zmod_val x,← Nat.cast_mul,ZMod.natCast_eq_zero_iff,
      ZMod.natCast_zmod_val]
    unfold a
    rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left n d) hg]
    constructor
    · intro h
      simpa only [Nat.gcd_mul_right,mul_comm] using
        (Nat.dvd_gcd (dvd_mul_right n x.val) h)
    · intro h
      exact h.trans (by simpa only [mul_comm] using
        (Nat.mul_dvd_mul (Nat.gcd_dvd_right n d) (dvd_refl x.val)))
  have lt (i : Fin (n.gcd d)) : a * i.val < n :=
    (Nat.mul_lt_mul_of_pos_left i.isLt hp).trans_eq ha
  let f : Fin (n.gcd d) → {x : ZMod n // d • x = 0} :=
    fun i => ⟨↑(a * i.val), (law _).mpr (by rw [ZMod.val_natCast_of_lt (lt i)]; exact dvd_mul_right _ _)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      have e : (↑(a*i.val) : ZMod n).val = (↑(a*j.val) : ZMod n).val :=
        congrArg (fun x => ZMod.val x.val) h
      rw [ZMod.val_natCast_of_lt (lt i),ZMod.val_natCast_of_lt (lt j)] at e
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp e)
    · rintro ⟨x,hx⟩
      obtain ⟨k,hk⟩ := (law x).mp hx
      have hl := x.val_lt
      rw [hk,← ha] at hl
      refine ⟨⟨k,Nat.lt_of_mul_lt_mul_left hl⟩,Subtype.ext ?_⟩
      change (↑(a*k) : ZMod n) = x
      rw [← hk,ZMod.natCast_zmod_val]
  rw [← Nat.card_congr (Equiv.ofBijective f hf),Nat.card_fin]

/-- A single mask realizes the prescribed count simultaneously for all
positive moduli, including composite moduli and all prime powers. -/
theorem modular_counts_D15 {q V : ℕ} (hq : 4 ≤ q) (d : Fin V → ℕ) :
    ∃ (D : ℕ) (M : Grid q (Fin D) → ℤ), ∀ (n : ℕ) [NeZero n],
      Nat.card (MaskSubmodule M (ZMod n)) = ∏ i, Nat.gcd n (d i) := by
  obtain ⟨D,M,r,_,_,h,_⟩ := matrix_universal_D14 hq (diag d)
  refine ⟨D,M,?_⟩
  intro n _
  let A := fun i => {x : ZMod n // d i • x = 0}
  have eqn (x : Fin V → ZMod n) : (∀ i, ∑ j, diag d i j • x j = 0) ↔
      ∀ i, d i • x i = 0 := by
    simp [diag,ite_smul]
  let y := fun (g : MaskSubmodule M (ZMod n)) (i : Fin V) => g.val (r i).val
  have law (g : MaskSubmodule M (ZMod n)) := (h _ (y g)).2 g.val g.property.1 g.property.2 rfl
  let f : MaskSubmodule M (ZMod n) → ∀ i, A i :=
    fun g i => ⟨y g i,(eqn _).mp (law g) i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have he : y a = y b := funext fun i => congrArg Subtype.val (congrFun hab i)
      exact Subtype.ext (((h _ (y a)).1.mp (law a)).unique
        ⟨a.property,rfl⟩ ⟨b.property,he.symm⟩)
    · intro z
      let x := fun i => (z i).val
      obtain ⟨g,⟨hg,hrg⟩,_⟩ := (h _ x).1.mp ((eqn x).mpr fun i => (z i).property)
      exact ⟨⟨g,hg⟩,funext fun i => Subtype.ext (congrFun hrg i)⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf),Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  exact count_one n (d i)

#print axioms modular_counts_D15
end GQ.Profile
