import GUniversal
namespace GQ

/-- Extra recovery data in all characteristics, on the same signed tile. -/
structure RingTile (q : ℕ) extends FullTile q where
  recoverA : ∀ (S : Type) [CommRing S] w (g : Cell q → S), Lines g → Q4.Supported (A w) g →
    ∃ y : Fin q → S, (∑ j, y j = 0) ∧ g = Agen S y
  recoverB : ∀ (S : Type) [CommRing S] (g : Cell q → S), Lines g → Q4.Supported B g →
    ∀ x, g x = g base * B x
  recoverC : ∀ (S : Type) [CommRing S] j (g : Cell q → S), Lines g → Q4.Supported (C j) g →
    ∀ x, g x = g (p j) * C j x

namespace Star
variable {q : ℕ} {S : Type} [CommRing S]
theorem cast_box_ring (a b x : Cell q) : ((box a b x : ℤ) : S) = box a b x := by
  simp [box,pair]

theorem signed_box_span_ring {I : Type*} [Fintype I] [DecidableEq I] (lo hi : Grid q I)
    (he : ∀ i, lo i ≠ hi i) (g : Grid q I → S) (hl : Lines g)
    (hs : Q4.Supported (box (R := ℤ) lo hi) g) (x : Grid q I) :
    g x = g lo * (box lo hi x : S) := by
  let f := fun y => g y - g lo * (box lo hi y : S)
  have hf : Lines f := by
    intro i y
    simp only [f, Finset.sum_sub_distrib, ← Finset.mul_sum, hl i y, box_lines (R := S) lo hi he i y, mul_zero, sub_zero]
  have hu (y : Grid q I) (i : I) (ha : y i ≠ lo i) (hb : y i ≠ hi i) : f y = 0 := by
    have e : (box lo hi y : ℤ) = 0 := box_zero.mpr ⟨i,ha,hb⟩
    have d : (box lo hi y : S) = 0 := by
      rw [← Function.update_eq_self i y,box_update,pair_else ha hb,zero_mul]
    simp [f, hs y e, d]
  have vanish (s : Finset I) (y : Grid q I) (hy : ∀ i ∉ s, y i = lo i) : f y = 0 := by
    induction s using Finset.induction_on generalizing y with
    | empty =>
      have h : y = lo := funext (fun i => hy i (by simp))
      simp [h,f]
    | @insert i s _ ih =>
      have h0 : f (Function.update y i (lo i)) = 0 := by
        apply ih
        intro a ha
        by_cases h : a = i
        · subst a; simp
        · rw [Function.update_of_ne h]
          exact hy a (by simp [h,ha])
      by_cases h : y i = lo i
      · rwa [← h, Function.update_eq_self] at h0
      by_cases h' : y i = hi i
      · have sum : ∑ t : Fin q, f (Function.update y i t) = 0 := by
          exact hf i y
        rw [Finset.sum_eq_single_of_mem (y i) (Finset.mem_univ _), Function.update_eq_self] at sum
        · exact sum
        · intro t _ ht
          by_cases htl : t = lo i
          · rwa [htl]
          · exact hu _ i (by simpa using htl) (by simpa [h'] using ht)
      · exact hu y i h h'
  exact sub_eq_zero.mp (vanish Finset.univ x (by simp))

end Star
open GQ.Star
variable {q : ℕ}

theorem ring_tile_exists (a b c d : Fin q) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : Nonempty (RingTile q) := by
  choose p r s hc hv hp hq hs using ports a b c d ab ac ad bc bd cd
  let lo : Cell q := fun _ => a
  let hi : Cell q := ![b,b,b,c]
  have he (k : Fin 4) : lo k ≠ hi k := by
    fin_cases k
    · exact ab
    · exact ab
    · exact ab
    · exact ac
  have hf (j : Fin q) (k : Fin 4) : p j k ≠ r j k := (hc j k).1
  choose t ht hu using fun j => crossed lo hi (p j) (r j) (hc j)
  let B : Cell q → ℤ := box lo hi
  let C (j : Fin q) : Cell q → ℤ := box (p j) (r j)
  have hB (j : Fin q) : |B (t j)| = 1 := (box_abs lo hi (t j)).resolve_left (ht j).1
  have hC (j : Fin q) : |C j (t j)| = 1 := (box_abs (p j) (r j) (t j)).resolve_left (ht j).2
  refine ⟨{
    A := fun w => asGrid (gate a b w)
    Agen := fun _ _ w => asGrid (gate a b w)
    aint := fun _ => rfl
    agen_slot := gate_slot a b
    agen_lines := fun _ _ _ h => (lines4_iff _).mp (gate_lines a b h)
    agen_port := fun S _ w j => full_port a b (p j) j (s j) (hv j) (hp j) S w
    agen_span := full_span a b p s hq hv
    B := B
    C := C
    p := p
    t := t
    s := s
    u := fun j => B (t j) * C j (t j)
    base := lo
    al := fun _ h => (lines4_iff _).mp (gate_lines a b h)
    bl := box_lines lo hi he
    cl := fun j => box_lines (p j) (r j) (hf j)
    av := fun w x => gate_abs a b w (x 0) (x 1) (x 2) (x 3)
    bv := box_abs lo hi
    cv := fun j => box_abs (p j) (r j)
    sv := hv
    uv := fun j => by rw [abs_mul,hB,hC,one_mul]
    atA := fun w j => hp j w
    atC := fun j => box_at_lo (p j) (r j)
    atB := fun j => by
      have e : C j (t j) * C j (t j) = 1 := box_mul_box (ht j).2
      rw [mul_assoc,e,mul_one]
    ct := hC
    bb := box_at_lo lo hi
    ac := fun w j => hs j w
    bc := hu
    aspan := tile_span a b p s hq
    bspan := fun g hl hz x => by
      dsimp [B]
      rw [cast_box]
      exact signed_box_span lo hi he g hl hz x
    cspan := fun j g hl hz x => by
      dsimp [C]
      rw [cast_box]
      exact signed_box_span (p j) (r j) (hf j) g hl hz x
    recoverA := fun S _ w g hl hz => by
      have h4 := (lines4_iff (asCurried g)).mpr (by simpa using hl)
      obtain ⟨z,hz',_,he⟩ := gate_span a b w (asCurried g) h4
        (fun i z u v h => hz ![i,z,u,v] h)
      exact ⟨z,hz',by rw [← he,grid_curried]⟩
    recoverB := fun S _ g hl hz x => by
      dsimp [B]
      rw [cast_box_ring]
      exact signed_box_span_ring lo hi he g hl hz x
    recoverC := fun S _ j g hl hz x => by
      dsimp [C]
      rw [cast_box_ring]
      exact signed_box_span_ring (p j) (r j) (hf j) g hl hz x
  }⟩

noncomputable def concreteRingTile (hq : 4 ≤ q) : RingTile q :=
  Classical.choice (ring_tile_exists (q := q) ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩ ⟨3,by omega⟩
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
end GQ
