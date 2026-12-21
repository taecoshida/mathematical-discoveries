import GFullTile
import GTileConcrete
namespace GQ.Star
variable {q : ℕ}

def SignedSlot (F : (S : Type) → [CommRing S] → (Fin q → S) → S) : Prop :=
  (∀ (S : Type) [CommRing S] (w : Fin q → S), F S w = 0) ∨
    ∃ (j : Fin q) (e : ℤ), |e| = 1 ∧ ∀ (S : Type) [CommRing S] (w : Fin q → S),
      F S w = (e : S) * w j

theorem lift_slot (F : (S : Type) → [CommRing S] → (Fin q → S) → Fin q → S)
    (h : ∀ i, SignedSlot (q := q) (fun S _ w => F S w i)) (c x y : Fin q) :
    SignedSlot (q := q) (fun S _ w => lift c (F S w) x y) := by
  by_cases hy : y = c
  · simpa only [lift,ite_eq_left hy] using h x
  by_cases hx : x = c
  · simpa only [lift,ite_eq_right hy,ite_eq_left hx] using h y
  by_cases he : x = y
  · rcases h y with hz|⟨j,e,ha,hf⟩
    · left; intro S _ w; simp [lift,hy,hx,hz S w]
    · right; refine ⟨j,-e,by rw [abs_neg,ha],?_⟩
      intro S _ w
      simp only [lift,ite_eq_right hy,ite_eq_right hx,ite_eq_left he,hf S w,Int.cast_neg,neg_mul]
  left; intro S _ w; simp [lift,hy,hx,he]

theorem gate_slot (a b : Fin q) (x : Cell q) :
    SignedSlot (q := q) (fun _ _ w => asGrid (gate a b w) x) := by
  unfold asGrid gate
  apply lift_slot (fun S _ w t => stage a b w (x 0) t (x 2))
  intro t
  unfold stage
  apply lift_slot (fun S _ w i => lift a w i t)
  intro i
  apply lift_slot (fun _ _ w => w)
  intro j
  exact Or.inr ⟨j,1,by simp,by intros; simp⟩
end GQ.Star

namespace GQ
open GQ.Star
variable {q : ℕ}

theorem full_port (a b : Fin q) (x : Cell q) (j : Fin q) (s : ℤ)
    (hs : |s| = 1) (hp : ∀ w : Fin q → ℤ, asGrid (gate a b w) x = s * w j)
    (S : Type) [CommRing S] (w : Fin q → S) :
    asGrid (gate a b w) x = (s : S) * w j := by
  have hn : s ≠ 0 := by intro h; simp [h] at hs
  rcases gate_slot a b x with hz|⟨k,e,_,he⟩
  · have h := (hp (fun _ => 1)).symm.trans (hz ℤ _)
    simp [hn] at h
  have h := (hp (fun _ => 1)).symm.trans (he ℤ _)
  simp only [mul_one,Int.cast_id] at h
  subst e
  by_cases hk : k = j
  · subst k; exact he S w
  have h' := (hp (fun i => if i = j then 1 else 0)).symm.trans (he ℤ _)
  simp [hk,hn] at h'

theorem full_span (a b : Fin q) (p : Fin q → Cell q) (s : Fin q → ℤ)
    (hr : ∀ j (w : Fin q → ℚ), (s j : ℚ) * asGrid (gate a b w) (p j) = w j)
    (hv : ∀ j, |s j| = 1)
    (w : Fin q → ℤ) (g : Cell q → ℚ) (hl : Lines g) (hs : Q4.Supported (asGrid (gate a b w)) g)
    (y : Fin q → ℚ) (he : ∀ j, g (p j) = (s j : ℚ) * y j) :
    g = asGrid (gate a b y) := by
  have h4 := (lines4_iff (asCurried g)).mpr (by simpa using hl)
  obtain ⟨z,_,_,hz⟩ := gate_span a b w (asCurried g) h4
    (fun i z u v h => hs ![i,z,u,v] h)
  have hg : g = asGrid (gate a b z) := by rw [← hz,grid_curried]
  have hzy : z = y := by
    funext j
    rw [← hr j z,← hg,he]
    rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp (hv j) with h|h <;> simp [h]
  rw [hg,hzy]
theorem full_tile_exists (a b c d : Fin q) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : Nonempty (FullTile q) := by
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
  }⟩

noncomputable def concreteFullTile (hq : 4 ≤ q) : FullTile q :=
  Classical.choice (full_tile_exists (q := q) ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩ ⟨3,by omega⟩
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
end GQ
