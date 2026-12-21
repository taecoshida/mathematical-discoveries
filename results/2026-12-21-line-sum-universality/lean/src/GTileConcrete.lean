import Mathlib.Algebra.Order.Ring.Abs
import GTilePorts
namespace GQ
open GQ.Star
variable {q : ℕ}

theorem tile_exists (a b c d : Fin q) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : Nonempty (Tile q) := by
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

noncomputable def concreteTile (hq : 4 ≤ q) : Tile q :=
  Classical.choice (tile_exists (q := q) ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩ ⟨3,by omega⟩
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
end GQ
