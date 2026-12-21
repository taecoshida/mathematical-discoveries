import D16FaceDefs
import QAddress
import GRecurrence
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
namespace GQ.SignedRows
noncomputable section
set_option synthInstance.maxSize 1024
abbrev Bits (n : ℕ) := Fin (Nat.clog 2 n)
abbrev Pair (n : ℕ) := Bits n × Fin 2
abbrev Ax (R V W : ℕ) := Bits V ⊕ Option (Pair R) ⊕ Pair W ⊕ Unit
abbrev dim (R V W : ℕ) := Nat.clog 2 V + 2 * Nat.clog 2 R + 2 * Nat.clog 2 W + 2
def axes (R V W : ℕ) : Ax R V W ≃ Fin (dim R V W) :=
  Fintype.equivFinOfCardEq (by simp [Ax,Bits,Pair,dim]; omega)
abbrev Rows (R V W : ℕ) := Fin R → Fin W → Option (Fin V × Bool)
abbrev Cube (R V W q : ℕ) := Grid q (Fin (dim R V W))
variable {R V W n : ℕ}
def code (x : Fin n) (i : Pair n) : Fin 2 :=
  if Q4.dataBits n x i.1 = i.2 then 1 else 0
def rc (x : Fin n) : Option (Pair n) → Fin 2
  | none => 1
  | some i => code x i
def cone (w : Fin 2) : Fin 3 := if w = 0 then 0 else 2
def fits (z : Fin 3) (t : Fin 2) := z = Fin.last 2 ∨ z = t.castSucc
@[simp] theorem fixed (a b : Fin 2) : fits a.castSucc b ↔ a = b := by
  revert a b; unfold fits; decide
@[simp] theorem free (a : Fin 2) : fits 2 a := by exact Or.inl rfl
@[simp] theorem cone_zero (a : Fin 2) : fits (cone a) 0 := by revert a; unfold fits; decide
@[simp] theorem cone_self (a : Fin 2) : fits (cone a) a := by revert a; unfold fits; decide
theorem code_unique {x y : Fin n} (h : ∀ i, fits (cone (code x i)) (code y i)) : x = y := by
  apply (Q4.dataBits n).injective
  funext i
  by_contra hn
  have hh := h (i,Q4.dataBits n y i)
  simp [code,hn,cone,fits] at hh
def word {q : ℕ} (v : Bits V → Fin q) (r : Option (Pair R) → Fin q)
    (j : Pair W → Fin q) (t : Fin q) : Cube R V W q :=
  Sum.elim v (Sum.elim r (Sum.elim j (fun _ => t))) ∘ (axes R V W).symm
def Hits (z : Cube R V W 3) (a : Cube R V W 2) := ∀ i, fits (z i) (a i)
theorem hits_word {v v' r r' j j' t t'} :
    Hits (R:=R) (V:=V) (W:=W) (word v r j t) (word v' r' j' t') ↔
    (∀ i, fits (v i) (v' i)) ∧ (∀ i, fits (r i) (r' i)) ∧
    (∀ i, fits (j i) (j' i)) ∧ fits t t' := by
  rw [Hits,(axes R V W).surjective.forall]
  simp [word,Sum.forall]
theorem word_eq {v v' r r' j j' t t'} :
    word (R:=R) (V:=V) (W:=W) (q:=2) v r j t = word v' r' j' t' ↔
    v = v' ∧ r = r' ∧ j = j' ∧ t = t' := by
  rw [funext_iff,(axes R V W).surjective.forall]
  simp [word,Sum.forall,funext_iff]
def center (v : Fin V) : Cube R V W 2 := word (Q4.dataBits V v) 0 0 1
variable (row : Rows R V W)
def addr (i : Fin R) (j : Fin W) : Bits V → Fin 2 :=
  match row i j with
  | some (v,_) => Q4.dataBits V v
  | none => 0
def node (i : Fin R) (j : Fin W) (t : Fin 2) : Cube R V W 2 :=
  word (addr row i j) (rc i) (code j) t
def link (v : Fin V) (i : Fin R) (j : Fin W) (t : Fin 3) : Cube R V W 3 :=
  word (Fin.castSucc ∘ Q4.dataBits V v) (cone ∘ rc i) (cone ∘ code j) t
def vertical (i : Fin R) (j : Fin W) : Cube R V W 3 :=
  word (Fin.castSucc ∘ addr row i j) (Fin.castSucc ∘ rc i) (Fin.castSucc ∘ code j) 2
def slice (i : Fin R) : Cube R V W 3 :=
  word (fun _ => 2) (Fin.castSucc ∘ rc i) (fun _ => 2) 0
theorem rc_unique {x y : Fin n} (h : rc x = rc y) : x = y :=
  code_unique (fun i => by
    have e : code x i = code y i := congrFun h (some i)
    rw [e]; exact cone_self _)
theorem code_inj {x y : Fin n} (h : code x = code y) : x = y :=
  code_unique (fun i => by rw [h]; exact cone_self _)
theorem center_inj : Function.Injective (center (R:=R) (V:=V) (W:=W)) :=
  fun _ _ h => (Q4.dataBits V).injective (word_eq.mp h).1
theorem cn (v i j t) : center v ≠ node row i j t := by
  intro h
  have hh := congrFun (word_eq.mp h).2.1 none
  exact (by decide : (0 : Fin 2) ≠ 1) hh
theorem node_eq {i j t i' j' t'} :
    node row i j t = node row i' j' t' ↔ i = i' ∧ j = j' ∧ t = t' := by
  constructor
  · intro h
    obtain ⟨_,a,b,c⟩ := word_eq.mp h
    exact ⟨rc_unique a,code_inj b,c⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl
theorem link_center (v u : Fin V) (i : Fin R) (j : Fin W) (t : Fin 3) :
    Hits (link v i j t) (center u) ↔ v = u ∧ fits t 1 := by
  simp only [link,center,hits_word,Function.comp_apply,Pi.zero_apply,cone_zero,fixed,
    ← funext_iff,EmbeddingLike.apply_eq_iff_eq,forall_const,true_and]
  simp
theorem link_node {v i j b} (h : row i j = some (v,b)) (t k l s) :
    Hits (link v i j t) (node row k l s) ↔ i = k ∧ j = l ∧ fits t s := by
  rw [link,node,hits_word]
  constructor
  · rintro ⟨_,hr,hj,ht⟩
    exact ⟨code_unique (fun x => hr (some x)),code_unique hj,ht⟩
  · rintro ⟨rfl,rfl,ht⟩
    exact ⟨fun x => by simp [addr,h],fun _ => cone_self _,fun _ => cone_self _,ht⟩
theorem vertical_center (v i j) : ¬ Hits (vertical row i j) (center v) := by
  intro h
  have hh := (hits_word.mp h).2.1 none
  exact (by unfold fits; decide : ¬ fits (1 : Fin 2).castSucc 0) hh
theorem vertical_node (i j k l s) :
    Hits (vertical row i j) (node row k l s) ↔ i = k ∧ j = l := by
  simp only [vertical,node,hits_word,Function.comp_apply,fixed,← funext_iff,free]
  exact ⟨fun h => ⟨rc_unique h.2.1,code_inj h.2.2.1⟩,by rintro ⟨rfl,rfl⟩; simp⟩
theorem slice_center (v : Fin V) (i : Fin R) : ¬ Hits (slice (W:=W) i) (center v) := by
  intro h
  exact (by unfold fits; decide : ¬ fits 0 1) (hits_word.mp h).2.2.2
theorem slice_node (i k j s) : Hits (slice i) (node row k j s) ↔ i = k ∧ s = 0 := by
  have f (a : Fin 2) : fits 0 a ↔ a = 0 := by revert a; unfold fits; decide
  simp [slice,node,hits_word,← funext_iff,f]
  exact fun _ => ⟨rc_unique,congrArg rc⟩
end
end GQ.SignedRows
