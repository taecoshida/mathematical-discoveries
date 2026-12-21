import Mathlib.Algebra.BigOperators.Pi
import GRecurrence
namespace GQ.Coeff
abbrev Form (V : ℕ) := Fin V → ℤ
variable {V : ℕ}
def unit (j : Fin V) : Form V := Pi.single j 1

structure Net (V : ℕ) where
  wires : Finset (Form V)
  gates : Finset (Form V × Form V)
  zero : 0 ∈ wires
  inputs : ∀ j, unit j ∈ wires
  closed : ∀ a c, (a,c) ∈ gates → a ∈ wires ∧ c ∈ wires ∧ a+c ∈ wires
  uniq : ∀ (S : Type) [AddCommGroup S] (z w : Form V → S),
    z 0 = w 0 → (∀ j, z (unit j) = w (unit j)) →
    (∀ a c, (a,c) ∈ gates → z a + z c = z (a+c)) →
    (∀ a c, (a,c) ∈ gates → w a + w c = w (a+c)) →
    ∀ t ∈ wires, z t = w t

def Grow (N M : Net V) (k : ℕ) : Prop :=
  N.wires ⊆ M.wires ∧ M.wires.card ≤ N.wires.card + k ∧ M.gates.card ≤ N.gates.card + k

variable {N M P : Net V} {k l : ℕ}

theorem Grow.trans (h : Grow N M k) (g : Grow M P l) : Grow N P (k+l) := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨d,e,f⟩ := g
  exact ⟨a.trans d,by omega,by omega⟩

theorem Grow.mono (h : Grow N M k) (g : k ≤ l) : Grow N M l := by
  obtain ⟨a,b,c⟩ := h
  exact ⟨a,by omega,by omega⟩

theorem stay (N : Net V) (k : ℕ) : Grow N N k := ⟨by rfl,by omega,by omega⟩

theorem gate (N : Net V) (a c t : Form V)
    (hc : (a ∈ N.wires ∧ c ∈ N.wires ∧ t = a+c) ∨
      (a ∈ N.wires ∧ c = -a ∧ t = c)) :
    ∃ M, Grow N M 1 ∧ t ∈ M.wires := by
  let F := insert t N.wires
  let E := insert (a,c) N.gates
  have sub : N.wires ⊆ F := Finset.subset_insert _ _
  have hcl : ∀ u v, (u,v) ∈ E → u ∈ F ∧ v ∈ F ∧ u+v ∈ F := by
    intro u v h
    rcases Finset.mem_insert.mp h with h|h
    · cases h
      rcases hc with ⟨ha,hc,ht⟩|⟨ha,hc,ht⟩
      · exact ⟨sub ha,sub hc,ht ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨sub ha,ht ▸ Finset.mem_insert_self _ _,by rw [hc,add_neg_cancel]; exact sub N.zero⟩
    · obtain ⟨p,q,r⟩ := N.closed _ _ h
      exact ⟨sub p,sub q,sub r⟩
  refine ⟨⟨F,E,sub N.zero,fun j => sub (N.inputs j),hcl,?_⟩,
    ⟨sub,Finset.card_insert_le _ _,Finset.card_insert_le _ _⟩, Finset.mem_insert_self _ _⟩
  intro S _ z w hz hi h1 h2 u hu
  have H := N.uniq S z w hz hi (fun i j h => h1 i j (Finset.mem_insert_of_mem h))
    (fun i j h => h2 i j (Finset.mem_insert_of_mem h))
  rcases Finset.mem_insert.mp hu with rfl|hu
  · have p := h1 a c (Finset.mem_insert_self _ _)
    have q := h2 a c (Finset.mem_insert_self _ _)
    rcases hc with ⟨ha,hc,ht⟩|⟨ha,hc,ht⟩
    · rw [ht,← p,← q,H a ha,H c hc]
    · rw [ht]
      apply add_left_cancel (a := w a)
      rw [H a ha] at p
      rw [p,q,hc,add_neg_cancel,hz]
  · exact H _ hu

theorem natWire (N : Net V) (a : Form V) (ha : a ∈ N.wires)
    (b n : ℕ) (hn : n < 2^b) :
    ∃ M, Grow N M (2*b) ∧ n • a ∈ M.wires := by
  induction b generalizing n with
  | zero =>
    have h : n = 0 := by simp at hn; exact hn
    exact ⟨N,stay _ _,by rw [h,zero_nsmul]; exact N.zero⟩
  | succ b ih =>
    rw [pow_succ] at hn
    obtain ⟨M,hM,hm⟩ := ih (n/2) (by omega)
    let u := (n/2) • a
    obtain ⟨P,hP,hp⟩ := gate M u u (u+u) (.inl ⟨hm,hm,rfl⟩)
    have e : n = n/2 + n/2 ∨ n = n/2 + n/2 + 1 := by omega
    rcases e with e|e
    · refine ⟨P,(hM.trans hP).mono (by omega),?_⟩
      rw [e,add_nsmul]
      exact hp
    · obtain ⟨Q,hQ,hq⟩ := gate P (u+u) a (u+u+a) (.inl ⟨hp,hP.1 (hM.1 ha),rfl⟩)
      refine ⟨Q,((hM.trans hP).trans hQ).mono (by omega),?_⟩
      rw [e,add_nsmul,add_nsmul,one_nsmul]
      exact hq

theorem intWire (N : Net V) (a : Form V) (ha : a ∈ N.wires)
    (b : ℕ) (n : ℤ) (hn : n.natAbs < 2^b) :
    ∃ M, Grow N M (2*b+1) ∧ n • a ∈ M.wires := by
  obtain ⟨M,hM,hm⟩ := natWire N a ha b _ hn
  have e : (n.natAbs : ℤ) = n ∨ (n.natAbs : ℤ) = -n := by omega
  rw [← natCast_zsmul a n.natAbs] at hm
  rcases e with e|e
  · rw [e] at hm
    exact ⟨M,hM.mono (by omega),hm⟩
  · rw [e,neg_zsmul] at hm
    obtain ⟨P,hP,hp⟩ := gate M (-(n • a)) (n • a) (n • a) (.inr ⟨hm,by simp,rfl⟩)
    exact ⟨P,hM.trans hP,hp⟩

theorem rowWire (N : Net V) (a : Form V) (b : ℕ) (ha : ∀ j, (a j).natAbs < 2^b)
    (s : Finset (Fin V)) :
    ∃ M, Grow N M (s.card * (2*b+2)) ∧ (∑ j ∈ s, a j • unit j) ∈ M.wires := by
  induction s using Finset.induction_on with
  | empty => exact ⟨N,stay _ _,by rw [Finset.sum_empty]; exact N.zero⟩
  | @insert j s hj ih =>
    obtain ⟨M,hM,hm⟩ := ih
    obtain ⟨P,hP,hp⟩ := intWire M _ (M.inputs j) b _ (ha j)
    obtain ⟨Q,hQ,hq⟩ := gate P _ _ _ (.inl ⟨hp,hP.1 hm,rfl⟩)
    rw [Finset.card_insert_of_notMem hj, Nat.succ_mul, Finset.sum_insert hj]
    exact ⟨Q,((hM.trans hP).trans hQ).mono (by omega),hq⟩

theorem allWire {R : ℕ} (N : Net V) (A : Fin R → Form V) (b : ℕ)
    (ha : ∀ i j, (A i j).natAbs < 2^b) (s : Finset (Fin R)) :
    ∃ M, Grow N M (s.card * (V * (2*b+2))) ∧ ∀ i ∈ s, A i ∈ M.wires := by
  induction s using Finset.induction_on with
  | empty => exact ⟨N,stay _ _,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨M,hM,hm⟩ := ih
    obtain ⟨P,hP,hp⟩ := rowWire M _ b (ha i) Finset.univ
    rw [Finset.card_univ,Fintype.card_fin] at hP
    have eq : (∑ j, A i j • unit j) = A i := by
      funext k
      rw [Finset.sum_apply]
      simp [unit,Pi.single_apply]
    rw [eq] at hp
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]
    refine ⟨P,hM.trans hP,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact hp
    · exact hP.1 (hm j h)

def initial (V : ℕ) : Net V where
  wires := insert 0 (Finset.univ.image unit)
  gates := ∅
  zero := Finset.mem_insert_self _ _
  inputs j := Finset.mem_insert_of_mem (Finset.mem_image_of_mem unit (Finset.mem_univ j))
  closed := by simp
  uniq := by
    intro S _ z w hz hi _ _ t ht
    rcases Finset.mem_insert.mp ht with rfl|h
    · exact hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact hi j

theorem initial_bound (V : ℕ) : (initial V).wires.card ≤ 1 + V := by
  apply (Finset.card_insert_le _ _).trans
  rw [add_comm 1]
  exact Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) 1
end GQ.Coeff
