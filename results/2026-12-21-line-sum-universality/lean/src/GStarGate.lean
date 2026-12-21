import GStar
namespace GQ.Star
variable {q : ℕ} {R : Type*} [AddCommGroup R]
variable (a b : Fin q)

def stage (f : Fin q → R) (i z u : Fin q) : R :=
  lift b (fun x => lift a f x z) i u

def gate (f : Fin q → R) (i z u v : Fin q) : R :=
  lift b (fun t => stage a b f i t u) z v

def Lines4 (g : Fin q → Fin q → Fin q → Fin q → R) : Prop :=
  (∀ z u v, ∑ i, g i z u v = 0) ∧
  (∀ i u v, ∑ z, g i z u v = 0) ∧
  (∀ i z v, ∑ u, g i z u v = 0) ∧
  (∀ i z u, ∑ v, g i z u v = 0)

theorem gate_lines {f : Fin q → R} (h : ∑ i, f i = 0) :
    Lines4 (gate a b f) := by
  have hz (i u : Fin q) : ∑ z, stage a b f i z u = 0 :=
    transverse b (f := fun z x => lift a f x z) (sum_y a h) i u
  refine ⟨fun z u v => ?_, fun i u v => ?_, fun i z v => ?_, fun i z u => ?_⟩
  · exact transverse b (f := fun i t => stage a b f i t u)
      (fun t => sum_x b (f := fun x => lift a f x t) (sum_x a h t) u) z v
  · exact sum_x b (f := fun t => stage a b f i t u) (hz i u) v
  · exact transverse b (f := fun u t => stage a b f i t u)
      (fun t => sum_y b (f := fun x => lift a f x t) (sum_x a h t) i) z v
  · exact sum_y b (f := fun t => stage a b f i t u) (hz i u) z

theorem gate_read (f : Fin q → R) (i : Fin q) : gate a b f i a b b = f i := by
  simp [gate,stage,lift]

theorem gate_span {T : Type*} [AddCommGroup T] (f : Fin q → T)
    (g : Fin q → Fin q → Fin q → Fin q → R) (hl : Lines4 g)
    (hs : ∀ i z u v, gate a b f i z u v = 0 → g i z u v = 0) :
    ∃ w : Fin q → R, (∑ i, w i = 0) ∧ (∀ i, f i = 0 → w i = 0) ∧ g = gate a b w := by
  obtain ⟨hi,hz,hu,hv⟩ := hl
  let w := fun i => g i a b b
  refine ⟨w,hi a b b,fun i h => hs i a b b (by rw [gate_read,h]),?_⟩
  have h1 : (fun i z => g i z b b) = lift a w := by
    apply recover a (g := fun i z => g i z b b) (fun z => hi z b b) (fun i => hz i b b)
    intro i z h k l
    exact hs i z b b (by simp [gate,stage,lift,h,k,l])
  have h2 (z : Fin q) : (fun i u => g i z u b) = lift b (fun i => lift a w i z) := by
    have hh := recover b (g := fun i u => g i z u b) (fun u => hi z u b)
      (fun i => hu i z b) (fun i u h k l => hs i z u b (by simp [gate,stage,lift,h,k,l]))
    rw [← h1]
    exact hh
  funext i z u v
  have hh := recover b (g := fun z v => g i z u v) (fun v => hz i u v)
    (fun z => hv i z u) (fun z v h k l => hs i z u v (by simp [gate,lift,h,k,l]))
  have ht : (fun t => g i t u b) = (fun t => stage a b w i t u) :=
    funext fun t => congrFun (congrFun (h2 t) i) u
  rw [ht] at hh
  exact congrFun (congrFun hh z) v
end GQ.Star
