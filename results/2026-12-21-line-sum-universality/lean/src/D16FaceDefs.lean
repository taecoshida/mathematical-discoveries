import D15Anchors

namespace GQ
variable {q : ℕ} {I : Type} [Fintype I] [DecidableEq I] {G : Type} [AddCommGroup G]

def faceAnchors (z : Grid (q+1) I) : Finset (Grid q I) :=
  Finset.univ.filter (fun u => ∀ i, z i = Fin.last q ∨ z i = (u i).castSucc)

@[simp] theorem mem_faceAnchors (u : Grid q I) (z : Grid (q+1) I) :
    u ∈ faceAnchors z ↔ ∀ i, z i = Fin.last q ∨ z i = (u i).castSucc := by
  simp [faceAnchors]

def faceSum (a : Grid q I → G) (z : Grid (q+1) I) : G :=
  ∑ u ∈ faceAnchors z, a u

def MissingFaces (M : Grid (q+1) I → ℤ) (a : Grid q I → G) : Prop :=
  ∀ z, M z = 0 → faceSum a z = 0

def starCount (z : Grid (q+1) I) : ℕ :=
  ∑ i, if z i = Fin.last q then 1 else 0

def faceExtend (a : Grid q I → G) (z : Grid (q+1) I) : G :=
  ((-1 : ℤ) ^ starCount z) • faceSum a z

end GQ
