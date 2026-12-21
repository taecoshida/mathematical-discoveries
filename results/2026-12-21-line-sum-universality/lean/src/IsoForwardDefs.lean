import QConcreteLocal
import QConcreteOverlap
import QConcreteSep
import QProbe
namespace Q4
variable {R V : ℕ}
noncomputable def isoW (row : RowMap R V) {S : Type*} [CommRing S] (y : Fin V → S) :=
  layer (fun x => ∑ k, fComp row y k x) (fun x => ∑ e, hComp row y e x)
noncomputable def isoMask (row : RowMap R V) := (concreteData row (fun _ => 1)).W
end Q4
