import QProduct
import QGate
import QCoreAux
import QRoutingBase

namespace Q4
open scoped BigOperators

abbrev CAxes (R V : ℕ) := Sum (Fin 3) (Addr R V)
abbrev RowMap (R V : ℕ) := Fin R → Fin 4 → Option (Fin V × Bool)

variable {R V : ℕ} {S : Type*} [CommRing S]

noncomputable def coreQ : Grid (Fin 3) → S := box qlo qhi
noncomputable def coreP (j : Fin 4) : Grid (Fin 3) → S := box (probe j) (other j)

noncomputable def rowAddr (r : Fin R) : Grid (Addr R V) → S := box (rlo r) (rhi r)
noncomputable def varAddr (v : Fin V) : Grid (Addr R V) → S := box (vlo v) (vhi v)
noncomputable def wireAddr (r : Fin R) (v : Fin V) (j : Fin 4) (b : Bool) :
    Grid (Addr R V) → S := box (hlo r v j) (hhi r v j b)

def sigma (b : Bool) : ℤ := if b then 1 else -1

noncomputable def wireSign (r : Fin R) (v : Fin V) (j : Fin 4) (b : Bool) : ℤ :=
  - sigma b * rowAddr r (rmeet r v j)

noncomputable def route (r : Fin R) (v : Fin V) (j : Fin 4) (b : Bool) : Bool :=
  if wireSign r v j b * coreP j (qprobe j) =
      coreQ (qprobe j) * varAddr v (vmeet r v j false) then false else true

noncomputable def rowTensor (r : Fin R) (z : Fin 4 → S) : Grid (CAxes R V) → S :=
  tensor (gate z) (rowAddr r)
noncomputable def varBase (v : Fin V) : Grid (CAxes R V) → S :=
  tensor coreQ (varAddr v)

noncomputable def wireBaseAt (r : Fin R) (v : Fin V) (j : Fin 4) (b : Bool) :
    Grid (CAxes R V) → S :=
  fun x => (wireSign r v j b : S) *
    tensor (coreP j) (wireAddr r v j (route r v j b)) x

noncomputable def wireBase (row : RowMap R V) (e : Fin R × Fin 4) :
    Grid (CAxes R V) → S :=
  match row e.1 e.2 with
  | none => 0
  | some (v,b) => wireBaseAt e.1 v e.2 b

noncomputable def occValue (row : RowMap R V) (w : Fin V → S) (e : Fin R × Fin 4) : S :=
  match row e.1 e.2 with
  | none => 0
  | some (v,_) => w v

noncomputable def rowRef (row : RowMap R V) (w : Fin V → S) (r : Fin R) :
    Grid (CAxes R V) → S := rowTensor r (rowEval (row r) w)
noncomputable def fComp (row : RowMap R V) (w : Fin V → S) (k : Fin R ⊕ Fin V) :
    Grid (CAxes R V) → S :=
  match k with
  | .inl r => rowRef row w r
  | .inr v => fun x => w v * varBase v x
noncomputable def hComp (row : RowMap R V) (w : Fin V → S) (e : Fin R × Fin 4) :
    Grid (CAxes R V) → S := fun x => occValue row w e * wireBase row e x

end Q4
