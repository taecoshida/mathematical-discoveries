import TripleOne

namespace AxisRank.Triples
open Label
variable {n : ℕ}

/-- All cases involving a positive core label, plus an explicit interface for
the all-vertex/arm case. The ordering changes only permute the triple. -/
theorem dispatch
    (ddd : ∀ i j a b k l : Vertex n, Good (dart i j) (dart a b) (dart k l))
    (x y z : Label n) : Good x y z := by
  rcases casesLabel x with ⟨i,hx⟩|⟨u,rfl⟩|⟨a,b,rfl⟩ <;>
    rcases casesLabel y with ⟨j,hy⟩|⟨v,rfl⟩|⟨d,e,rfl⟩ <;>
    rcases casesLabel z with ⟨k,hz⟩|⟨w,rfl⟩|⟨f,g,rfl⟩
  · exact eee hx hy hz
  · exact eep hx hy w
  · exact eed hx hy f g
  · exact (eep hx hz v).right
  · exact (ppe v w hx).right.left
  · exact (ped v hx f g).left
  · exact (eed hx hz d e).right
  · exact (ped w hx d e).left.right
  · exact edd hx d e f g
  · exact (eep hy hz u).right.left
  · exact (ppe u w hy).right
  · exact ped u hy f g
  · exact ppe u v hz
  · exact ppp u v w
  · exact ppd u v f g
  · exact (ped u hz d e).right
  · exact (ppd u w d e).right
  · exact pdd u d e f g
  · exact (eed hy hz a b).right.left
  · exact (ped w hy a b).left.right.left
  · exact (edd hy a b f g).left
  · exact (ped v hz a b).right.left
  · exact (ppd v w a b).right.left
  · exact (pdd v a b f g).left
  · exact (edd hz a b d e).left.right
  · exact (pdd w a b d e).left.right
  · exact ddd a b d e f g
end AxisRank.Triples
