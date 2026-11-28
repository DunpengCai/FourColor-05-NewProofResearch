import FourColorNewProof.KempeConnectivity
import FourColorNewProof.Examples

namespace FourColorNewProof

private abbrev Rem := {x : Fin 8 // x ≠ 0}
private abbrev smaller := without antiprism 0

private def witnessColour (x : Rem) : Fin 4 :=
  ([0, 0, 1, 2, 0, 1, 2, 3] : List (Fin 4))[x.val.val]?.getD 0

private def witnessRegion : Set Rem := {x | x.val = 2}

private instance : DecidablePred (· ∈ witnessRegion) := fun x =>
  inferInstanceAs (Decidable (x.val = 2))

private instance : DecidableRel smaller.Adj := fun x y =>
  inferInstanceAs (Decidable (antiprism.Adj x.val y.val))

/-- The supplied deletion colouring sees all four colours at vertex zero. -/
theorem witness_uses_every_neighbour_colour :
    ∀ colour : Fin 4, ∃ x : Rem, antiprism.Adj 0 x.val ∧ witnessColour x = colour := by
  decide

/-- A kernel-checked use of the additional Kempe rule on the square antiprism. -/
theorem antiprism_restores_via_kempe :
    ∃ c : Fin 8 → Fin 4, Proper4 antiprism c ∧ c 0 = 1 := by
  have hcolour : Proper4 smaller witnessColour := by decide
  have closure : ∀ x y : Rem, smaller.Adj x y → x ∈ witnessRegion →
      (witnessColour x = 1 ∨ witnessColour x = 3) →
      (witnessColour y = 1 ∨ witnessColour y = 3) → y ∈ witnessRegion := by decide
  have neighbour1 : ∀ x : Rem, antiprism.Adj 0 x.val → witnessColour x = 1 → x ∈ witnessRegion := by decide
  have neighbour3 : ∀ x : Rem, antiprism.Adj 0 x.val → witnessColour x = 3 → x ∉ witnessRegion := by decide
  exact restore_of_kempe_swap 0 witnessColour hcolour witnessRegion 1 3 closure neighbour1 neighbour3

end FourColorNewProof
