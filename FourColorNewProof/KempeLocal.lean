import FourColorNewProof.Deletion
import Mathlib.Logic.Equiv.Basic

namespace FourColorNewProof

/-- Swapping the two colors on a closed union of bicoloured components retains
properness. The cut condition is local to edges in the two selected colors. -/
theorem kempe_swap_on {V : Type*} {G : SimpleGraph V} {colour : V → Fin 4}
    (hcolour : Proper4 G colour) (region : Set V) (a b : Fin 4)
    (closed : ∀ x y, G.Adj x y → x ∈ region → (colour x = a ∨ colour x = b) →
      (colour y = a ∨ colour y = b) → y ∈ region) :
    ∃ next : V → Fin 4, Proper4 G next ∧
      (∀ x ∈ region, next x = Equiv.swap a b (colour x)) ∧
      (∀ x ∉ region, next x = colour x) := by
  classical
  let next (x : V) := if x ∈ region then Equiv.swap a b (colour x) else colour x
  have inside (x : V) (hx : x ∈ region) : next x = Equiv.swap a b (colour x) := ite_eq_left hx
  have outside (x : V) (hx : x ∉ region) : next x = colour x := ite_eq_right hx
  have cut (x y : V) (edge : G.Adj x y) (hx : x ∈ region) (hy : y ∉ region) :
      next x ≠ next y := by
    rw [inside x hx, outside y hy]
    intro eq
    by_cases hxA : colour x = a
    · have thy : colour y = b := by
        simpa [hxA] using eq.symm
      exact hy (closed x y edge hx (Or.inl hxA) (Or.inr thy))
    · by_cases hxB : colour x = b
      · have thy : colour y = a := by
          simpa [hxB] using eq.symm
        exact hy (closed x y edge hx (Or.inr hxB) (Or.inl thy))
      · exact hcolour x y edge ((Equiv.swap_apply_of_ne_of_ne hxA hxB).symm.trans eq)
  refine ⟨next, ?_, inside, outside⟩
  intro x y edge
  by_cases hx : x ∈ region
  · by_cases hy : y ∈ region
    · rw [inside x hx, inside y hy]
      exact fun eq => hcolour x y edge ((Equiv.swap a b).injective eq)
    · exact cut x y edge hx hy
  · by_cases hy : y ∈ region
    · exact (cut y x edge.symm hy hx).symm
    · rw [outside x hx, outside y hy]
      exact hcolour x y edge

/-- This cut frees color a at a deleted vertex when all its a-neighbours
are in the swapped part, and all of its b-neighbours are outside it. -/
theorem restore_of_kempe_swap {V : Type*} {G : SimpleGraph V} (u : V)
    (colour : {x // x ≠ u} → Fin 4) (hcolour : Proper4 (without G u) colour)
    (region : Set {x // x ≠ u}) (a b : Fin 4)
    (closed : ∀ x y, (without G u).Adj x y → x ∈ region → (colour x = a ∨ colour x = b) →
      (colour y = a ∨ colour y = b) → y ∈ region)
    (neighboursA : ∀ x : {x // x ≠ u}, G.Adj u x → colour x = a → x ∈ region)
    (neighboursB : ∀ x : {x // x ≠ u}, G.Adj u x → colour x = b → x ∉ region) :
    ∃ next : V → Fin 4, Proper4 G next ∧ next u = a := by
  obtain ⟨moved, hmoved, inside, outside⟩ := kempe_swap_on hcolour region a b closed
  have free (x : {x // x ≠ u}) (edge : G.Adj u x) : moved x ≠ a := by
    intro eq
    by_cases hx : x ∈ region
    · have e : Equiv.swap a b (colour x) = Equiv.swap a b b := by
        rw [Equiv.swap_apply_right, ← inside x hx]
        exact eq
      exact neighboursB x edge ((Equiv.swap a b).injective e) hx
    · exact hx (neighboursA x edge ((outside x hx).symm.trans eq))
  obtain ⟨next, hn, _, hu⟩ := restore_of_unused u moved hmoved a free
  exact ⟨next, hn, hu⟩

end FourColorNewProof
