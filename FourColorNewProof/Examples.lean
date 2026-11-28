import FourColorNewProof.Geometry
import Mathlib.Tactic.FinCases

namespace FourColorNewProof

/-- The graph of the square antiprism, labelled alternately around the belt. -/
def antiprism : SimpleGraph (Fin 8) where
  Adj x y := ((y.val + 8 - x.val) % 8) ∈ ([1, 2, 6, 7] : List Nat)
  symm := ⟨by
    intro x y
    fin_cases x <;> fin_cases y <;> decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel antiprism.Adj := fun x y =>
  inferInstanceAs (Decidable (((y.val + 8 - x.val) % 8) ∈ ([1, 2, 6, 7] : List Nat)))

theorem antiprism_four_neighbours :
    ∀ x : Fin 8, (Finset.univ.filter (antiprism.Adj x)).card = 4 := by
  intro x
  fin_cases x <;> decide

theorem antiprism_no_open_twins : ∀ x y : Fin 8, ¬ OpenTwins antiprism x y := by
  have distinguish : ∀ x y : Fin 8, x ≠ y →
      ∃ z, ¬ (antiprism.Adj x z ↔ antiprism.Adj y z) := by
    intro x y
    fin_cases x <;> fin_cases y <;> decide
  intro x y twin
  obtain ⟨z, hz⟩ := distinguish x y twin.distinct
  exact hz (twin.same z)

/-- A two-by-four complete bipartite graph. The two left vertices are twins. -/
def twoByFour : SimpleGraph (Fin 6) where
  Adj x y := (x.val < 2 ∧ 2 ≤ y.val) ∨ (y.val < 2 ∧ 2 ≤ x.val)
  symm := ⟨by
    intro x y h
    exact h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel twoByFour.Adj := fun x y =>
  inferInstanceAs (Decidable ((x.val < 2 ∧ 2 ≤ y.val) ∨ (y.val < 2 ∧ 2 ≤ x.val)))

theorem twoByFour_twins_with_four_neighbours :
    OpenTwins twoByFour 0 1 ∧
      (Finset.univ.filter (twoByFour.Adj 0)).card = 4 := by
  exact ⟨⟨by decide, by decide⟩, by decide⟩

end FourColorNewProof




