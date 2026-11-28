import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.Pi

namespace FourColorNewProof

/-- Proper four-colourings, written as functions to allow finite search. -/
abbrev Proper4 {V : Type*} (G : SimpleGraph V) (c : V → Fin 4) : Prop :=
  ∀ x y, G.Adj x y → c x ≠ c y

/-- Extension on a labelled boundary. -/
def Ext {V I : Type*} (G : SimpleGraph V) (b : I → V) (β : I → Fin 4) : Prop :=
  ∃ c : V → Fin 4, Proper4 G c ∧ ∀ i, c (b i) = β i

end FourColorNewProof
