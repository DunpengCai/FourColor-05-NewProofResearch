import FourColorNewProof.KempeLocal
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace FourColorNewProof

/-- The subgraph induced by vertices of either selected colour. -/
abbrev bicoloured {V : Type*} (c : V → Fin 4) (a b : Fin 4) :=
  {x | c x = a ∨ c x = b}

/-- No path between the two marked vertices is equivalent to the existence
of a closed two-colour region that contains the first and omits the second. -/
theorem not_reachable_iff_kempe_cut {V : Type*} (G : SimpleGraph V)
    (c : V → Fin 4) (a b : Fin 4) (x y : bicoloured c a b) :
    ¬(G.induce (bicoloured c a b)).Reachable x y ↔
      ∃ region : Set V, x.val ∈ region ∧ y.val ∉ region ∧
        ∀ p q, G.Adj p q → p ∈ region → (c p = a ∨ c p = b) →
          (c q = a ∨ c q = b) → q ∈ region := by
  constructor
  · intro separated
    let region : Set V :=
      {q | ∃ hq : c q = a ∨ c q = b, (G.induce (bicoloured c a b)).Reachable x ⟨q, hq⟩}
    refine ⟨region, ⟨x.property, ⟨SimpleGraph.Walk.nil⟩⟩, ?_, ?_⟩
    · rintro ⟨_, reach⟩
      exact separated reach
    · rintro p q edge ⟨hp, reach⟩ _ hq
      have localEdge : (G.induce (bicoloured c a b)).Adj ⟨p, hp⟩ ⟨q, hq⟩ := edge
      exact ⟨hq, reach.trans localEdge.reachable⟩
  · rintro ⟨region, hx, hy, closed⟩ ⟨walk⟩
    have stays {p q : bicoloured c a b} (w : (G.induce (bicoloured c a b)).Walk p q)
        (hp : p.val ∈ region) : q.val ∈ region := by
      induction w with
      | nil => exact hp
      | @cons p z q edge tail ih =>
        exact ih (closed p.val z.val edge hp p.property z.property)
    exact hy (stays walk hx)

/-- A missing two-colour path between their unique neighbours makes a
single Kempe swap followed by vertex restoration possible. -/
theorem restore_of_missing_bicoloured_path {V : Type*} {G : SimpleGraph V} (u : V)
    (c : {x // x ≠ u} → Fin 4) (hc : Proper4 (without G u) c)
    (a b : Fin 4) (x y : bicoloured c a b)
    (uniqueA : ∀ z : {x // x ≠ u}, G.Adj u z → c z = a → z = x.val)
    (uniqueB : ∀ z : {x // x ≠ u}, G.Adj u z → c z = b → z = y.val)
    (noPath : ¬((without G u).induce (bicoloured c a b)).Reachable x y) :
    ∃ next : V → Fin 4, Proper4 G next ∧ next u = a := by
  obtain ⟨region, hx, hy, hregion⟩ :=
    (not_reachable_iff_kempe_cut (without G u) c a b x y).mp noPath
  refine restore_of_kempe_swap u c hc region a b hregion ?_ ?_
  · intro z edge col
    simpa [uniqueA z edge col] using hx
  · intro z edge col
    simpa [uniqueB z edge col] using hy

/-- If no four-colouring exists, no such pair of uniquely coloured
neighbours can be separated in its two-colour subgraph. -/
theorem bicoloured_path_of_noncolorable {V : Type*} {G : SimpleGraph V} (u : V)
    (noncolorable : ¬ G.Colorable 4)
    (c : {x // x ≠ u} → Fin 4) (hc : Proper4 (without G u) c)
    (a b : Fin 4) (x y : bicoloured c a b)
    (uniqueA : ∀ z : {x // x ≠ u}, G.Adj u z → c z = a → z = x.val)
    (uniqueB : ∀ z : {x // x ≠ u}, G.Adj u z → c z = b → z = y.val) :
    ((without G u).induce (bicoloured c a b)).Reachable x y := by
  by_contra noPath
  obtain ⟨next, nextProper, _⟩ :=
    restore_of_missing_bicoloured_path u c hc a b x y uniqueA uniqueB noPath
  exact noncolorable ⟨SimpleGraph.Coloring.mk next (fun edge => nextProper _ _ edge)⟩


end FourColorNewProof
