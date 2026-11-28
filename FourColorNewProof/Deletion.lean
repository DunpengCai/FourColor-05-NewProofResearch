import FourColorNewProof.BoundaryExtension
import Mathlib.Data.Fintype.Card

namespace FourColorNewProof

variable {V : Type*}

/-- The induced graph obtained by deleting one vertex. -/
abbrev without (G : SimpleGraph V) (u : V) := G.induce {x | x ≠ u}

/-- Distinct vertices whose open neighbourhoods agree. The conditions imply
nonadjacency: an edge from one twin to the other would force a loop. -/
structure OpenTwins (G : SimpleGraph V) (u v : V) : Prop where
  distinct : u ≠ v
  same : ∀ x, G.Adj u x ↔ G.Adj v x

theorem OpenTwins.nonadjacent {G : SimpleGraph V} {u v : V} (t : OpenTwins G u v) :
    ¬ G.Adj u v := fun edge => G.irrefl ((t.same v).mp edge)

/-- Fold the first twin onto the second, keeping every surviving vertex fixed. -/
noncomputable def OpenTwins.fold {G : SimpleGraph V} {u v : V} (t : OpenTwins G u v) :
    G →g without G u := by
  classical
  let f (x : V) : {x // x ≠ u} := if h : x = u then ⟨v, t.distinct.symm⟩ else ⟨x, h⟩
  refine ⟨f, ?_⟩
  intro x y h
  by_cases hx : x = u
  · subst x
    have hy : y ≠ u := h.ne.symm
    change G.Adj (f u).val (f y).val
    simpa [f, hy] using (t.same y).mp h
  · by_cases hy : y = u
    · subst y
      change G.Adj (f x).val (f u).val
      simpa [f, hx] using ((t.same x).mp h.symm).symm
    · change G.Adj (f x).val (f y).val
      simpa [f, hx, hy] using h

theorem OpenTwins.fold_of_ne {G : SimpleGraph V} {u v x : V} (t : OpenTwins G u v)
    (hx : x ≠ u) : t.fold x = ⟨x, hx⟩ := by
  classical
  simp [OpenTwins.fold, hx]

theorem OpenTwins.colorable_iff {G : SimpleGraph V} {u v : V} (t : OpenTwins G u v)
    (k : Nat) : G.Colorable k ↔ (without G u).Colorable k := by
  constructor
  · rintro ⟨c⟩
    exact ⟨SimpleGraph.Coloring.mk (fun x => c x.val) (fun a => c.valid a)⟩
  · rintro ⟨c⟩
    exact ⟨SimpleGraph.Coloring.mk (fun x => c (t.fold x))
      (fun a => c.valid (t.fold.map_adj a))⟩

/-- The deleted vertex can be restored whenever some colour is free among its
remaining neighbours, with every other colour retained. -/
theorem restore_of_unused {G : SimpleGraph V} (u : V)
    (c : {x // x ≠ u} → Fin 4) (hc : Proper4 (without G u) c)
    (colour : Fin 4) (free : ∀ x : {x // x ≠ u}, G.Adj u x → c x ≠ colour) :
    ∃ c' : V → Fin 4, Proper4 G c' ∧ (∀ x : {x // x ≠ u}, c' x = c x) ∧ c' u = colour := by
  classical
  let c' (x : V) : Fin 4 := if h : x = u then colour else c ⟨x, h⟩
  have hc'u : c' u = colour := by simp [c']
  have hc'away (x : {x // x ≠ u}) : c' x = c x := by simp [c', x.property]
  refine ⟨c', ?_, hc'away, hc'u⟩
  intro x y a
  by_cases hx : x = u
  · subst x
    rw [hc'u, hc'away ⟨y, a.ne.symm⟩]
    exact (free _ a).symm
  · by_cases hy : y = u
    · subst y
      rw [hc'away ⟨x, hx⟩, hc'u]
      exact free _ a.symm
    · rw [hc'away ⟨x, hx⟩, hc'away ⟨y, hy⟩]
      exact hc _ _ a

/-- A three-colour neighbourhood always leaves a colour for the vertex being restored. -/
theorem restore_of_three_neighbour_colours {G : SimpleGraph V} (u : V)
    (c : {x // x ≠ u} → Fin 4) (hc : Proper4 (without G u) c)
    (used : Finset (Fin 4)) (few : used.card ≤ 3)
    (covers : ∀ x : {x // x ≠ u}, G.Adj u x → c x ∈ used) :
    ∃ c' : V → Fin 4, Proper4 G c' ∧ ∀ x : {x // x ≠ u}, c' x = c x := by
  have hcard : used.card < (Finset.univ : Finset (Fin 4)).card := by simpa using Nat.lt_of_le_of_lt few (by decide : 3 < 4)
  obtain ⟨colour, _, missing⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨c', h, agree, _⟩ := restore_of_unused u c hc colour
    (fun x a eq => missing (eq ▸ covers x a))
  exact ⟨c', h, agree⟩

end FourColorNewProof


