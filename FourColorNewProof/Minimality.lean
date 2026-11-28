import FourColorNewProof.Geometry

namespace FourColorNewProof

variable {V : Type*}

theorem without_card_lt [Fintype V] (u : V) [Fintype {x // x ≠ u}] :
    Fintype.card {x // x ≠ u} < Fintype.card V := by
  apply Fintype.card_lt_of_injective_not_surjective (fun x : {x // x ≠ u} => x.val)
    Subtype.val_injective
  intro h
  obtain ⟨x, hx⟩ := h u
  exact x.property hx

/-- A vertex of degree at most three can be restored from any colouring of the
deletion by comparing the size of the used-colour set with four. -/
theorem restore_of_three_neighbours {G : SimpleGraph V} (u : V)
    [Fintype {x // x ≠ u}] [DecidableRel G.Adj]
    (c : {x // x ≠ u} → Fin 4) (hc : Proper4 (without G u) c)
    (few : (Finset.univ.filter fun x : {x // x ≠ u} => G.Adj u x).card ≤ 3) :
    ∃ c' : V → Fin 4, Proper4 G c' ∧ ∀ x : {x // x ≠ u}, c' x = c x := by
  let neighbors := Finset.univ.filter fun x : {x // x ≠ u} => G.Adj u x
  apply restore_of_three_neighbour_colours u c hc (neighbors.image c)
  · exact Finset.card_image_le.trans few
  · intro x h
    apply Finset.mem_image.mpr
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

/-- Any non-four-colourable graph all of whose one-vertex deletions are
four-colourable has no open twins and every vertex has at least four neighbours. -/
theorem deletionMinimal_local_obstructions {G : SimpleGraph V}
    [∀ u : V, Fintype {x // x ≠ u}] [DecidableRel G.Adj]
    (noncolourable : ¬ G.Colorable 4) (deletions : ∀ u, (without G u).Colorable 4) :
    (∀ u v, ¬ OpenTwins G u v) ∧
      ∀ u, 4 ≤ (Finset.univ.filter fun x : {x // x ≠ u} => G.Adj u x).card := by
  constructor
  · intro u v twin
    exact noncolourable ((twin.colorable_iff 4).mpr (deletions u))
  · intro u
    by_contra! low
    obtain ⟨c⟩ := deletions u
    obtain ⟨d, hd, _⟩ := restore_of_three_neighbours u (fun x => c x)
      (fun _ _ a => c.valid a) (by omega)
    exact noncolourable ⟨SimpleGraph.Coloring.mk d (fun a => hd _ _ a)⟩

end FourColorNewProof

