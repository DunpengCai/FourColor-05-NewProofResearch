import FourColorNewProof.Deletion
import Mathlib.Topology.Path

namespace FourColorNewProof

universe u v

/-! The drawing specification and its injective restriction lemma below are adapted
from the indicated FourColorStudy commit in SOURCE_ORIGIN.md. -/
/-- A drawing by simple arcs in the real plane with its product topology. An arc is
specified for each orientation of an edge, with reverse parametrization in the opposite direction.
The image of an edge meets the vertex set only at its endpoints, and distinct edges can
meet only at common endpoints. -/
structure PlaneDrawing {V : Type u} (G : SimpleGraph V) where
  vertex : V ↪ (ℝ × ℝ)
  arc : ∀ {u v}, G.Adj u v → Path (vertex u) (vertex v)
  arc_injective : ∀ {u v} (h : G.Adj u v), Function.Injective (arc h)
  reverse_arc : ∀ {u v} (h : G.Adj u v), arc h.symm = (arc h).symm
  vertex_on_arc : ∀ {u v w} (h : G.Adj u v),
    vertex w ∈ Set.range (arc h) → w = u ∨ w = v
  intersection : ∀ {u v x y} (h : G.Adj u v) (k : G.Adj x y),
    ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) →
      Set.range (arc h) ∩ Set.range (arc k) ⊆ {vertex u, vertex v} ∩ {vertex x, vertex y}

/-- Geometric planarity is existence of a plane drawing. -/
def IsPlaneEmbeddable {V : Type u} (G : SimpleGraph V) : Prop :=
  Nonempty (PlaneDrawing G)

/-- The finite graph version specified for this project. -/
def FullGoal : Prop :=
  ∀ {V : Type u} [Finite V] (G : SimpleGraph V), IsPlaneEmbeddable G →
    ∃ c : V → Fin 4, ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v

/-- Restrict a drawing along an injective adjacency-preserving map. -/
def PlaneDrawing.comap {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (D : PlaneDrawing H) (f : G →g H) (hf : Function.Injective f) : PlaneDrawing G where
  vertex := (⟨f, hf⟩ : V ↪ W).trans D.vertex
  arc h := D.arc (f.map_adj h)
  arc_injective h := D.arc_injective (f.map_adj h)
  reverse_arc h := D.reverse_arc (f.map_adj h)
  vertex_on_arc h hw := by
    rcases D.vertex_on_arc (f.map_adj h) hw with heq | heq
    · exact Or.inl (hf heq)
    · exact Or.inr (hf heq)
  intersection h k hne := by
    apply D.intersection (f.map_adj h) (f.map_adj k)
    rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact hne (Or.inl ⟨hf h₁, hf h₂⟩)
    · exact hne (Or.inr ⟨hf h₁, hf h₂⟩)

/-- Vertex deletion retains a geometric drawing by induced restriction. -/
theorem without_isPlaneEmbeddable {V : Type u} {G : SimpleGraph V}
    (h : IsPlaneEmbeddable G) (u : V) : IsPlaneEmbeddable (without G u) := by
  obtain ⟨D⟩ := h
  exact ⟨D.comap ⟨Subtype.val, fun a => a⟩ Subtype.val_injective⟩

end FourColorNewProof
