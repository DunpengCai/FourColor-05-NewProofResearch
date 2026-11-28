import FourColorNewProof.ExtensionChecker

namespace FourColorNewProof

variable {V W : Type*}

/-- Identify the two copies of the seam in their respective induced graphs. -/
def insideVertex {A B : Set V} : ↥(A ∩ B) → A := fun x => ⟨x, x.property.1⟩

def outsideVertex {A B : Set V} : ↥(A ∩ B) → B := fun x => ⟨x, x.property.2⟩

/-- A smaller piece that extendsSmaller the exterior colouring can be replaced by the
original piece whenever its boundary extension set is contained in the original's.
The conclusion retains the colouring of every exterior vertex, including the seam. -/
theorem replaceWithExterior (G : SimpleGraph V) {A B : Set V}
    (cover : ∀ x, x ∈ A ∨ x ∈ B)
    (edgeCover : ∀ ⦃x y⦄, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B))
    (smaller : SimpleGraph W) (smallBoundary : ↥(A ∩ B) → W)
    (transfer : ∀ β, Ext smaller smallBoundary β → Ext (G.induce A) insideVertex β)
    (outside : B → Fin 4) (outsideProper : Proper4 (G.induce B) outside)
    (extendsSmaller : Ext smaller smallBoundary (outside ∘ outsideVertex)) :
    ∃ c : V → Fin 4, Proper4 G c ∧ ∀ x : B, c x = outside x := by
  classical
  obtain ⟨inside, insideProper, agree⟩ := transfer _ extendsSmaller
  let c (x : V) := if h : x ∈ B then outside ⟨x, h⟩ else inside ⟨x, (cover x).resolve_right h⟩
  have outsideEq (x : B) : c x = outside x := by
    simp [c, x.property]
  have insideEq (x : A) : c x = inside x := by
    by_cases h : (x : V) ∈ B
    · exact (outsideEq ⟨x, h⟩).trans (agree ⟨x, x.property, h⟩).symm
    · simp [c, h]
  refine ⟨c, ?_, outsideEq⟩
  intro x y h
  rcases edgeCover h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [insideEq ⟨x, hx⟩, insideEq ⟨y, hy⟩]
    exact insideProper _ _ h
  · rw [outsideEq ⟨x, hx⟩, outsideEq ⟨y, hy⟩]
    exact outsideProper _ _ h

/-- A passing finite checker supplies the semantic hypothesis for arbitrary exteriors. -/
theorem replaceWithExterior_of_check (G : SimpleGraph V) {A B : Set V}
    (cover : ∀ x, x ∈ A ∨ x ∈ B)
    (edgeCover : ∀ ⦃x y⦄, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B))
    (smaller : SimpleGraph W) (smallBoundary : ↥(A ∩ B) → W)
    [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
    [Fintype ↥(A ∩ B)] [DecidableEq ↥(A ∩ B)]
    [DecidableRel (G.induce A).Adj] [DecidableRel smaller.Adj]
    (checked : checkReplacement (G.induce A) smaller insideVertex smallBoundary = true)
    (outside : B → Fin 4) (outsideProper : Proper4 (G.induce B) outside)
    (extendsSmaller : Ext smaller smallBoundary (outside ∘ outsideVertex)) :
    ∃ c : V → Fin 4, Proper4 G c ∧ ∀ x : B, c x = outside x :=
  replaceWithExterior G cover edgeCover smaller smallBoundary
    ((checkReplacement_iff _ _ _ _).mp checked) outside outsideProper extendsSmaller

end FourColorNewProof


