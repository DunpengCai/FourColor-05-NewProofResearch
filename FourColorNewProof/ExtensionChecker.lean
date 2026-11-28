import FourColorNewProof.BoundaryExtension

namespace FourColorNewProof

variable {V W I : Type*}

/-- Exhaustive finite search for a boundary extension. -/
def checkExtension [Fintype V] [DecidableEq V] [Fintype I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : I → V) (β : I → Fin 4) : Bool :=
  decide (∃ c : V → Fin 4, Proper4 G c ∧ ∀ i, c (b i) = β i)

theorem checkExtension_iff [Fintype V] [DecidableEq V] [Fintype I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : I → V) (β : I → Fin 4) :
    checkExtension G b β = true ↔ Ext G b β := by
  simp [checkExtension, Ext]

/-- Check every boundary colouring for the extension direction needed by replacement. -/
def checkReplacement [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype I] [DecidableEq I] (original : SimpleGraph V) [DecidableRel original.Adj]
    (smaller : SimpleGraph W) [DecidableRel smaller.Adj] (b : I → V) (b' : I → W) : Bool :=
  decide (∀ β : I → Fin 4,
    checkExtension smaller b' β = true → checkExtension original b β = true)

/-- Exact specification of the direct boundary-preserving replacement check. -/
theorem checkReplacement_iff [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype I] [DecidableEq I] (original : SimpleGraph V) [DecidableRel original.Adj]
    (smaller : SimpleGraph W) [DecidableRel smaller.Adj] (b : I → V) (b' : I → W) :
    checkReplacement original smaller b b' = true ↔
      ∀ β : I → Fin 4, Ext smaller b' β → Ext original b β := by
  simp only [checkReplacement, decide_eq_true_eq, checkExtension_iff]

end FourColorNewProof
