/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Basic
public import TauCeti.AlgebraicGeometry.Modules.Linear
import QPainleve.AlgebraicGeometry.VectorBundle.GenericFiber.Scalar

/-! # Invariant functions act on regular horizontal morphisms -/

public section

open CategoryTheory
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X}
    {E F : RationalDifferenceConnection σ}

/-- A global function fixed by the shift acts by a horizontal endomorphism. -/
theorem exists_hom_eq_globalSectionsSmul (E : RationalDifferenceConnection σ)
    (r : Γ(X, ⊤)) (hr : σ.hom.appTop r = r) :
    ∃ g : E ⟶ E, g.hom.hom.hom = Scheme.Modules.globalSectionsSmul E.bundle.obj r := by
  refine ⟨homMk (ObjectProperty.homMk (Scheme.Modules.globalSectionsSmul E.bundle.obj r)) ?_, ?_⟩
  · rw [pullback_map_globalSectionsSmul, hr]
    exact genericFiber_map_globalSectionsSmul_naturality E.connectionIso.hom r
  · rw [homMk_hom_hom]
    rfl

/-- For a shift over the base, all base multiples of a horizontal map are horizontal. -/
theorem exists_hom_eq_smul {R : Type u} [CommRing R] [X.Over (Spec (.of R))]
    [σ.hom.IsOver (Spec (.of R))] (f : E ⟶ F) (c : R) :
    ∃ g : E ⟶ F, g.hom.hom.hom = c • f.hom.hom.hom := by
  obtain ⟨g, hg⟩ := E.exists_hom_eq_globalSectionsSmul _ (σ.hom.appTop_baseRingToGlobalSections c)
  refine ⟨g ≫ f, ?_⟩
  rw [Scheme.Modules.smul_eq_globalSectionsSmul_comp, ← hg]
  rfl

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
