/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Perfect.Away
public import QPainleve.AlgebraicGeometry.Modules.Ext.ExceptionalLine
public import QPainleve.AlgebraicGeometry.Modules.Perfect.Generators
import QPainleve.CategoryTheory.Triangulated.Coevaluation.Existence
import TauCeti.Algebra.Homology.DerivedCategory.IdempotentComplete

/-! # Boundary presentations from an exceptional line bundle -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open DerivedCategory

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

open CategoryTheory.ObjectProperty CategoryTheory.MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

variable (L : InvertibleSheaf X)
    (D : Set X)

local notation "E" => (Functor.obj (singleFunctor X.Modules (0 : ℤ)) L.obj)
local notation "A" => (ObjectProperty.triangEnvelope (ObjectProperty.singleton E))

section

variable {k : Type u} [CommRing k] [X.Over (Spec (.of k))]

/-- Interior finiteness and projectivity suffice for the boundary presentation by the line
bundle. No adjoint on all perfect complexes is assumed. -/
theorem perfectAway_le_leftAdjointObjIsDefined_of_finite_projective_hom_shift
    (h₀ : Function.Surjective (baseRingToGlobalSections k X))
    (hH : ∀ i : ℕ, Subsingleton (Cohomology (𝟙_ X.Modules) (i + 1)))
    (hs : ∀ K, perfectAway D K → Set.Finite {n : ℤ | Nontrivial (K ⟶ E⟦n⟧)})
    (hf : ∀ K, perfectAway D K → ∀ n : ℤ, Module.Finite k (K ⟶ E⟦n⟧))
    (hp : ∀ K, perfectAway D K → ∀ n : ℤ, Module.Projective k (K ⟶ E⟦n⟧)) :
    perfectAway D ≤ (A).ι.leftAdjointObjIsDefined := by
  intro K hK
  exact leftAdjointObjIsDefined_of_finite_projective_hom_shift
    (subsingleton_hom_singleFunctor_shift L hH)
    (surjective_algebraMap_end_singleFunctor L h₀) (hs K hK) (hf K hK)
    (hp K hK)

end

variable {k : Type u} [Field k] [X.Over (Spec (.of k))]

/-- Interior finiteness suffices for the boundary presentation by the line
bundle. No adjoint on all perfect complexes is assumed. -/
theorem perfectAway_le_leftAdjointObjIsDefined_of_finite_hom_shift
    (h₀ : Function.Surjective (baseRingToGlobalSections k X))
    (hH : ∀ i : ℕ, Subsingleton (Cohomology (𝟙_ X.Modules) (i + 1)))
    (hs : ∀ K, perfectAway D K → Set.Finite {n : ℤ | Nontrivial (K ⟶ E⟦n⟧)})
    (hf : ∀ K, perfectAway D K → ∀ n : ℤ, Module.Finite k (K ⟶ E⟦n⟧)) :
    perfectAway D ≤ (A).ι.leftAdjointObjIsDefined :=
  perfectAway_le_leftAdjointObjIsDefined_of_finite_projective_hom_shift L D h₀ hH hs hf
    (fun _ _ _ ↦ inferInstance)

end AlgebraicGeometry.Scheme.Modules
