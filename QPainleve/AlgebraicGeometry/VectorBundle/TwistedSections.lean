/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.Twist.Detection
public import TauCeti.AlgebraicGeometry.VectorBundle.Epimorphism

/-! # Detecting isomorphisms of bundles from the action on twisted sections -/

public section

open CategoryTheory MonoidalCategory TensorProduct
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

open TauCeti.AlgebraicGeometry

namespace CategoryTheory.CommSq

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {S : Type u} [CommRing S] [Algebra R S] {Y : Scheme.{u}} [Y.Over (Spec (.of S))]
    {g : Y ⟶ X}
    (H : CommSq g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (L : X.Modules) (E F : FiniteLocallyFreeSheaf X)

local notation "G" => Scheme.Modules.pullback g

variable (hE : Function.Bijective (cohomologyBaseChange H (E.obj ⊗ L) 0))
    (hF : Function.Bijective (cohomologyBaseChange H (F.obj ⊗ L) 0))

/-- When ranks allow, surjectivity on twisted sections detects
isomorphisms after arbitrary change of base. It suffices to compare the
ranks at points in the image of the new scheme. -/
theorem isIso_iff_surjective_pullbackTwistedCohomologyMap_zero
    [(tensorRight ((G).obj L)).ReflectsEpimorphisms]
    (σ : (F.obj ⊗ L : X.Modules).GeneratingSections)
    (hr : ∀ y : Y, E.rank (g y) ≤ F.rank (g y)) (f : (G).obj E.obj ⟶ (G).obj F.obj) :
    IsIso f ↔ Function.Surjective (pullbackTwistedCohomologyMap H L 0 hE hF f) := by
  constructor
  · intro hf
    rw [surjective_pullbackTwistedCohomologyMap_iff]
    exact (bijective_twistedCohomologyMap_of_isIso S ((G).obj L) 0 f).surjective
  · intro hf
    have := epi_of_surjective_pullbackTwistedCohomologyMap_zero H L hE hF f σ hf
    apply Hom.isIso_of_epi_of_rank_le (E := ⟨_, isFiniteLocallyFree_pullback g E.property⟩)
      (F := ⟨_, isFiniteLocallyFree_pullback g F.property⟩) f
    intro y
    simpa only [FiniteLocallyFreeSheaf.rank_mk_pullback_obj_apply] using hr y

end CategoryTheory.CommSq
