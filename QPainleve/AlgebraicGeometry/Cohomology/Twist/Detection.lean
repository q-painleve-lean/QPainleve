/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.Twist.Pullback
public import QPainleve.AlgebraicGeometry.Cohomology.BaseChange.Detection

/-! # Faithfulness and detection of epimorphisms on the base changes of twisted sections -/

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
    (L : X.Modules) {M N : X.Modules}

local notation "G" => Scheme.Modules.pullback g

variable (hN : Function.Bijective (cohomologyBaseChange H (N ⊗ L) 0))

/-- Global generation before base change suffices for the action on
the extended modules to distinguish arbitrary maps after base change. -/
theorem injective_pullbackTwistedCohomologyMap_zero
    [(tensorRight ((G).obj L)).Faithful] (σ : (M ⊗ L : X.Modules).GeneratingSections) :
    Function.Injective (pullbackTwistedCohomologyMap (M := M) H L 0 hN) := by
  intro f k he
  rw [pullbackTwistedCohomologyMap_apply, pullbackTwistedCohomologyMap_apply] at he
  have ht := injective_pullbackCohomologyMap_zero H hN σ he
  rw [cancel_epi, cancel_mono] at ht
  exact (tensorRight ((G).obj L)).map_injective ht

/-- If the twisted target is globally generated after base change,
surjectivity on the extended modules implies surjectivity of sheaves. -/
theorem epi_of_surjective_pullbackTwistedCohomologyMap_zero
    [(tensorRight ((G).obj L)).ReflectsEpimorphisms]
    (f : (G).obj M ⟶ (G).obj N)
    (σ : ((G).obj N ⊗ (G).obj L : Y.Modules).GeneratingSections)
    (h : Function.Surjective (pullbackTwistedCohomologyMap H L 0 hN f)) : Epi f := by
  rw [pullbackTwistedCohomologyMap_apply] at h
  have he := epi_of_surjective_pullbackCohomologyMap_zero H hN _
    (SheafOfModules.GeneratingSections.equivOfIso (Functor.Monoidal.μIso G N L) σ) h
  simp only [epi_comp_iff_of_epi, epi_comp_iff_of_isIso] at he
  exact (tensorRight ((G).obj L)).epi_of_epi_map he

end CategoryTheory.CommSq
