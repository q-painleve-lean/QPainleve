/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.Twist.Pullback
import QPainleve.AlgebraicGeometry.Modules.Pullback.Generators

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

variable (hM : Function.Bijective (cohomologyBaseChange H (M ⊗ L) 0))
    (hN : Function.Bijective (cohomologyBaseChange H (N ⊗ L) 0))

/-- Global generation before base change suffices for the action on
the extended modules to distinguish arbitrary maps after base change. -/
theorem injective_pullbackTwistedCohomologyMap_zero
    [(tensorRight ((G).obj L)).Faithful] (σ : (M ⊗ L : X.Modules).GeneratingSections) :
    Function.Injective (pullbackTwistedCohomologyMap H L 0 hM hN) := by
  obtain ⟨τ⟩ := g.nonempty_generatingSections_pullback_tensor σ
  intro f k he
  apply injective_twistedCohomologyMap_zero S ((G).obj L) τ
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := (twistedCohomologyBaseChangeEquiv H L 0 hM).surjective y
  have hx := LinearMap.congr_fun he x
  rw [pullbackTwistedCohomologyMap_apply, pullbackTwistedCohomologyMap_apply] at hx
  exact (twistedCohomologyBaseChangeEquiv H L 0 hN).symm.injective hx

/-- If the twisted target is globally generated before base change,
surjectivity on the extended modules implies surjectivity of sheaves. -/
theorem epi_of_surjective_pullbackTwistedCohomologyMap_zero
    [(tensorRight ((G).obj L)).ReflectsEpimorphisms]
    (f : (G).obj M ⟶ (G).obj N) (σ : (N ⊗ L : X.Modules).GeneratingSections)
    (h : Function.Surjective (pullbackTwistedCohomologyMap H L 0 hM hN f)) : Epi f := by
  obtain ⟨τ⟩ := g.nonempty_generatingSections_pullback_tensor σ
  exact epi_of_surjective_twistedCohomologyMap_zero S ((G).obj L) f τ
    ((surjective_pullbackTwistedCohomologyMap_iff H L 0 hM hN f).mp h)

end CategoryTheory.CommSq
