/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.Twist.Pullback
public import QPainleve.AlgebraicGeometry.Cohomology.BaseChange.Composition

/-!
# Naturality of the action on twisted cohomology in the test algebra

A map defined over one test algebra acts on every further base change by
applying the algebra homomorphism to the coefficient factor. The map need
not descend to the original base.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct
open Functor.OplaxMonoidal Functor.LaxMonoidal
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Descent

universe u

open TauCeti.AlgebraicGeometry

namespace CategoryTheory.CommSq

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {S : Type u} [CommRing S] [Algebra R S] {Y : Scheme.{u}} [Y.Over (Spec (.of S))]
    {T : Type u} [CommRing T] [Algebra R T] {Z : Scheme.{u}} [Z.Over (Spec (.of T))]
    {g : Y ⟶ X}
    (H : CommSq g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (φ : S →ₐ[R] T) (f : Z ⟶ Y)
    (W : CommSq f (Z ↘ Spec (.of T)) (Y ↘ Spec (.of S))
      (Spec.map (CommRingCat.ofHom φ.toRingHom)))
    {k : Z ⟶ X} (w : f ≫ g = k)
    (K : CommSq k (Z ↘ Spec (.of T)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R T))))

variable (L : X.Modules) {M N : X.Modules} (i : ℕ)
    (hM : Function.Bijective (cohomologyBaseChange H (M ⊗ L) i))
    (hN : Function.Bijective (cohomologyBaseChange H (N ⊗ L) i))

local notation "G" => Scheme.Modules.pullback g
local notation "D" => Scheme.Modules.pullback k

include W in
/-- The action intertwines pullback of a morphism with change of coefficients
on each of the two modules. -/
theorem pullbackTwistedCohomologyMap_modulesPullHom_rTensor
    (kM : Function.Bijective (cohomologyBaseChange K (M ⊗ L) i))
    (kN : Function.Bijective (cohomologyBaseChange K (N ⊗ L) i))
    (a : (G).obj M ⟶ (G).obj N) (x : S ⊗[R] Cohomology (M ⊗ L) i) :
    pullbackTwistedCohomologyMap K L i kM kN (modulesPullHom a f k k w w)
        (φ.toLinearMap.rTensor _ x) =
      φ.toLinearMap.rTensor _ (pullbackTwistedCohomologyMap H L i hM hN a x) := by
  rw [pullbackTwistedCohomologyMap_apply_eq_iff]
  have he : modulesPullHom (δ G M L ≫ (a ▷ (G).obj L) ≫ μ G N L) f k k w w =
      δ D M L ≫ (modulesPullHom a f k k w w ▷ (D).obj L) ≫ μ D N L := by
    have e := pullHom_δ_comp_tensorHom_comp_μ a (𝟙 ((G).obj L)) f k k w w
    rw [← modulesPullHom_eq_pullHom a, ← modulesPullHom_eq_pullHom (𝟙 ((G).obj L)),
      modulesPullHom_id] at e
    rw [← tensorHom_id, ← tensorHom_id, modulesPullHom_eq_pullHom]
    exact e
  rw [← he]
  exact cohomologyMapBaseLinear_modulesPullHom_of_eq H φ f W w K _ i x _
    ((pullbackTwistedCohomologyMap_apply_eq_iff H L i hM hN a x _).mp rfl)

end CategoryTheory.CommSq
