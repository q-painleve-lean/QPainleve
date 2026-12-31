/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.BaseChange.Pullback
public import QPainleve.AlgebraicGeometry.Cohomology.Twist.BaseChange

/-! # Action of arbitrary morphisms on the base changes of twisted cohomology -/

public noncomputable section

open CategoryTheory MonoidalCategory TensorProduct
open Functor.OplaxMonoidal Functor.LaxMonoidal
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
    (L : X.Modules) {M N P : X.Modules} (i : ℕ)

local notation "G" => Scheme.Modules.pullback g

variable (hN : Function.Bijective (cohomologyBaseChange H (N ⊗ L) i))

/-- The action of an arbitrary map on the new scheme, expressed on the scalar
extensions of the two original twisted cohomology modules. -/
def pullbackTwistedCohomologyMap :
    ((G).obj M ⟶ (G).obj N) →ₗ[S]
      S ⊗[R] Cohomology (M ⊗ L) i →ₗ[S] S ⊗[R] Cohomology (N ⊗ L) i :=
  (pullbackCohomologyMap H i hN).comp
    ((Linear.homCongr S (Functor.Monoidal.μIso G M L)
      (Functor.Monoidal.μIso G N L)).toLinearMap.comp
      ((tensorRight ((G).obj L)).mapLinearMap S))

theorem pullbackTwistedCohomologyMap_apply (a : (G).obj M ⟶ (G).obj N) :
    pullbackTwistedCohomologyMap H L i hN a =
      pullbackCohomologyMap H i hN (δ G M L ≫ (a ▷ (G).obj L) ≫ μ G N L) := by
  rw [pullbackTwistedCohomologyMap, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, Linear.homCongr_apply, Category.assoc]
  rfl

/-- For an arbitrary morphism on the new scheme, the two twisted comparisons
characterize its action on each element of scalar-extended cohomology. -/
theorem pullbackTwistedCohomologyMap_apply_eq_iff (a : (G).obj M ⟶ (G).obj N)
    (x : S ⊗[R] Cohomology (M ⊗ L) i) (y : S ⊗[R] Cohomology (N ⊗ L) i) :
    pullbackTwistedCohomologyMap H L i hN a x = y ↔
      twistedCohomologyMap S ((G).obj L) _ _ i a (twistedCohomologyBaseChange H L M i x) =
        twistedCohomologyBaseChange H L N i y := by
  rw [pullbackTwistedCohomologyMap_apply, pullbackCohomologyMap_apply_eq_iff,
    twistedCohomologyMap_apply, twistedCohomologyBaseChange_apply,
    twistedCohomologyBaseChange_apply]
  simp only [cohomologyMapBaseLinear_comp, LinearMap.comp_apply]
  rw [← Functor.Monoidal.μIso_hom G N L, ← Functor.Monoidal.μIso_inv G N L,
    ← cohomologyBaseLinearEquivOfIso_apply, ← cohomologyBaseLinearEquivOfIso_symm_apply,
    LinearEquiv.eq_symm_apply]

/-- On maps pulled back from the original scheme this is the usual extension
of the original cohomology map. -/
@[simp]
theorem pullbackTwistedCohomologyMap_map (f : M ⟶ N) :
    pullbackTwistedCohomologyMap H L i hN ((G).map f) =
      (twistedCohomologyMap R L M N i f).baseChange S := by
  rw [pullbackTwistedCohomologyMap_apply, Functor.OplaxMonoidal.δ_natural_left_assoc,
    Functor.Monoidal.δ_μ, Category.comp_id, pullbackCohomologyMap_map, twistedCohomologyMap_apply]

@[simp]
theorem pullbackTwistedCohomologyMap_id :
    pullbackTwistedCohomologyMap H L i hN (𝟙 _) = LinearMap.id := by
  rw [← (G).map_id, pullbackTwistedCohomologyMap_map, twistedCohomologyMap_id,
    LinearMap.baseChange_id]

theorem pullbackTwistedCohomologyMap_comp
    (hP : Function.Bijective (cohomologyBaseChange H (P ⊗ L) i))
    (f : (G).obj M ⟶ (G).obj N) (k : (G).obj N ⟶ (G).obj P) :
    pullbackTwistedCohomologyMap H L i hP (f ≫ k) =
      (pullbackTwistedCohomologyMap H L i hP k).comp
        (pullbackTwistedCohomologyMap H L i hN f) := by
  simp only [pullbackTwistedCohomologyMap_apply, ← pullbackCohomologyMap_comp,
    comp_whiskerRight, Category.assoc, Functor.Monoidal.μ_δ_assoc]

/-- Surjectivity on the extended modules implies surjectivity on twisted cohomology. -/
theorem surjective_twistedCohomologyMap_of_surjective_pullbackTwistedCohomologyMap
    (f : (G).obj M ⟶ (G).obj N)
    (h : Function.Surjective (pullbackTwistedCohomologyMap H L i hN f)) :
    Function.Surjective (twistedCohomologyMap S ((G).obj L) _ _ i f) := by
  intro y
  obtain ⟨z, rfl⟩ := ((bijective_twistedCohomologyBaseChange_iff H L N i).mpr hN).surjective y
  obtain ⟨x, hx⟩ := h z
  exact ⟨_, (pullbackTwistedCohomologyMap_apply_eq_iff H L i hN f x z).mp hx⟩

theorem surjective_pullbackTwistedCohomologyMap_iff
    (hM : Function.Surjective (cohomologyBaseChange H (M ⊗ L) i)) (f : (G).obj M ⟶ (G).obj N) :
    Function.Surjective (pullbackTwistedCohomologyMap H L i hN f) ↔
      Function.Surjective (twistedCohomologyMap S ((G).obj L) _ _ i f) := by
  refine ⟨surjective_twistedCohomologyMap_of_surjective_pullbackTwistedCohomologyMap H L i hN f, ?_⟩
  intro h y
  obtain ⟨z, hz⟩ := h (twistedCohomologyBaseChange H L N i y)
  obtain ⟨w, hw⟩ := (cohomologyMap_bijective_of_isIso (δ G M L) i).surjective z
  obtain ⟨x, hx⟩ := hM w
  refine ⟨x, ?_⟩
  rw [pullbackTwistedCohomologyMap_apply_eq_iff, twistedCohomologyBaseChange_apply, hx,
    coe_cohomologyMapBaseLinear, hw, hz]

end CategoryTheory.CommSq
