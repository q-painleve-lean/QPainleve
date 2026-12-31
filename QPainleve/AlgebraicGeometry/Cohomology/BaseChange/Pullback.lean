/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.Integer
public import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Canonical

/-! # Action of arbitrary morphisms on the base changes of cohomology -/

public noncomputable section

open CategoryTheory TensorProduct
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
    {M N P : X.Modules} (i : ℕ)
    (hN : Function.Bijective (cohomologyBaseChange H N i))

local notation "G" => Scheme.Modules.pullback g
local notation "e(" h ")" => LinearEquiv.ofBijective _ h

/-- A map on the new scheme acts on extended cohomology as soon as the
comparison for the target is invertible. No descent of the map is required. -/
def pullbackCohomologyMap :
    ((G).obj M ⟶ (G).obj N) →ₗ[S] S ⊗[R] Cohomology M i →ₗ[S] S ⊗[R] Cohomology N i :=
  ((cohomologyMapBaseLinearHom S Y _ _ i).compl₂ (cohomologyBaseChange H M i)).compr₂
    (e(hN)).symm.toLinearMap

theorem pullbackCohomologyMap_apply (f : (G).obj M ⟶ (G).obj N)
    (x : S ⊗[R] Cohomology M i) :
    pullbackCohomologyMap H i hN f x =
      (e(hN)).symm (cohomologyMapBaseLinear S Y f i (cohomologyBaseChange H M i x)) := by
  rw [← cohomologyMapBaseLinearHom_apply]
  rfl

/-- The comparison equation characterizes the action on each element. -/
theorem pullbackCohomologyMap_apply_eq_iff (f : (G).obj M ⟶ (G).obj N)
    (x : S ⊗[R] Cohomology M i) (y : S ⊗[R] Cohomology N i) :
    pullbackCohomologyMap H i hN f x = y ↔
      cohomologyMapBaseLinear S Y f i (cohomologyBaseChange H M i x) =
        cohomologyBaseChange H N i y := by
  rw [pullbackCohomologyMap_apply, LinearEquiv.symm_apply_eq]
  rfl

/-- The base-change comparison intertwines the pullback action with the cohomology map. -/
@[simp]
theorem cohomologyBaseChange_pullbackCohomologyMap (f : (G).obj M ⟶ (G).obj N)
    (x : S ⊗[R] Cohomology M i) :
    cohomologyBaseChange H N i (pullbackCohomologyMap H i hN f x) =
      cohomologyMapBaseLinear S Y f i (cohomologyBaseChange H M i x) :=
  ((pullbackCohomologyMap_apply_eq_iff H i hN f x _).mp rfl).symm

/-- A morphism pulled back from the original scheme acts by extension of scalars. -/
@[simp]
theorem pullbackCohomologyMap_map (f : M ⟶ N) :
    pullbackCohomologyMap H i hN ((G).map f) =
      (cohomologyMapBaseLinear R X f i).baseChange S := by
  refine LinearMap.ext fun x ↦ (pullbackCohomologyMap_apply_eq_iff H i hN _ x _).mpr ?_
  exact LinearMap.congr_fun (cohomologyMapBaseLinear_comp_cohomologyBaseChange H f i) x

@[simp]
theorem pullbackCohomologyMap_id :
    pullbackCohomologyMap H i hN (𝟙 _) = LinearMap.id := by
  rw [← (G).map_id, pullbackCohomologyMap_map, cohomologyMapBaseLinear_id, LinearMap.baseChange_id]

theorem pullbackCohomologyMap_comp (hP : Function.Bijective (cohomologyBaseChange H P i))
    (f : (G).obj M ⟶ (G).obj N) (k : (G).obj N ⟶ (G).obj P) :
    pullbackCohomologyMap H i hP (f ≫ k) =
      (pullbackCohomologyMap H i hP k).comp (pullbackCohomologyMap H i hN f) := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, pullbackCohomologyMap_apply_eq_iff,
    cohomologyBaseChange_pullbackCohomologyMap, cohomologyBaseChange_pullbackCohomologyMap,
    cohomologyMapBaseLinear_comp, LinearMap.comp_apply]

/-- Surjectivity on the extended modules implies surjectivity on the
new scheme even when source cohomology does not commute with base change. -/
theorem surjective_cohomologyMapBaseLinear_of_surjective_pullbackCohomologyMap
    (f : (G).obj M ⟶ (G).obj N) (h : Function.Surjective (pullbackCohomologyMap H i hN f)) :
    Function.Surjective (cohomologyMapBaseLinear S Y f i) := by
  intro y
  obtain ⟨z, rfl⟩ := hN.surjective y
  obtain ⟨x, hx⟩ := h z
  exact ⟨_, (pullbackCohomologyMap_apply_eq_iff H i hN f x z).mp hx⟩

/-- For the converse it suffices that the source comparison be surjective. -/
theorem surjective_pullbackCohomologyMap_iff
    (hM : Function.Surjective (cohomologyBaseChange H M i)) (f : (G).obj M ⟶ (G).obj N) :
    Function.Surjective (pullbackCohomologyMap H i hN f) ↔
      Function.Surjective (cohomologyMapBaseLinear S Y f i) := by
  refine ⟨surjective_cohomologyMapBaseLinear_of_surjective_pullbackCohomologyMap H i hN f, ?_⟩
  intro h y
  obtain ⟨x, hx⟩ := (h.comp hM) (cohomologyBaseChange H N i y)
  exact ⟨x, (pullbackCohomologyMap_apply_eq_iff H i hN f x y).mpr hx⟩

end CategoryTheory.CommSq
