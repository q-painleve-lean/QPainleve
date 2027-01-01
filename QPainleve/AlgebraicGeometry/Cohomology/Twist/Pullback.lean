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

/-- The twisted comparison intertwines the pullback action with the twisted cohomology map. -/
@[simp]
theorem twistedCohomologyBaseChange_pullbackTwistedCohomologyMap (a : (G).obj M ⟶ (G).obj N)
    (x : S ⊗[R] Cohomology (M ⊗ L) i) :
    twistedCohomologyBaseChange H L N i (pullbackTwistedCohomologyMap H L i hN a x) =
      twistedCohomologyMap S ((G).obj L) _ _ i a (twistedCohomologyBaseChange H L M i x) :=
  ((pullbackTwistedCohomologyMap_apply_eq_iff H L i hN a x _).mp rfl).symm

/-- On maps pulled back from the original scheme this is the usual extension
of the original cohomology map. -/
@[simp]
theorem pullbackTwistedCohomologyMap_map (f : M ⟶ N) :
    pullbackTwistedCohomologyMap H L i hN ((G).map f) =
      (twistedCohomologyMap R L M N i f).baseChange S := by
  refine LinearMap.ext fun x ↦ (pullbackTwistedCohomologyMap_apply_eq_iff H L i hN _ x _).mpr ?_
  exact LinearMap.congr_fun (twistedCohomologyMap_comp_twistedCohomologyBaseChange H L i f) x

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

/-- With bijective comparison maps for both twisted modules, an isomorphism
acts bijectively on the extended cohomology groups. -/
theorem bijective_pullbackTwistedCohomologyMap_of_isIso
    (hM : Function.Bijective (cohomologyBaseChange H (M ⊗ L) i))
    (hN : Function.Bijective (cohomologyBaseChange H (N ⊗ L) i))
    (a : (G).obj M ⟶ (G).obj N) [IsIso a] :
    Function.Bijective (pullbackTwistedCohomologyMap H L i hN a) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨pullbackTwistedCohomologyMap H L i hM (inv a), fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← LinearMap.comp_apply, ← pullbackTwistedCohomologyMap_comp, IsIso.hom_inv_id,
      pullbackTwistedCohomologyMap_id, LinearMap.id_apply]
  · rw [← LinearMap.comp_apply, ← pullbackTwistedCohomologyMap_comp, IsIso.inv_hom_id,
      pullbackTwistedCohomologyMap_id, LinearMap.id_apply]

private theorem surjective_cohomologyMap_tensor_iff (f : (G).obj M ⟶ (G).obj N) :
    Function.Surjective (cohomologyMapBaseLinear S Y (δ G M L ≫ (f ▷ (G).obj L) ≫ μ G N L) i) ↔
      Function.Surjective (twistedCohomologyMap S ((G).obj L) _ _ i f) := by
  simp only [twistedCohomologyMap_apply, cohomologyMapBaseLinear_comp,
    LinearMap.coe_comp, coe_cohomologyMapBaseLinear, Function.comp_assoc]
  rw [Function.Surjective.of_comp_iff' (cohomologyMap_bijective_of_isIso (μ G N L) i),
    Function.Surjective.of_comp_iff _ (cohomologyMap_bijective_of_isIso (δ G M L) i).surjective]

/-- Surjectivity on the extended modules implies surjectivity on twisted cohomology. -/
theorem surjective_twistedCohomologyMap_of_surjective_pullbackTwistedCohomologyMap
    (f : (G).obj M ⟶ (G).obj N)
    (h : Function.Surjective (pullbackTwistedCohomologyMap H L i hN f)) :
    Function.Surjective (twistedCohomologyMap S ((G).obj L) _ _ i f) := by
  rw [pullbackTwistedCohomologyMap_apply] at h
  exact (surjective_cohomologyMap_tensor_iff (S := S) (g := g) L i f).mp
    (surjective_cohomologyMapBaseLinear_of_surjective_pullbackCohomologyMap H i hN _ h)

theorem surjective_pullbackTwistedCohomologyMap_iff
    (hM : Function.Surjective (cohomologyBaseChange H (M ⊗ L) i)) (f : (G).obj M ⟶ (G).obj N) :
    Function.Surjective (pullbackTwistedCohomologyMap H L i hN f) ↔
      Function.Surjective (twistedCohomologyMap S ((G).obj L) _ _ i f) := by
  rw [pullbackTwistedCohomologyMap_apply, surjective_pullbackCohomologyMap_iff H i hN hM,
    surjective_cohomologyMap_tensor_iff (S := S)]

end CategoryTheory.CommSq
