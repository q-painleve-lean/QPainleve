/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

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

variable (hM : Function.Bijective (cohomologyBaseChange H (M ⊗ L) i))
    (hN : Function.Bijective (cohomologyBaseChange H (N ⊗ L) i))

/-- The canonical identification with the cohomology of the tensor product of pullbacks. -/
def twistedCohomologyBaseChangeEquiv :
    S ⊗[R] Cohomology (M ⊗ L) i ≃ₗ[S] Cohomology ((G).obj M ⊗ (G).obj L) i :=
  LinearEquiv.ofBijective _ ((bijective_twistedCohomologyBaseChange_iff H L M i).mpr hM)

@[simp]
theorem twistedCohomologyBaseChangeEquiv_apply (x : S ⊗[R] Cohomology (M ⊗ L) i) :
    twistedCohomologyBaseChangeEquiv H L i hM x = twistedCohomologyBaseChange H L M i x :=
  (rfl)

local notation "e(" h ")" => twistedCohomologyBaseChangeEquiv H L i h

/-- The action of an arbitrary map on the new scheme, expressed on the scalar
extensions of the two original cohomology modules. -/
def pullbackTwistedCohomologyMap :
    ((G).obj M ⟶ (G).obj N) →ₗ[S]
      S ⊗[R] Cohomology (M ⊗ L) i →ₗ[S] S ⊗[R] Cohomology (N ⊗ L) i :=
  (LinearEquiv.arrowCongr (σ₁₁' := RingHom.id S) (σ₂₂' := RingHom.id S)
    (σ₂₁' := RingHom.id S) (σ₁₂' := RingHom.id S) (e(hM)).symm (e(hN)).symm).toLinearMap.comp
    (twistedCohomologyMap S ((G).obj L) _ _ i)

theorem pullbackTwistedCohomologyMap_apply (f : (G).obj M ⟶ (G).obj N)
    (x : S ⊗[R] Cohomology (M ⊗ L) i) :
    pullbackTwistedCohomologyMap H L i hM hN f x =
      (e(hN)).symm (twistedCohomologyMap S ((G).obj L) _ _ i f (e(hM) x)) := by
  rw [pullbackTwistedCohomologyMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.arrowCongr_apply, LinearEquiv.symm_symm]

/-- On maps pulled back from the original scheme this is the usual extension
of the original cohomology map. -/
@[simp]
theorem pullbackTwistedCohomologyMap_map (f : M ⟶ N) :
    pullbackTwistedCohomologyMap H L i hM hN ((G).map f) =
      (twistedCohomologyMap R L M N i f).baseChange S := by
  refine LinearMap.ext fun x ↦ ?_
  rw [pullbackTwistedCohomologyMap_apply, LinearEquiv.symm_apply_eq,
    twistedCohomologyBaseChangeEquiv_apply, twistedCohomologyBaseChangeEquiv_apply]
  exact LinearMap.congr_fun (twistedCohomologyMap_comp_twistedCohomologyBaseChange H L i f) x

@[simp]
theorem pullbackTwistedCohomologyMap_id :
    pullbackTwistedCohomologyMap H L i hM hM (𝟙 _) = LinearMap.id := by
  rw [← (G).map_id, pullbackTwistedCohomologyMap_map, twistedCohomologyMap_id,
    LinearMap.baseChange_id]

theorem pullbackTwistedCohomologyMap_comp
    (hP : Function.Bijective (cohomologyBaseChange H (P ⊗ L) i))
    (f : (G).obj M ⟶ (G).obj N) (k : (G).obj N ⟶ (G).obj P) :
    pullbackTwistedCohomologyMap H L i hM hP (f ≫ k) =
      (pullbackTwistedCohomologyMap H L i hN hP k).comp
        (pullbackTwistedCohomologyMap H L i hM hN f) := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, pullbackTwistedCohomologyMap_apply,
    twistedCohomologyMap_comp, LinearEquiv.apply_symm_apply]

theorem surjective_pullbackTwistedCohomologyMap_iff (f : (G).obj M ⟶ (G).obj N) :
    Function.Surjective (pullbackTwistedCohomologyMap H L i hM hN f) ↔
      Function.Surjective (twistedCohomologyMap S ((G).obj L) _ _ i f) := by
  rw [show ⇑(pullbackTwistedCohomologyMap H L i hM hN f) =
      (e(hN)).symm.toEquiv ∘ (⇑(twistedCohomologyMap S ((G).obj L) _ _ i f) ∘ (e(hM)).toEquiv)
        from funext (pullbackTwistedCohomologyMap_apply H L i hM hN f),
    Equiv.comp_surjective, Equiv.surjective_comp]

/-- Characterize the action by the comparison on the tensor product itself. -/
theorem pullbackTwistedCohomologyMap_apply_eq_iff (a : (G).obj M ⟶ (G).obj N)
    (x : S ⊗[R] Cohomology (M ⊗ L) i) (y : S ⊗[R] Cohomology (N ⊗ L) i) :
    pullbackTwistedCohomologyMap H L i hM hN a x = y ↔
      cohomologyMapBaseLinear S Y (δ G M L ≫ (a ▷ (G).obj L) ≫ μ G N L) i
        (cohomologyBaseChange H (M ⊗ L) i x) = cohomologyBaseChange H (N ⊗ L) i y := by
  rw [pullbackTwistedCohomologyMap_apply, LinearEquiv.symm_apply_eq,
    twistedCohomologyBaseChangeEquiv_apply, twistedCohomologyBaseChangeEquiv_apply,
    twistedCohomologyBaseChange_apply, twistedCohomologyBaseChange_apply,
    twistedCohomologyMap_apply]
  have hδ : Function.Injective (cohomologyMapBaseLinear S Y (δ G N L) i) := by
    rw [coe_cohomologyMapBaseLinear]
    exact (cohomologyMap_bijective_of_isIso _ _).injective
  conv_rhs => rw [← hδ.eq_iff, ← LinearMap.comp_apply, ← cohomologyMapBaseLinear_comp,
    Category.assoc, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id,
    cohomologyMapBaseLinear_comp, LinearMap.comp_apply]

end CategoryTheory.CommSq
