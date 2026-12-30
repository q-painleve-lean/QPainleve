/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Linear
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-! # The adjunction comparison with global functions -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open CategoryTheory.MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

/-- The mate of the regular module comparison sends each scalar to the
corresponding global function on the scheme. -/
@[simp]
lemma pullbackTildeAdjunction_homEquiv_self_apply (r : R) :
    dsimp% only [Functor.comp_obj, evaluation_obj_obj]
      ((pullbackTildeAdjunction R X).homEquiv _ _ (pullbackTildeSelfIso R X).hom).hom r =
      baseRingToGlobalSections R X r := by
  let g := (pullbackTildeAdjunction R X).homEquiv _ _ (pullbackTildeSelfIso R X).hom
  have h : g.hom (1 : R) = (1 : Γ(X, ⊤)) := by
    dsimp only [g]
    rw [pullbackTildeAdjunction_homEquiv, pullbackTildeSelfIso_hom]
    erw [(pullbackPushforwardAdjunction (X ↘ Spec (.of R))).homEquiv_naturality_left
      (tildeSelf (R := .of R)).hom (pullbackObjUnitIso _).hom,
      pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom,
      Adjunction.homEquiv_unit]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, globalSectionsBaseSpecIso_inv_app_apply,
      globalSectionsModuleSpecΓLinearEquiv_symm_apply]
    erw [Hom.moduleSpecΓAddEquiv_naturality, TauCeti.AlgebraicGeometry.tilde_adjunction_unit]
    have ht (M : ModuleCat.{u} (.of R : CommRingCat)) (m : M) :
        (tilde M).moduleSpecΓAddEquiv ((tilde.toTildeΓNatIso (R := .of R)).hom.app M m) =
          tilde.toOpen M ⊤ m :=
      moduleSpecΓAddEquiv_toOpen_top M m
    erw [ht, TauCeti.AlgebraicGeometry.tilde_toOpen_one,
      pushforwardCompGlobalSectionsBaseIso_hom_app_apply]
    exact map_one (X ↘ Spec (.of R)).appTop.hom
  change g.hom r = _
  have hh := g.hom.map_smul r (1 : R)
  rw [smul_eq_mul, mul_one, h] at hh
  refine hh.trans ?_
  change ((X.baseRingToStructurePresheaf R).app (.op ⊤)) r * 1 = _
  rw [Scheme.baseRingToStructurePresheaf_app_top, CommRingCat.ofHom_apply, mul_one]

/-- The mate of the identification of the free rank-one sheaf with the structure
sheaf is invertible exactly when every global function is a unique scalar. -/
theorem isIso_pullbackTildeAdjunction_homEquiv_self_iff :
    IsIso ((pullbackTildeAdjunction R X).homEquiv _ _ (pullbackTildeSelfIso R X).hom) ↔
      Function.Bijective (baseRingToGlobalSections R X) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact Iff.of_eq (congrArg Function.Bijective
    (funext (pullbackTildeAdjunction_homEquiv_self_apply R X)))

end AlgebraicGeometry.Scheme.Modules
