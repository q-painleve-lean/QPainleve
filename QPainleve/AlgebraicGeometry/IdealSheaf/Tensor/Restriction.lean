/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.MayerVietoris
public import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.Sequence

/-! # Restriction to nested closed subschemes on global sections -/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}}

variable {I J : X.IdealSheafData} (h : I ≤ J) (M : X.Modules)

local notation "F" => inclusion h
local notation "e" => inclusion_subschemeι h

variable (k : Type u) [CommRing k] [X.Over (Spec (.of k))]

/-- The section of the pullback represented by a degree-zero tensor class. -/
def tensorRestrictionSection (I : X.IdealSheafData)
    (x : Cohomology (M ⊗ I.pushforwardSubscheme) 0) :
    Γ((pullback I.subschemeι).obj M, ⊤) :=
  (I.tensorPushforwardSubschemeHom M).app ⊤ (cohomologyZeroEquiv _ x)

theorem tensorRestrictionSection_def (I : X.IdealSheafData)
    (x : Cohomology (M ⊗ I.pushforwardSubscheme) 0) :
    tensorRestrictionSection M I x =
      (I.tensorPushforwardSubschemeHom M).app ⊤ (cohomologyZeroEquiv _ x) := (rfl)

@[simp]
theorem tensorRestrictionSection_add (I : X.IdealSheafData)
    (x y : Cohomology (M ⊗ I.pushforwardSubscheme) 0) :
    tensorRestrictionSection M I (x + y) =
      tensorRestrictionSection M I x + tensorRestrictionSection M I y := by
  simp only [tensorRestrictionSection_def, map_add]
  rfl

@[simp]
theorem tensorRestrictionSection_zero (I : X.IdealSheafData) :
    tensorRestrictionSection M I 0 = 0 := by
  rw [tensorRestrictionSection_def, map_zero, map_zero]
  rfl

/-- Tensor restriction on degree-zero classes pulls sections back along the inclusion. -/
theorem tensorRestrictionSection_map (x : Cohomology (M ⊗ I.pushforwardSubscheme) 0) :
    (((pullbackCongr e).inv.app M ≫ (pullbackComp F I.subschemeι).inv.app M).app ⊤)
      (tensorRestrictionSection M J
        ((cohomologyFunctor X 0).map (M ◁ pushforwardSubschemeMap h) x)) =
    (F).pullbackSectionsLE ((pullback I.subschemeι).obj M) ⊤ ⊤ (by simp)
      (tensorRestrictionSection M I x) := by
  have eq := congrArg (fun φ ↦ φ.app ⊤ (cohomologyZeroEquiv _ x)) (tensorRestriction_unit h M)
  simp only [Modules.Hom.comp_app, ConcreteCategory.comp_apply, pushforward_map_app,
    pushforwardComp_hom_app_app, pushforwardCongr_inv_app_app] at eq
  erw [tensorRestrictionSection_def M J, cohomologyZeroEquiv_naturality,
    tensorRestrictionSection_def M I, Scheme.Hom.pullbackSectionsLE_top,
    Scheme.Hom.pullbackSections_apply]
  erw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id] at eq
  rw [Modules.Hom.comp_app]
  exact eq

/-- For a vector bundle the section comparison is bijective, so it transports both
injectivity and surjectivity of restriction. -/
theorem bijective_tensorRestrictionSection (I : X.IdealSheafData)
    (E : FiniteLocallyFreeSheaf X) : Function.Bijective (tensorRestrictionSection E.obj I) := by
  have := I.isIso_tensorPushforwardSubschemeHom E
  exact (ConcreteCategory.bijective_of_isIso
    ((I.tensorPushforwardSubschemeHom E.obj).app ⊤)).comp (cohomologyZeroEquiv _).bijective

/-- The base-linear comparison between degree-zero tensor classes and actual sections. -/
def tensorRestrictionSectionLinearMap (I : X.IdealSheafData) :
    Cohomology (M ⊗ I.pushforwardSubscheme) 0 →ₗ[k] Γ((pullback I.subschemeι).obj M, ⊤) :=
  (pushforwardGlobalSectionsBaseLinearEquiv k I.subschemeι _).toLinearMap ∘ₗ
    (cohomologyZeroBaseLinearEquiv k X _).toLinearMap ∘ₗ
      cohomologyMapBaseLinear k X (I.tensorPushforwardSubschemeHom M) 0

@[simp] theorem tensorRestrictionSectionLinearMap_apply (I : X.IdealSheafData)
    (x : Cohomology (M ⊗ I.pushforwardSubscheme) 0) :
    tensorRestrictionSectionLinearMap M k I x = tensorRestrictionSection M I x := by
  rw [tensorRestrictionSectionLinearMap, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    cohomologyZeroBaseLinearEquiv_naturality,
    cohomologyZeroBaseLinearEquiv_apply, tensorRestrictionSection_def]
  exact pushforwardGlobalSectionsBaseLinearEquiv_apply k I.subschemeι _ _

/-- For finite locally free coefficients the comparison is a linear equivalence. -/
def tensorRestrictionSectionLinearEquiv (I : X.IdealSheafData) (E : FiniteLocallyFreeSheaf X) :
    Cohomology (E.obj ⊗ I.pushforwardSubscheme) 0 ≃ₗ[k] Γ((pullback I.subschemeι).obj E.obj, ⊤) :=
  LinearEquiv.ofBijective (tensorRestrictionSectionLinearMap E.obj k I) (by
    simpa only [Function.Bijective, Function.Injective, Function.Surjective,
      tensorRestrictionSectionLinearMap_apply] using bijective_tensorRestrictionSection I E)

@[simp] theorem tensorRestrictionSectionLinearEquiv_apply (I : X.IdealSheafData)
    (E : FiniteLocallyFreeSheaf X) (x : Cohomology (E.obj ⊗ I.pushforwardSubscheme) 0) :
    tensorRestrictionSectionLinearEquiv k I E x = tensorRestrictionSection E.obj I x :=
  tensorRestrictionSectionLinearMap_apply E.obj k I x

/-- A vector bundle has surjective tensor restriction exactly when every section on the
smaller subscheme lifts along the inclusion. -/
theorem surjective_tensorRestrictionMap_iff_pullbackSectionsLE
    (E : FiniteLocallyFreeSheaf X) :
    Function.Surjective (tensorRestrictionMap k E.obj h) ↔
      Function.Surjective ((inclusion h).pullbackSectionsLE ((pullback I.subschemeι).obj E.obj)
        ⊤ ⊤ (by simp)) := by
  let c := (pullbackCongr (inclusion_subschemeι h)).inv.app E.obj ≫
    (pullbackComp (inclusion h) I.subschemeι).inv.app E.obj
  have hc := (ConcreteCategory.bijective_of_isIso (c.app ⊤)).comp
    (bijective_tensorRestrictionSection J E)
  rw [← Function.Surjective.of_comp_iff' hc, ← Function.Surjective.of_comp_iff _
    (bijective_tensorRestrictionSection I E).surjective]
  refine iff_of_eq (congrArg Function.Surjective (funext fun x ↦ ?_))
  simp only [Function.comp_apply, tensorRestrictionMap_def, cohomologyMapBaseLinear_apply]
  exact tensorRestrictionSection_map h E.obj x

end AlgebraicGeometry.Scheme.IdealSheafData
