/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.Sequence
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.ClosedImmersion

/-! # Restriction to nested closed subschemes on global sections -/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}}

section

variable (k : Type u) [CommRing k] [X.Over (Spec (.of k))] (E : X.Modules)
    {I J P : X.IdealSheafData}

/-- Restriction of sections from `V(I)` to `V(J)`, with both restrictions represented
by tensoring on the ambient scheme. -/
def tensorRestrictionMap (h : I ≤ J) :
    Cohomology (E ⊗ I.pushforwardSubscheme) 0 →ₗ[k]
      Cohomology (E ⊗ J.pushforwardSubscheme) 0 :=
  cohomologyMapBaseLinear k X ((tensorLeft E).map (pushforwardSubschemeMap h)) 0

theorem tensorRestrictionMap_def (h : I ≤ J) :
    tensorRestrictionMap k E h =
      cohomologyMapBaseLinear k X ((tensorLeft E).map (pushforwardSubschemeMap h)) 0 := by
  ext x
  rfl

/-- Restricting to the same subscheme gives the identity. -/
@[simp]
theorem tensorRestrictionMap_refl (I : X.IdealSheafData) :
    tensorRestrictionMap k E (le_refl I) = LinearMap.id := by
  rw [tensorRestrictionMap, pushforwardSubschemeMap_refl, CategoryTheory.Functor.map_id,
    cohomologyMapBaseLinear_id]

/-- Restrictions through nested closed subschemes compose. -/
@[simp]
theorem tensorRestrictionMap_comp (h : I ≤ J) (h' : J ≤ P) :
    tensorRestrictionMap k E h' ∘ₗ tensorRestrictionMap k E h =
      tensorRestrictionMap k E (h.trans h') := by
  rw [tensorRestrictionMap, tensorRestrictionMap, ← cohomologyMapBaseLinear_comp,
    ← Functor.map_comp, pushforwardSubschemeMap_comp]
  rfl

/-- Restricting a section twice agrees with restricting it directly. -/
@[simp]
theorem tensorRestrictionMap_comp_apply (h : I ≤ J) (h' : J ≤ P)
    (x : Cohomology (E ⊗ I.pushforwardSubscheme) 0) :
    tensorRestrictionMap k E h' (tensorRestrictionMap k E h x) =
      tensorRestrictionMap k E (h.trans h') x := by
  rw [← LinearMap.comp_apply, tensorRestrictionMap_comp]

/-- Restriction commutes with the maps on sections induced by a change of coefficients. -/
theorem tensorRestrictionMap_naturality {M N : X.Modules} (a : M ⟶ N) (h : I ≤ J) :
    cohomologyMapBaseLinear k X (a ▷ J.pushforwardSubscheme) 0 ∘ₗ tensorRestrictionMap k M h =
      tensorRestrictionMap k N h ∘ₗ cohomologyMapBaseLinear k X (a ▷ I.pushforwardSubscheme) 0 := by
  rw [tensorRestrictionMap, tensorRestrictionMap, ← cohomologyMapBaseLinear_comp,
    ← cohomologyMapBaseLinear_comp]
  exact congrArg (fun f ↦ cohomologyMapBaseLinear k X f 0) (whisker_exchange a _)

end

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

/-- The projection formula for a closed immersion identifies tensor classes
with sections of the pullback for arbitrary coefficients. -/
theorem bijective_tensorRestrictionSection (I : X.IdealSheafData) (E : X.Modules) :
    Function.Bijective (tensorRestrictionSection E I) := by
  have : IsIso (I.tensorPushforwardSubschemeHom E) := by
    rw [tensorPushforwardSubschemeHom_def]
    infer_instance
  exact (ConcreteCategory.bijective_of_isIso
    ((I.tensorPushforwardSubschemeHom E).app ⊤)).comp (cohomologyZeroEquiv _).bijective

/-- The base-linear comparison between degree-zero tensor classes and actual sections. -/
def tensorRestrictionSectionLinearMap (I : X.IdealSheafData) :
    Cohomology (M ⊗ I.pushforwardSubscheme) 0 →ₗ[k] Γ((pullback I.subschemeι).obj M, ⊤) :=
  (pushforwardGlobalSectionsBaseLinearEquiv k I.subschemeι _).toLinearMap ∘ₗ
    (cohomologyZeroBaseLinearEquiv k X _).toLinearMap ∘ₗ
      cohomologyMapBaseLinear k X (I.tensorPushforwardSubschemeHom M) 0

@[simp↓] theorem tensorRestrictionSectionLinearMap_apply (I : X.IdealSheafData)
    (x : Cohomology (M ⊗ I.pushforwardSubscheme) 0) :
    tensorRestrictionSectionLinearMap M k I x = tensorRestrictionSection M I x := by
  rw [tensorRestrictionSectionLinearMap, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    cohomologyZeroBaseLinearEquiv_naturality,
    cohomologyZeroBaseLinearEquiv_apply, tensorRestrictionSection_def]
  exact pushforwardGlobalSectionsBaseLinearEquiv_apply k I.subschemeι _ _

@[simp↓] theorem tensorRestrictionSection_smul (I : X.IdealSheafData) (a : k)
    (x : Cohomology (M ⊗ I.pushforwardSubscheme) 0) :
    tensorRestrictionSection M I (a • x) = a • tensorRestrictionSection M I x := by
  rw [← tensorRestrictionSectionLinearMap_apply M k I,
    ← tensorRestrictionSectionLinearMap_apply M k I]
  exact (tensorRestrictionSectionLinearMap M k I).map_smul a x

/-- The section comparison as a linear equivalence over the base ring. -/
def tensorRestrictionSectionLinearEquiv (I : X.IdealSheafData) (E : X.Modules) :
    Cohomology (E ⊗ I.pushforwardSubscheme) 0 ≃ₗ[k] Γ((pullback I.subschemeι).obj E, ⊤) :=
  LinearEquiv.ofBijective (tensorRestrictionSectionLinearMap E k I) (by
    simpa only [Function.Bijective, Function.Injective, Function.Surjective,
      tensorRestrictionSectionLinearMap_apply] using bijective_tensorRestrictionSection I E)

@[simp↓] theorem tensorRestrictionSectionLinearEquiv_apply (I : X.IdealSheafData)
    (E : X.Modules) (x : Cohomology (E ⊗ I.pushforwardSubscheme) 0) :
    tensorRestrictionSectionLinearEquiv k I E x = tensorRestrictionSection E I x :=
  tensorRestrictionSectionLinearMap_apply E k I x

@[simp] theorem tensorRestrictionSection_symm_apply (I : X.IdealSheafData)
    (s : Γ((pullback I.subschemeι).obj M, ⊤)) :
    tensorRestrictionSection M I ((tensorRestrictionSectionLinearEquiv k I M).symm s) = s := by
  rw [← tensorRestrictionSectionLinearEquiv_apply k, LinearEquiv.apply_symm_apply]

@[simp] theorem tensorRestrictionSectionLinearEquiv_symm_apply_section (I : X.IdealSheafData)
    (x : Cohomology (M ⊗ I.pushforwardSubscheme) 0) :
    (tensorRestrictionSectionLinearEquiv k I M).symm (tensorRestrictionSection M I x) = x := by
  rw [← tensorRestrictionSectionLinearEquiv_apply k, LinearEquiv.symm_apply_apply]

/-- Tensor restriction is surjective exactly when every section on the
smaller subscheme lifts along the inclusion. -/
theorem surjective_tensorRestrictionMap_iff_pullbackSectionsLE
    (E : X.Modules) :
    Function.Surjective (tensorRestrictionMap k E h) ↔
      Function.Surjective ((inclusion h).pullbackSectionsLE ((pullback I.subschemeι).obj E)
        ⊤ ⊤ (by simp)) := by
  let c := (pullbackCongr (inclusion_subschemeι h)).inv.app E ≫
    (pullbackComp (inclusion h) I.subschemeι).inv.app E
  have hc := (ConcreteCategory.bijective_of_isIso (c.app ⊤)).comp
    (bijective_tensorRestrictionSection J E)
  rw [← Function.Surjective.of_comp_iff' hc, ← Function.Surjective.of_comp_iff _
    (bijective_tensorRestrictionSection I E).surjective]
  refine iff_of_eq (congrArg Function.Surjective (funext fun x ↦ ?_))
  simp only [Function.comp_apply, tensorRestrictionMap_def, cohomologyMapBaseLinear_apply]
  exact tensorRestrictionSection_map h E x

end AlgebraicGeometry.Scheme.IdealSheafData
