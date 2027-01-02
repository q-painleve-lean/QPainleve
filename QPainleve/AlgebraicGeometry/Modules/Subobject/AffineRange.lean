/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic
public import Mathlib.AlgebraicGeometry.Modules.Tilde
import QPainleve.AlgebraicGeometry.Modules.Subobject.Image
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.HomExt
import TauCeti.Algebra.Category.ModuleCat.Subobject
import TauCeti.CategoryTheory.Subobject.Limits

/-! # Testing containment of image sheaves on affine opens -/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules.Hom

variable {X : Scheme.{u}} {A B M : X.Modules} (f : A ⟶ M) (g : B ⟶ M)
    [B.IsQuasicoherent] [M.IsQuasicoherent]

/-- Images of two maps can be compared on the sections of any affine open cover.
No monicity is required, so the criterion also applies to maps obtained by
non-flat pullback of inclusions. -/
theorem imageSubobject_le_iff_forall_range_appₗ_le [A.IsQuasicoherent]
    {ι : Type*} {U : ι → X.Opens} (hU : iSup U = ⊤) (ha : ∀ i, IsAffineOpen (U i)) :
    imageSubobject f ≤ imageSubobject g ↔
      ∀ i, LinearMap.range (f.appₗ (U i)) ≤ LinearMap.range (g.appₗ (U i)) := by
  have he := ShortComplex.exact_cokernel g
  have him : imageSubobject g = kernelSubobject (cokernel.π g) :=
    (ShortComplex.exact_iff_image_eq_kernel _).mp he
  have hr (i : ι) (x : Γ(M, U i)) :
      (cokernel.π g).app (U i) x = 0 ↔ x ∈ LinearMap.range (g.appₗ (U i)) := by
    rw [LinearMap.mem_range, coe_appₗ]
    exact exact_app_of_isAffineOpen he _ (ha i) x
  rw [him, imageSubobject_le_iff_factors, kernelSubobject_factors_iff]
  constructor
  · intro h i x hx
    obtain ⟨y, rfl⟩ := hx
    rw [← hr, appₗ_apply, ← ConcreteCategory.comp_apply, ← comp_app, h, zero_app]
    rfl
  · intro h
    refine hom_ext_of_iSup_eq_top_of_isAffineOpen hU ha fun i ↦ ?_
    ext x
    rw [comp_app, ConcreteCategory.comp_apply, zero_app]
    exact (hr i _).mpr (h i ⟨x, f.appₗ_apply _ _⟩)

/-- On an affine scheme it suffices to compare the actual ranges of the maps
on global sections. -/
theorem imageSubobject_le_iff_range_appₗ_top_le [A.IsQuasicoherent] [IsAffine X] :
    imageSubobject f ≤ imageSubobject g ↔
      LinearMap.range (f.appₗ ⊤) ≤ LinearMap.range (g.appₗ ⊤) := by
  simpa using imageSubobject_le_iff_forall_range_appₗ_le f g
    (U := fun _ : Unit ↦ ⊤) (by simp) (fun _ ↦ isAffineOpen_top X)

end AlgebraicGeometry.Scheme.Modules.Hom

namespace AlgebraicGeometry.Scheme.Modules

/-- For a morphism between quasi-coherent modules on an affine scheme,
the sections of the image are precisely the range on sections. -/
@[simp]
theorem range_moduleSpecΓFunctor_imageSubobject_arrow {R : CommRingCat.{u}}
    {M N : (Spec R).Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) :
    LinearMap.range (moduleSpecΓFunctor.map (imageSubobject f).arrow).hom =
      LinearMap.range (moduleSpecΓFunctor.map f).hom := by
  have := isQuasicoherent_imageSubobject f
  have : Epi (moduleSpecΓFunctor.map (factorThruImageSubobject f)) :=
    (ModuleCat.epi_iff_surjective _).mpr
      (TauCeti.AlgebraicGeometry.moduleSpecΓFunctor_map_surjective_of_epi_of_isQuasicoherent _)
  exact (ModuleCat.imageSubobject_eq_iff_range_eq _ _ _).mp
    (moduleSpecΓFunctor.imageSubobject_map_imageSubobject_arrow f)

local notation "S" U:arg =>
  LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map moduleSpecΓFunctor
    (Subobject.arrow U)))

/-- Global sections commute with arbitrary intersections of subobjects on an
affine scheme. A common section corresponds to a morphism from the structure
sheaf factoring through every member of the family. -/
@[simp]
theorem range_moduleSpecΓFunctor_iInf_arrow {I : Type*} {R : CommRingCat.{u}}
    {M : (Spec R).Modules} (U : I → Subobject M) : S (⨅ i, U i) = ⨅ i, S (U i) := by
  refine le_antisymm (le_iInf fun i ↦ ?_) fun x hx ↦ ?_
  · rw [← Subobject.ofLE_arrow (iInf_le U i), moduleSpecΓFunctor.map_comp, ModuleCat.hom_comp]
    exact LinearMap.range_comp_le_range _ _
  · let f : (show (Spec R).Modules from SheafOfModules.unit (Spec R).ringCatSheaf) ⟶ M :=
      M.unitHomEquivTop.symm (M.moduleSpecΓAddEquiv x)
    have hle : imageSubobject f ≤ ⨅ i, U i := le_iInf fun i ↦ by
      obtain ⟨y, hy⟩ := (Submodule.mem_iInf _).mp hx i
      let V : (Spec R).Modules := U i
      refine imageSubobject_le _ (V.unitHomEquivTop.symm (V.moduleSpecΓAddEquiv y)) ?_
      apply M.unitHomEquivTop.injective
      erw [unitHomEquivTop_comp, Equiv.apply_symm_apply, ← Hom.moduleSpecΓAddEquiv_naturality]
      exact (congrArg M.moduleSpecΓAddEquiv hy).trans (Equiv.apply_symm_apply _ _).symm
    let V : (Spec R).Modules := (⨅ i, U i : Subobject M)
    let g := factorThruImageSubobject f ≫ Subobject.ofLE _ _ hle
    refine ⟨V.moduleSpecΓAddEquiv.symm (V.unitHomEquivTop g), ?_⟩
    apply M.moduleSpecΓAddEquiv.injective
    rw [Hom.moduleSpecΓAddEquiv_naturality]
    erw [Equiv.apply_symm_apply, ← unitHomEquivTop_comp]
    have hg : g ≫ (⨅ i, U i).arrow = f := by
      rw [Category.assoc, Subobject.ofLE_arrow, imageSubobject_arrow_comp]
    erw [hg]
    exact Equiv.apply_symm_apply _ _

/-- If the intersection vanishes, there is no nonzero common section. -/
theorem iInf_range_eq_bot_of_iInf_eq_bot {I : Type*} {R : CommRingCat.{u}}
    {M : (Spec R).Modules} {U : I → Subobject M} (h : ⨅ i, U i = ⊥) : ⨅ i, S (U i) = ⊥ := by
  rw [← range_moduleSpecΓFunctor_iInf_arrow, h,
    Subobject.mk_eq_bot_iff_zero.mp (Subobject.mk_arrow (⊥ : Subobject M)),
    Functor.map_zero, ModuleCat.hom_zero, LinearMap.range_zero]

end AlgebraicGeometry.Scheme.Modules
