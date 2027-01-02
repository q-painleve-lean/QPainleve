/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic
public import Mathlib.AlgebraicGeometry.Modules.Tilde
import QPainleve.CategoryTheory.Subobject.Image
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.HomExt
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Images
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
  have : (imageSubobject f : (Spec R).Modules).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
      (imageSubobjectIso f).symm (isQuasicoherent_image f)
  have : Epi (moduleSpecΓFunctor.map (factorThruImageSubobject f)) :=
    (ModuleCat.epi_iff_surjective _).mpr
      (TauCeti.AlgebraicGeometry.moduleSpecΓFunctor_map_surjective_of_epi_of_isQuasicoherent _)
  exact (ModuleCat.imageSubobject_eq_iff_range_eq _ _ _).mp
    (moduleSpecΓFunctor.imageSubobject_map_imageSubobject_arrow f)

end AlgebraicGeometry.Scheme.Modules
