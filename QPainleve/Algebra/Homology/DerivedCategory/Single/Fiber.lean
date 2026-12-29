/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.CategoryTheory.Triangulated.HomologyShortExactSequence

/-! # The kernel and concentration of the fibre of a single map -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
    {A B : C} (u : A ⟶ B) (d : ℤ)
    {U : DerivedCategory C} {f : U ⟶ (singleFunctor _ d).obj A}
    {δ : (singleFunctor _ d).obj B ⟶ U⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f ((singleFunctor _ d).map u) δ ∈ distTriang _)

local notation "H" => homologyFunctor C

/-- In the degree of the two single objects, the fibre computes the kernel. -/
def homologyFiberSingleFunctorMapIsoKernel :
    (H d).obj U ≅ kernel u := by
  let T := Triangle.mk f ((singleFunctor _ d).map u) δ
  have : Epi (((H 0).shift (d - 1)).map T.mor₂) := epi_of_target_iso_zero _
    (isZero_homologyFunctor_obj_singleFunctor_obj B (show d - 1 ≠ d by omega)).isoZero
  let e := singleFunctorCompHomologyFunctorIso C d
  exact T.homologyIsoKernel (H 0) hT d ≪≫
    kernel.mapIso _ u (e.app A) (e.app B) (e.hom.naturality u)

/-- Under the kernel identification, the first arrow induces the kernel inclusion. -/
@[reassoc (attr := simp)]
theorem homologyFiberSingleFunctorMapIsoKernel_hom_ι :
    (homologyFiberSingleFunctorMapIsoKernel u d hT).hom ≫ kernel.ι u =
      (H d).map f ≫ (singleFunctorCompHomologyFunctorIso C d).hom.app A := by
  simp only [homologyFiberSingleFunctorMapIsoKernel, Triangle.mk_obj₂, Triangle.mk_obj₃,
    Triangle.mk_mor₂, Iso.trans_hom, Triangle.homologyIsoKernel_hom, kernel.mapIso_hom,
    Iso.app_hom, Category.assoc, kernel.lift_ι, Functor.id_obj]
  exact Triangle.homologyπ_kernel_ι_assoc _ _ hT d _

include hT

/-- The next degree of the fibre computes the cokernel of the map. -/
theorem nonempty_homology_fiber_singleFunctor_map_iso_cokernel :
    Nonempty ((H (d + 1)).obj U ≅ cokernel u) := by
  let T := Triangle.mk f ((singleFunctor _ d).map u) δ
  have : Mono (((H 0).shift (d + 1)).map T.mor₂) := mono_of_source_iso_zero _
    (isZero_homologyFunctor_obj_singleFunctor_obj A (show d + 1 ≠ d by omega)).isoZero
  have hc : (H (d + 1)).obj U ≅ cokernel ((H (d + 1 - 1)).map T.mor₂) :=
    T.homologyIsoCokernel (H 0) hT (d + 1)
  rw [add_sub_cancel_right] at hc
  let e := singleFunctorCompHomologyFunctorIso C d
  exact ⟨hc ≪≫ cokernel.mapIso _ u (e.app A) (e.app B) (e.hom.naturality u)⟩

/-- The fibre is concentrated in the same degree as the arrow precisely for epimorphisms. -/
theorem isZero_homology_fiber_singleFunctor_map_iff :
    (∀ i, i ≠ d → IsZero ((H i).obj U)) ↔ Epi u := by
  let T := Triangle.mk f ((singleFunctor _ d).map u) δ
  obtain ⟨i⟩ := nonempty_homology_fiber_singleFunctor_map_iso_cokernel u d hT
  constructor
  · intro h
    exact Preadditive.epi_of_cokernel_zero
      ((i.isZero_iff.mp (h _ (by omega))).eq_of_tgt _ _)
  · intro hu j hj
    by_cases h : j = d + 1
    · subst j
      exact i.isZero_iff.mpr (isZero_cokernel_of_epi u)
    exact T.isZero_homology_obj₁ (H 0) hT j
      (isZero_homologyFunctor_obj_singleFunctor_obj B (show j - 1 ≠ d by omega))
      (isZero_homologyFunctor_obj_singleFunctor_obj A hj)

end DerivedCategory
