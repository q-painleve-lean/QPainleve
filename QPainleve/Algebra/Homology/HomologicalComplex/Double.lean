/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.HomologicalComplex.Double
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels

/-! # Bicartesian squares and two-term complexes -/

public section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
    {ι : Type*} {c : ComplexShape ι} {i j : ι} (h : c.Rel i j) (hne : i ≠ j)
    {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'} {a : A ⟶ A'} {b : B ⟶ B'}

/-- A bicartesian square induces a quasi-isomorphism of two-term complexes. -/
theorem quasiIso_doubleMap_of_bicartesianSq
    [∀ k, (double f h).HasHomology k] [∀ k, (double g h).HasHomology k]
    (sq : BicartesianSq a f g b) :
    QuasiIso (doubleMap h hne a b sq.w) := by
  refine ⟨fun k ↦ ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  by_cases hi : k = i
  · subst k
    have : HasKernel f := HasLimit.mk ⟨_, doubleCyclesIsKernel f h hne⟩
    have : HasKernel g := HasLimit.mk ⟨_, doubleCyclesIsKernel g h hne⟩
    have := isIso_kernel_map_of_isPullback sq.toIsPullback.flip
    have eq : homologyMap (doubleMap h hne a b sq.w) i ≫
        (doubleHomologyIso₀ (hi₀₁ := h) hne (kernelIsKernel g)).hom =
        (doubleHomologyIso₀ (hi₀₁ := h) hne (kernelIsKernel f)).hom ≫
          kernel.map f g a b sq.w.symm := by
      rw [← cancel_epi ((double f h).homologyπ i), ← cancel_mono (kernel.ι g)]
      simp only [Fork.ofι_pt, homologyπ_naturality_assoc, Category.assoc, kernel.lift_ι]
      erw [homologyπ_doubleHomologyIso₀_hom_ι hne (kernelIsKernel g),
        homologyπ_doubleHomologyIso₀_hom_ι_assoc hne (kernelIsKernel f)]
      simp [doubleMap_f₀]
    rw [← isIso_comp_right_iff _ (doubleHomologyIso₀ (hi₀₁ := h) hne (kernelIsKernel g)).hom, eq]
    infer_instance
  by_cases hj : k = j
  · subst k
    have : HasCokernel f := HasColimit.mk ⟨_, doubleOpcyclesIsCokernel f h hne⟩
    have : HasCokernel g := HasColimit.mk ⟨_, doubleOpcyclesIsCokernel g h hne⟩
    have := isIso_cokernel_map_of_isPushout sq.toIsPushout.flip
    have eq : homologyMap (doubleMap h hne a b sq.w) j ≫
        (doubleHomologyIso₁ (hi₀₁ := h) hne (cokernelIsCokernel g)).hom =
        (doubleHomologyIso₁ (hi₀₁ := h) hne (cokernelIsCokernel f)).hom ≫
          cokernel.map f g a b sq.w := by
      rw [← cancel_epi ((double f h).homologyπ j)]
      simp [homologyπ_naturality_assoc, doubleMap_f₁]
    rw [← isIso_comp_right_iff _ (doubleHomologyIso₁ (hi₀₁ := h) hne (cokernelIsCokernel g)).hom,
      eq]
    infer_instance
  exact (isZero_double_homology f h k hi hj).isIso (isZero_double_homology g h k hi hj) _

variable {D : Type*} [Category* D] [HasZeroMorphisms D] [HasZeroObject D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms]

instance isIso_doubleToMapHomologicalComplex (f : A ⟶ B) :
    IsIso (doubleToMapHomologicalComplex F f h hne) := by
  have (k : ι) : IsIso ((doubleToMapHomologicalComplex F f h hne).f k) := by
    by_cases hi : k = i
    · subst k
      rw [doubleToMapHomologicalComplex_f₀]
      infer_instance
    by_cases hj : k = j
    · subst k
      rw [doubleToMapHomologicalComplex_f₁]
      infer_instance
    exact (isZero_double_X _ h k hi hj).isIso (F.map_isZero (isZero_double_X f h k hi hj)) _
  exact Hom.isIso_of_components _

/-- Compatibility of the two-term comparison with maps of arrows. -/
@[reassoc]
theorem doubleToMapHomologicalComplex_naturality (w : a ≫ g = f ≫ b) :
    doubleToMapHomologicalComplex F f h hne ≫
        (F.mapHomologicalComplex c).map (doubleMap h hne a b w) =
      doubleMap h hne (F.map a) (F.map b) (F.map_commSq ⟨w⟩).w ≫
        doubleToMapHomologicalComplex F g h hne := by
  apply from_double_hom_ext <;> simp

/-- A functor need only make this one square bicartesian for its termwise
image of the comparison of two-term complexes to be a quasi-isomorphism. -/
theorem quasiIso_map_doubleMap_of_bicartesianSq (w : a ≫ g = f ≫ b)
    [∀ k, (double (F.map f) h).HasHomology k] [∀ k, (double (F.map g) h).HasHomology k]
    [∀ k, ((F.mapHomologicalComplex c).obj (double f h)).HasHomology k]
    [∀ k, ((F.mapHomologicalComplex c).obj (double g h)).HasHomology k]
    (sq : BicartesianSq (F.map a) (F.map f) (F.map g) (F.map b)) :
    QuasiIso ((F.mapHomologicalComplex c).map (doubleMap h hne a b w)) := by
  have := quasiIso_doubleMap_of_bicartesianSq h hne sq
  rw [← quasiIso_iff_comp_left (doubleToMapHomologicalComplex F f h hne),
    doubleToMapHomologicalComplex_naturality]
  infer_instance

end HomologicalComplex
