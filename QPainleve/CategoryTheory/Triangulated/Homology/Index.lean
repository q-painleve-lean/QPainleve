/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Homology.SerreClass
public import QPainleve.Algebra.Category.ModuleCat.SerreClass
public import QPainleve.Algebra.BigOperators.Finsum.Int
public import TauCeti.Algebra.Category.ModuleCat.Finrank
public import Mathlib.Algebra.Module.FinitePresentation

/-!
# Index formulas for the fiber and cofiber

In a toric diagram the cohomology modules at vertices can be infinite dimensional.
Finite dimensionality of the cohomology of an edge cofiber or of the fiber computing
global sections is equivalent to finite dimensionality of all kernels and cokernels
on the corresponding cohomology maps. Over a left Noetherian ring the same criterion
holds for finite generation.

When the cohomology of the fiber or cofiber is finitely generated and supported in
finitely many degrees, its Euler characteristic can thus be computed entirely from
the kernels and cokernels. The fiber contributes kernel minus cokernel, the cofiber
contributes cokernel minus kernel. Neither calculation takes the difference of the
dimensions of the vertices themselves.
-/

public section

open CategoryTheory Limits Module

universe u v

namespace CategoryTheory.Pretriangulated.Triangle

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
  {R : Type u} [Ring R] (T : Triangle D) (F : D ⥤ ModuleCat.{v} R) [F.IsHomological]
  [F.ShiftSequence ℤ] (hT : T ∈ distTriang D)

include hT

/-- Finiteness of cohomology of the third term of a triangle in degree `i`.
Surjectivity of the first map in degree `i + 1` and finite presentation of
its target ensure finite generation of its kernel over any ring. -/
theorem finite_homology_obj₃_of_epi (i : ℤ) (he : Epi ((F.shift (i + 1)).map T.mor₁))
    (h₁ : Module.Finite R ((F.shift (i + 1)).obj T.obj₁))
    (h₂ : Module.Finite R ((F.shift i).obj T.obj₂))
    (hp : Module.FinitePresentation R ((F.shift (i + 1)).obj T.obj₂)) :
    Module.Finite R ((F.shift i).obj T.obj₃) := by
  let δ := (F.homologySequenceδ T i (i + 1) rfl).hom
  have hf : Module.Finite R δ.range := by
    have e := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
      (F.homologySequence_exact₁ T hT i (i + 1) rfl)
    rw [Module.Finite.iff_fg, show δ.range = _ from e]
    exact Module.FinitePresentation.fg_ker _
      ((ModuleCat.epi_iff_surjective ((F.shift (i + 1)).map T.mor₁)).mp he)
  refine Module.Finite.of_exact (f := ((F.shift i).map T.mor₂).hom) ?_ δ.surjective_rangeRestrict
  rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict]
  exact ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
    (F.homologySequence_exact₃ T hT i (i + 1) rfl)).symm

/-- Finiteness of the cofiber detects both the kernels and the quotients by the
ranges of all first-arrow cohomology maps, even for infinitely generated vertices. -/
theorem finite_homology_obj₃_iff [IsNoetherianRing R] :
    (∀ n : ℤ, Module.Finite R ((F.shift n).obj T.obj₃)) ↔
      ∀ n : ℤ, Module.Finite R ((F.shift n).map T.mor₁).hom.ker ∧
        Module.Finite R ((F.shift n).obj T.obj₂ ⧸ ((F.shift n).map T.mor₁).hom.range) := by
  simpa only [ModuleCat.isFG_iff, ModuleCat.isoModSerre_isFG_iff] using
    T.forall_prop_homology_obj₃_iff F hT (ModuleCat.isFG R)

/-- Finiteness of the fiber detects both the kernels and the quotients by the
ranges of all second-arrow cohomology maps, even for infinitely generated vertices. -/
theorem finite_homology_obj₁_iff [IsNoetherianRing R] :
    (∀ n : ℤ, Module.Finite R ((F.shift n).obj T.obj₁)) ↔
      ∀ n : ℤ, Module.Finite R ((F.shift n).map T.mor₂).hom.ker ∧
        Module.Finite R ((F.shift n).obj T.obj₃ ⧸ ((F.shift n).map T.mor₂).hom.range) := by
  simpa only [ModuleCat.isFG_iff, ModuleCat.isoModSerre_isFG_iff] using
    T.forall_prop_homology_obj₁_iff F hT (ModuleCat.isFG R)

variable [StrongRankCondition R] [HasRankNullity.{v} R]

/-- The dimension of the cofiber in degree `n` counts the cokernel in that degree
and the kernel one degree higher. -/
theorem finrank_homology_obj₃ (n : ℤ) [Module.Finite R ((F.shift n).obj T.obj₃)] :
    finrank R ((F.shift n).obj T.obj₃) =
      finrank R ((F.shift n).obj T.obj₂ ⧸ ((F.shift n).map T.mor₁).hom.range) +
      finrank R ((F.shift (n + 1)).map T.mor₁).hom.ker :=
  have : Module.Finite R (T.cofiberHomologySequence F hT n).X₂ := by
    simpa using (inferInstance : Module.Finite R ((F.shift n).obj T.obj₃))
  (T.cofiberHomologySequence_shortExact F hT n).moduleCat_finrank_eq_add.trans
    (congrArg₂ Nat.add (ModuleCat.cokernelIsoRangeQuotient _).toLinearEquiv.finrank_eq
      (ModuleCat.kernelIsoKer _).toLinearEquiv.finrank_eq)

/-- The dimension of the fiber in degree `n` counts the kernel in that degree
and the cokernel one degree lower. -/
theorem finrank_homology_obj₁ (n : ℤ) [Module.Finite R ((F.shift n).obj T.obj₁)] :
    finrank R ((F.shift n).obj T.obj₁) =
      finrank R ((F.shift n).map T.mor₂).hom.ker +
      finrank R ((F.shift (n - 1)).obj T.obj₃ ⧸ ((F.shift (n - 1)).map T.mor₂).hom.range) := by
  rw [add_comm]
  have : Module.Finite R (T.homologyShortExactSequence F hT n).X₂ := by
    simpa using (inferInstance : Module.Finite R ((F.shift n).obj T.obj₁))
  exact (T.homologyShortExactSequence_shortExact F hT n).moduleCat_finrank_eq_add.trans
    (congrArg₂ Nat.add (ModuleCat.cokernelIsoRangeQuotient _).toLinearEquiv.finrank_eq
      (ModuleCat.kernelIsoKer _).toLinearEquiv.finrank_eq)

/-- The Euler characteristic of an edge cofiber is the alternating sum of cokernel
dimensions minus kernel dimensions on the first arrow. Only the cofiber needs to
be bounded with finite cohomology. -/
theorem eulerChar_homology_obj₃
    (hfin : ∀ i : ℤ, Module.Finite R ((F.shift i).obj T.obj₃))
    (hb : Set.Finite {i : ℤ | ¬ IsZero ((F.shift i).obj T.obj₃)}) :
    (∑ᶠ i : ℤ, (i.negOnePow : ℤ) * finrank R ((F.shift i).obj T.obj₃)) =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) *
        ((finrank R ((F.shift i).obj T.obj₂ ⧸ ((F.shift i).map T.mor₁).hom.range) : ℤ) -
          finrank R ((F.shift i).map T.mor₁).hom.ker) := by
  refine finsum_negOnePow_mul_eq_sub_of_odd_shift 1 Int.negOnePow_one ?_ fun i ↦ ?_
  · exact hb.subset fun i hi hz ↦ hi (ModuleCat.finrank_eq_zero_of_isZero hz)
  · have := hfin i
    exact T.finrank_homology_obj₃ F hT i

/-- The Euler characteristic of a fiber, such as the complex of global sections,
is the alternating sum of the indices of the second-arrow cohomology maps. Only the
fiber needs to be bounded with finite cohomology. -/
theorem eulerChar_homology_obj₁
    (hfin : ∀ i : ℤ, Module.Finite R ((F.shift i).obj T.obj₁))
    (hb : Set.Finite {i : ℤ | ¬ IsZero ((F.shift i).obj T.obj₁)}) :
    (∑ᶠ i : ℤ, (i.negOnePow : ℤ) * finrank R ((F.shift i).obj T.obj₁)) =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) *
        ((finrank R ((F.shift i).map T.mor₂).hom.ker : ℤ) -
          finrank R ((F.shift i).obj T.obj₃ ⧸ ((F.shift i).map T.mor₂).hom.range)) := by
  refine finsum_negOnePow_mul_eq_sub_of_odd_shift (-1) (by simp) ?_ fun i ↦ ?_
  · exact hb.subset fun i hi hz ↦ hi (ModuleCat.finrank_eq_zero_of_isZero hz)
  · have := hfin i
    rw [← sub_eq_add_neg]
    exact T.finrank_homology_obj₁ F hT i

end CategoryTheory.Pretriangulated.Triangle
