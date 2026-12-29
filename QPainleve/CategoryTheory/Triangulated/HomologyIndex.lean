/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.HomologySerreClass
public import TauCeti.Algebra.Category.FGModuleCat.Exact
public import TauCeti.Algebra.Category.ModuleCat.Finrank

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

namespace ModuleCat

variable {R : Type u} [Ring R] [IsNoetherianRing R]

/-- Over a left Noetherian ring the finitely generated modules form a Serre class. -/
instance isFG_isSerreClass : (isFG.{v} R).IsSerreClass where

/-- An isomorphism modulo finitely generated modules, expressed in terms of the
ordinary linear kernel and quotient by the range. -/
theorem isoModSerre_isFG_iff {X Y : ModuleCat.{v} R} (f : X ⟶ Y) :
    (isFG R).isoModSerre f ↔
      Module.Finite R f.hom.ker ∧ Module.Finite R (Y ⧸ f.hom.range) :=
  and_congr ((isFG R).prop_iff_of_iso (kernelIsoKer f))
    ((isFG R).prop_iff_of_iso (cokernelIsoRangeQuotient f))

end ModuleCat

namespace CategoryTheory.Pretriangulated.Triangle

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
  {R : Type u} [Ring R] (T : Triangle D) (F : D ⥤ ModuleCat.{v} R) [F.IsHomological]
  [F.ShiftSequence ℤ] (hT : T ∈ distTriang D)

include hT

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

end CategoryTheory.Pretriangulated.Triangle

private theorem alternating_sum_adjacent {e a b : ℤ → ℕ} (d : ℤ) (hd : d.negOnePow = -1)
    (he : Function.HasFiniteSupport e) (h : ∀ i, e i = a i + b (i + d)) :
    (∑ᶠ i, (i.negOnePow : ℤ) * e i) =
      ∑ᶠ i, (i.negOnePow : ℤ) * ((a i : ℤ) - b i) := by
  let A (i : ℤ) := (i.negOnePow : ℤ) * a i
  let B (i : ℤ) := (i.negOnePow : ℤ) * b i
  have ha : Function.HasFiniteSupport A := by
    refine he.subset fun i hi hi' ↦ ?_
    have : e i = 0 := hi'
    rw [h] at this
    exact hi (by simp [A, (Nat.add_eq_zero_iff.mp this).1])
  have hb' : Function.HasFiniteSupport (fun i ↦ B (i + d)) := by
    refine he.subset fun i hi hi' ↦ ?_
    have : e i = 0 := hi'
    rw [h] at this
    exact hi (by simp [B, (Nat.add_eq_zero_iff.mp this).2])
  have hb : Function.HasFiniteSupport B := by
    refine (hb'.image (Equiv.addRight d)).subset fun i hi ↦ ?_
    exact ⟨i - d, by simpa [Function.mem_support] using hi, by simp⟩
  calc
    _ = ∑ᶠ i, (A i - B (i + d)) := by
      refine finsum_congr fun i ↦ ?_
      simp [h, A, B, Int.negOnePow_add, hd, mul_add]
    _ = (∑ᶠ i, A i) - ∑ᶠ i, B i := by
      rw [finsum_sub_distrib ha hb', ← finsum_comp_equiv (Equiv.addRight d) (f := B)]
      rfl
    _ = _ := by
      rw [← finsum_sub_distrib ha hb]
      exact finsum_congr fun i ↦ (mul_sub _ _ _).symm

namespace CategoryTheory.Pretriangulated.Triangle

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
  {R : Type u} [Ring R] [StrongRankCondition R] [HasRankNullity.{v} R]
  (T : Triangle D) (F : D ⥤ ModuleCat.{v} R) [F.IsHomological] [F.ShiftSequence ℤ]
  (hT : T ∈ distTriang D)

include hT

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
  refine alternating_sum_adjacent 1 Int.negOnePow_one ?_ fun i ↦ ?_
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
  refine alternating_sum_adjacent (-1) (by simp) ?_ fun i ↦ ?_
  · exact hb.subset fun i hi hz ↦ hi (ModuleCat.finrank_eq_zero_of_isZero hz)
  · have := hfin i
    rw [← sub_eq_add_neg]
    exact T.finrank_homology_obj₁ F hT i

end CategoryTheory.Pretriangulated.Triangle
