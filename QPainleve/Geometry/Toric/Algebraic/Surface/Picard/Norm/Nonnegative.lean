/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.RelationNorm.Basic
import Mathlib.Algebra.Field.ULift
import QPainleve.AlgebraicGeometry.Chow.RationalSurface.HodgeIndex
import QPainleve.Geometry.Toric.Algebraic.BaseChange.Rationality
import QPainleve.Geometry.Toric.Algebraic.Surface.Picard.Norm.Relation
import QPainleve.Geometry.Toric.Algebraic.Surface.StarSubdivision.RayInsertion
import QPainleve.LinearAlgebra.PerfectPairing.Neg
import TauCeti.Geometry.Toric.Algebraic.Fan.ProjectiveSpace.Basic
import TauCeti.LinearAlgebra.Matrix.Dual.Basic

/-!
# Nonnegativity of the toric relation norm

A nonzero radical relation lifts to an isotropic marked Picard class.
The exceptional coordinates are minus its multiplicities, so the toric part
has strictly positive square. The Hodge index inequality for the toric part
and Cauchy–Schwarz for the exceptional part bound all orthogonal squares.
-/

public section

open AlgebraicGeometry Module TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.Toric

namespace QPainleve.Toric

universe u

variable {ι : Type*} [Fintype ι] {N : Type u} [AddCommGroup N] (b : Basis (Fin 2) ℤ N)

private theorem nonneg_of_rays (K : Type u) [Field K] [IsAlgClosed K]
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} {Φ : Fan i} (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (s : ι → Φ.Ray) :
    let v := Fan.Ray.primitiveGenerator (Phi := Φ) ∘ s
    (relationNorm b v).radical ≠ ⊥ → ∀ x, 0 ≤ relationNorm b v x := by
  classical
  intro v hr x
  have hN : Module.finrank ℤ N = 2 := by simpa using finrank_eq_card_basis b
  let : Nonempty Φ.cones := hc.nonempty_cones
  let X := Φ.finiteFanScheme K
  let : X.IsProjectiveOver K := Φ.isProjectiveOver_finiteFanScheme_of_isComplete K hΦ hc b
  let : SmoothOfRelativeDimension 2 (X ↘ Spec (.of K)) := by
    rw [Φ.finiteFanScheme_over K]
    exact hN ▸ hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec K
  let B := intersectionBilinForm K X
  let E : LinearMap.BilinForm ℤ (ι → ℤ) := dotProductBilin ℤ ℤ
  let Q := B.prod (-E)
  let : LinearMap.IsPerfPair B := isPerfPair_intersectionBilinForm_of_isRationalOver K X
  let : LinearMap.IsPerfPair Q := inferInstance
  let L := (Fan.rayChargeKernelEquiv s).symm.trans
    (Fan.boundaryOrthogonalEquivChargeKernel K hΦ s Q).symm
  have hL (z w : (Fintype.linearCombination ℤ v).ker) :
      B (L z).val.1 (L w).val.1 - z.val ⬝ᵥ w.val = relationIntersectionForm b v z w := by
    have hh := LinearMap.congr_fun₂
      (Fan.boundaryOrthogonalEquivChargeKernel_symm_intersection K b hΦ hc s) z w
    change Q (L z).val (L w).val = relationIntersectionForm b v z w at hh
    have hs (x : (Fintype.linearCombination ℤ v).ker) : (L x).val.2 = -x.val :=
      (Fan.boundaryOrthogonalEquivChargeKernel_symm_snd K hΦ s B _).trans
        (congrArg Neg.neg (Fan.rayChargeKernelEquiv_symm_apply s x))
    simpa only [Q, E, LinearMap.BilinForm.prod_apply, LinearMap.BilinForm.neg_apply, hs,
      dotProductBilin_apply_apply, neg_dotProduct, dotProduct_neg, neg_neg, sub_eq_add_neg] using hh
  rw [radical_relationNorm] at hr
  obtain ⟨d, hd, hdne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr
  have horth (z : (Fintype.linearCombination ℤ v).ker) :
      B (L d).val.1 (L z).val.1 = d.val ⬝ᵥ z.val := by
    rw [← sub_eq_zero, hL, LinearMap.mem_ker.mp hd, LinearMap.zero_apply]
  have hne : d.val ≠ 0 := fun he ↦ hdne (Subtype.ext he)
  have hpos := Matrix.dotProduct_self_pos_iff.mpr hne
  have hindex := intersectionBilinForm_mul_apply_le_sq_of_isRationalOver K X
    (L d).val.1 (L x).val.1 ((horth d).symm ▸ hpos.le)
  rw [horth, horth] at hindex
  have hle := (mul_le_mul_iff_right₀ hpos).mp
    (hindex.trans (Matrix.dotProduct_sq_le_dotProduct_self_mul_dotProduct_self d.val x.val))
  rw [← sub_nonpos, hL, relationIntersectionForm_self] at hle
  exact neg_nonpos.mp hle

/-- For any finite family of primitive rank-two charges, a nonzero radical
forces the relation norm to be positive semidefinite. In particular this
applies under condition (R), allowing arbitrarily many labels on one ray. -/
theorem relationNorm_nonneg_of_radical_ne_bot (v : ι → N) (hv : ∀ j, IsPrimitive (v j))
    (hr : (relationNorm b v).radical ≠ ⊥) (x : (Fintype.linearCombination ℤ v).ker) :
    0 ≤ relationNorm b v x := by
  let : Module.Free ℤ N := Module.Free.of_basis b
  let : Module.Finite ℤ N := Module.Finite.of_basis b
  have hN : Module.finrank ℤ N = 2 := by simpa using finrank_eq_card_basis b
  let i := (TensorProduct.mk ℤ ℝ N 1).toAddMonoidHom
  have hi : IsIntegralLattice i := isIntegralLattice_mk_one
  -- Subdivide once for the set of rays, retaining the original multiplicity labels.
  let Φ := Fan.projectiveSpace b hi
  have hc : Φ.IsComplete := Fan.isComplete_projectiveSpace b hi
  obtain ⟨Ψ, hsub, hreg, hm⟩ := Φ.exists_regular_subdivision_containing_rays
    (Fan.isRegular_projectiveSpace b hi) hN (Set.finite_range v) (by
      rintro _ ⟨j, rfl⟩
      exact ⟨(hv j).ne_zero, Φ.mem_support.mpr (Φ.isComplete_iff.mp hc _)⟩)
  let s (j : ι) := Fan.Ray.ofPrimitiveGenerator (Φ := Ψ) (hv j) (hm _ ⟨j, rfl⟩)
  have he : Fan.Ray.primitiveGenerator (Phi := Ψ) ∘ s = v :=
    funext fun _ ↦ Fan.Ray.primitiveGenerator_ofPrimitiveGenerator _ _
  have hh : Ψ.IsComplete := hsub.isComplete_iff.mpr hc
  have h := nonneg_of_rays b (AlgebraicClosure (ULift.{u} ℚ)) hreg hh s
  dsimp only at h
  rw [he] at h
  exact h hr x

end QPainleve.Toric
