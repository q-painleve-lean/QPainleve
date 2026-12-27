/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.RelationNorm
public import TauCeti.Algebra.Module.Primitive.Basic
import QPainleve.Geometry.Toric.Fan.Picard.Norm.Relation
import QPainleve.Geometry.Toric.Fan.StarSubdivision.RayInsertion
import QPainleve.Geometry.Toric.Fan.Subdivision.Projective
import TauCeti.Geometry.Toric.Algebraic.Fan.ProjectiveSpace.Basic
import QPainleve.Geometry.Toric.Fan.Rationality
import QPainleve.AlgebraicGeometry.Chow.RationalSurface.Basic
import TauCeti.LinearAlgebra.Matrix.Dual.Basic
import TauCeti.LinearAlgebra.BilinearForm.HodgeIndex
import TauCeti.LinearAlgebra.QuadraticForm.LightCone
import Mathlib.Algebra.Field.ULift

/-!
# Nonnegativity of the toric relation norm

A nonzero radical relation lifts to an isotropic marked Picard class.
The exceptional coordinates are minus its multiplicities, so the toric part
has strictly positive square. The Hodge index inequality for the toric part
and Cauchy–Schwarz for the exceptional part bound all orthogonal squares.
-/

public section

open scoped TensorProduct
open AlgebraicGeometry Module TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.Toric

namespace QPainleve.Toric

universe u

variable {ι : Type*} [Fintype ι]

private theorem marked_nonpos (K : Type u) [Field K] [IsAlgClosed K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [X.IsProjectiveOver K] [IsIntegral X]
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))] [Scheme.IsRationalOver (X ↘ Spec (.of K))]
    (a x : Additive (LineBundleClass X)) (d y : ι → ℤ) (hd : d ≠ 0)
    (hd₀ : intersectionBilinForm K X a a = d ⬝ᵥ d)
    (hxy : intersectionBilinForm K X a x = d ⬝ᵥ y) :
    intersectionBilinForm K X x x ≤ y ⬝ᵥ y := by
  let B := realIntersectionBilinForm K X
  let v (z : Additive (LineBundleClass X)) := (1 : ℝ) ⊗ₜ[ℤ] z
  have hv (z w) : B (v z) (v w) = (intersectionBilinForm K X z w : ℝ) := by
    simp [B, v, intersectionBilinForm_apply]
  have hpos : 0 < d ⬝ᵥ d := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (d i)) ?_
    exact Ne.symm (mt dotProduct_self_eq_zero.mp hd)
  have ha : 0 < B.toQuadraticMap (v a) := by
    rw [LinearMap.BilinMap.toQuadraticMap_apply, hv, hd₀]
    exact_mod_cast hpos
  have := X.finite_picard_of_isRationalOver K
  obtain ⟨_, hsig, _⟩ := signature_realIntersectionBilinForm_of_isRationalOver K X
  have hperp (z) (hz : B z (v a) = 0) : B z z ≤ 0 := by
    refine QuadraticForm.apply_nonpos_of_mem_orthogonal
      (QuadraticMap.posDef_restrict_span_singleton ha) ?_ ?_
    · rw [finrank_span_singleton (show v a ≠ 0 from fun he ↦ by
        rw [he, map_zero] at ha
        exact ha.false)]
      exact hsig.le
    · refine LinearMap.BilinForm.mem_orthogonal_iff.mpr fun w hw ↦ ?_
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_smul_left,
        polar_realIntersectionBilinForm K, (isSymm_realIntersectionBilinForm K X).eq]
      rw [show realIntersectionBilinForm K X z (v a) = 0 from hz, mul_zero, smul_zero]
  have h := LinearMap.BilinForm.apply_mul_apply_le_sq
    (isSymm_realIntersectionBilinForm K X) ha.le hperp (v x)
  rw [hv, hv, hv, hd₀, hxy] at h
  have h' : (d ⬝ᵥ d) * intersectionBilinForm K X x x ≤ (d ⬝ᵥ y) ^ 2 := by exact_mod_cast h
  apply (mul_le_mul_iff_right₀ hpos).mp
  exact h'.trans (by simpa only [dotProduct, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d y)

variable {N : Type u} [AddCommGroup N] (b : Basis (Fin 2) ℤ N)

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
  let : Nontrivial N := ⟨b 0, 0, b.ne_zero _⟩
  have : Nonempty Φ.Ray := Φ.nonempty_ray_of_isComplete hc
  have : NeZero (Nat.card Φ.Ray) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨u, ⟨_, hu⟩, _⟩ := Fan.existsUnique_cyclicRayNumbering b hΦ hc
    (Classical.arbitrary Φ.Ray)
  let X := Φ.finiteFanScheme K
  let : X.IsProjectiveOver K := Φ.isProjectiveOver_finiteFanScheme_of_isComplete K hΦ hc b
  let : SmoothOfRelativeDimension 2 (X ↘ Spec (.of K)) := by
    rw [Φ.finiteFanScheme_over K]
    exact hN ▸ hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec K
  let B := intersectionBilinForm K X
  let E : LinearMap.BilinForm ℤ (ι → ℤ) := dotProductBilin ℤ ℤ
  let Q := B.prod (-E)
  let : LinearMap.IsPerfPair Q := by
    refine LinearMap.BilinForm.isPerfPair_prod_iff.mpr
      ⟨isPerfPair_intersectionBilinForm_of_isRationalOver K X, ?_⟩
    convert LinearMap.IsPerfPair.compl₁₂ E (LinearEquiv.neg ℤ) (LinearEquiv.refl ℤ _) using 1
    ext z w
    simp
  -- Compare the marked square with the charge pairing using the same ordered labels.
  let e := (Fan.boundaryOrthogonalEquivChargeKernel K hΦ s Q).symm
  let W := (Fintype.linearCombination ℤ v).ker
  let f : W ≃ₗ[ℤ] (Fan.rayChargeMap s).ker :=
    LinearEquiv.ofEq _ _ (by rw [Fan.rayChargeMap_eq_linearCombination])
  let L := e.toLinearMap.comp f.toLinearMap
  have hL (z : W) : B (L z).val.1 (L z).val.1 - z.val ⬝ᵥ z.val = -relationNorm b v z := by
    have hh := Fan.boundaryOrthogonalEquivChargeKernel_symm_norm K b hΦ hc u hu s (f z)
    simpa only [LinearMap.BilinForm.prod_apply, LinearMap.BilinForm.neg_apply,
      dotProductBilin_apply_apply, Fan.boundaryOrthogonalEquivChargeKernel_symm_snd,
      neg_dotProduct, dotProduct_neg, neg_neg, sub_eq_add_neg] using! hh
  obtain ⟨d, hd, hdne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr
  obtain ⟨hd₀, hdx⟩ := QuadraticMap.mem_radical_iff'.mp hd
  have hdpos : B (L d).val.1 (L d).val.1 = d.val ⬝ᵥ d.val := by
    rw [← sub_eq_zero, hL, hd₀, neg_zero]
  -- Polarize the square formula on the charge kernel.
  have horth : B (L d).val.1 (L x).val.1 = d.val ⬝ᵥ x.val := by
    have hh := hL (d + x)
    rw [hdx, ← hL x, map_add, Submodule.coe_add, Prod.fst_add, Submodule.coe_add,
      add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm x.val d.val] at hh
    have hsym : B.IsSymm := isSymm_intersectionBilinForm K X
    simp only [map_add, LinearMap.add_apply, hsym.eq (L x).val.1 (L d).val.1, hdpos] at hh
    omega
  have hne : d.val ≠ 0 := fun he ↦ hdne (Subtype.ext he)
  have hle := marked_nonpos K X _ _ _ _ hne hdpos horth
  rw [← sub_nonpos, hL] at hle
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
  have hi : IsIntegralLattice i :=
    isIntegralLattice_iff.mpr ⟨inferInstance, inferInstance, LinearEquiv.refl _ _, fun _ ↦ rfl⟩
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
  have hh : Ψ.IsComplete := Ψ.isComplete_iff.mpr fun x ↦ Ψ.mem_support.mp
    (hsub.support_eq.symm ▸ Φ.mem_support.mpr (Φ.isComplete_iff.mp hc x))
  have h := nonneg_of_rays b (AlgebraicClosure (ULift.{u} ℚ)) hreg hh s
  dsimp only at h
  rw [he] at h
  exact h hr x

end QPainleve.Toric
