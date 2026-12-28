/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Polynomial.Koszul
public import QPainleve.LinearAlgebra.TensorProduct.Koszul.Relation
import Mathlib.RingTheory.Finiteness.Descent

/-! # Presentations from a submodule reflecting membership under the variable -/

public noncomputable section

open Polynomial TensorProduct TauCeti

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {U : Submodule R M}
    [Module R[X] M] [IsScalarTower R R[X] M]
    (hu : U.comap (Algebra.lsmul R R M (X : R[X])) ≤ U)

/-- The only relations in the polynomial span of `U` arise from elements
of `U` taken back into `U` by `X`, provided membership in `U` is reflected by `X`. -/
theorem exact_koszulRelation :
    Function.Exact (koszulRelation (X : R[X]) hu le_rfl) (U.subtype.liftBaseChange R[X]) := by
  let V := U.comap (Algebra.lsmul R R M (X : R[X]))
  let i := U.subtype.baseChange R[X]
  let d := koszulDiff R (X : R[X]) M
  have hi : Function.Injective i :=
    Module.Flat.lTensor_preserves_injective_linearMap U.subtype U.subtype_injective
  have he : U.subtype.liftBaseChange R[X] =
      ((LinearMap.id : M →ₗ[R] M).liftBaseChange R[X]).comp i := by
    unfold i
    rw [← LinearMap.liftBaseChange_comp, LinearMap.id_comp]
  intro x
  rw [he, LinearMap.comp_apply, ← LinearMap.mem_ker, ← TauCeti.Polynomial.range_koszulDiff]
  constructor
  · rintro ⟨y, hy⟩
    have hm : y ∈ (U.baseChange R[X]).comap d := show d y ∈ LinearMap.range i from ⟨x, hy.symm⟩
    unfold d at hm
    rw [TauCeti.Polynomial.comap_koszulDiff_baseChange hu] at hm
    obtain ⟨w, hw⟩ : ∃ w, V.subtype.baseChange R[X] w = y := hm
    refine ⟨w, hi ?_⟩
    exact (DFunLike.congr_fun (subtype_comp_koszulRelation (X : R[X]) hu le_rfl) w).trans
      ((congrArg d hw).trans hy)
  · rintro ⟨w, rfl⟩
    exact ⟨_, (DFunLike.congr_fun (subtype_comp_koszulRelation (X : R[X]) hu le_rfl) w).symm⟩

include hu in
/-- If the generators are finitely presented over the coefficient ring,
finite presentation over the polynomial ring is equivalent to finite generation
of the submodule of generators taken back into the generators by `X`. -/
theorem finitePresentation_polynomial_iff [Module.FinitePresentation R U]
    (hs : span R[X] (U : Set M) = ⊤) :
    Module.FinitePresentation R[X] M ↔
      (U.comap (Algebra.lsmul R R M (X : R[X]))).FG := by
  let V := U.comap (Algebra.lsmul R R M (X : R[X]))
  let d := koszulRelation (X : R[X]) hu le_rfl
  have hd : Function.Injective d :=
    koszulRelation_injective _ _ _ TauCeti.Polynomial.koszulDiff_injective
  have he : Function.Surjective (U.subtype.liftBaseChange R[X]) := by
    rw [← LinearMap.range_eq_top, LinearMap.range_liftBaseChange, range_subtype, hs]
  rw [← Module.FinitePresentation.fg_ker_iff _ he, (exact_koszulRelation hu).linearMap_ker_eq,
    ← Module.Finite.iff_fg, ← Module.Finite.equiv_iff (LinearEquiv.ofInjective d hd),
    ← Module.Finite.iff_fg]
  refine ⟨fun h ↦ ?_, fun h ↦ inferInstance⟩
  cases subsingleton_or_nontrivial R
  · have : Subsingleton V := Module.subsingleton R _
    infer_instance
  · exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat R[X]

end Submodule
