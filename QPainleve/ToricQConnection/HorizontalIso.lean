/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Horizontal
public import QPainleve.FieldTheory.FunctionField.Divisor.LocalFrames
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Nonzero horizontal maps on geometric fibres

For §3.7, a nonzero horizontal map out of a simple rational module of the
same rank as its target is generically invertible. Between equal-degree bundles,
integrality in the two families of local frames upgrades generic invertibility
to an isomorphism at every place. Any second horizontal map differs from the
first by a scalar in the constant field.
-/

public section

open scoped RatFunc
open Matrix TauCeti Module

namespace QPainleve.ToricQConnection

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K : Type*} [Field K] {n : ℕ} {q : Kˣ}
  {F H : (Fin n → RatFunc K) ≃ₛₗ[((TauCeti.RatFunc.rescale q).toRingEquiv :
    RatFunc K →+* RatFunc K)] (Fin n → RatFunc K)}
  {A : Matrix (Fin n) (Fin n) (RatFunc K)}

/- A nonzero horizontal matrix from a simple module between equal-rank bundles
is invertible over the rational function field. -/
private theorem isUnit_of_horizontal
    (hs : ∀ W : Submodule (RatFunc K) (Fin n → RatFunc K), Set.MapsTo F W W → W = ⊥ ∨ W = ⊤)
    (h : Function.Semiconj A.mulVec F H) (hA : A ≠ 0) : IsUnit A := by
  have hk : Set.MapsTo F (LinearMap.ker A.mulVecLin) (LinearMap.ker A.mulVecLin) := by
    intro x hx
    change A.mulVec (F x) = 0
    rw [h x, show A.mulVec x = 0 from hx, map_zero]
  rcases hs _ hk with hb | ht
  · exact Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp hb)
  · exact (hA (mulVecLin_injective ((LinearMap.ker_eq_top.mp ht).trans mulVecLin_zero.symm))).elim

/-- A nonzero regular horizontal matrix with simple source and target degree
at most the source degree, induces an isomorphism of all the local lattices.
Frames carry the rational basis into local coordinates. -/
theorem exists_isomorphism_of_horizontal
    (hs : ∀ W : Submodule (RatFunc K) (Fin n → RatFunc K), Set.MapsTo F W W → W = ⊥ ∨ W = ⊤)
    (h : Function.Semiconj A.mulVec F H) (hA : A ≠ 0)
    (G G' : LocalFrames K (RatFunc K) n)
    (hd : Divisor.degree G'.detDivisor ≤ Divisor.degree G.detDivisor)
    (hreg : ∀ (P : Place K (RatFunc K)) i j,
      ((G' P).val * A * ((G P)⁻¹).val) i j ∈ P.integers) :
    ∃ U : GL (Fin n) (RatFunc K), U.val = A ∧
      (G' * LocalFrames.ofRational (IsFunctionField.ratFunc K) U * G⁻¹).singularSupport = ∅ := by
  obtain ⟨U, rfl⟩ := isUnit_of_horizontal hs h hA
  refine ⟨U, rfl, LocalFrames.singularSupport_eq_empty_of_degree_nonpos
    (IsFunctionField.ratFunc K) _ ?_ ?_⟩
  · intro P i j
    rw [RestrictedProduct.mul_apply, RestrictedProduct.mul_apply, RestrictedProduct.inv_apply,
      LocalFrames.ofRational_apply]
    exact hreg P i j
  · rw [LocalFrames.detDivisor_mul, LocalFrames.detDivisor_mul, LocalFrames.detDivisor_ofRational,
      LocalFrames.detDivisor_inv, Divisor.degree_add, Divisor.degree_add, Divisor.degree_principal,
      Divisor.degree_neg, add_zero, ← sub_eq_add_neg, sub_nonpos]
    exact hd

/-- Over algebraically closed constants and for a shift of infinite order,
any nonzero horizontal map generates the horizontal maps by constant multiples. -/
theorem horizontal_iff_existsUnique_scalar [IsAlgClosed K] (hq : ¬IsOfFinOrder q)
    (hs : ∀ W : Submodule (RatFunc K) (Fin n → RatFunc K), Set.MapsTo F W W → W = ⊥ ∨ W = ⊤)
    (h : Function.Semiconj A.mulVec F H) (hA : A ≠ 0)
    {B : Matrix (Fin n) (Fin n) (RatFunc K)} :
    Function.Semiconj B.mulVec F H ↔ ∃! c : K, B = RatFunc.C c • A := by
  constructor
  case mpr =>
    rintro ⟨c, rfl, _⟩ x
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, h x, map_smulₛₗ]
    simp
  intro hB
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_of_horizontal hs h hA)
  let e := LinearEquiv.ofBijective A.mulVecLin ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  let d := e.symm.toLinearMap.comp B.mulVecLin
  have hd (x) : A.mulVec (d x) = B.mulVec x := e.apply_symm_apply _
  have hc : Function.Commute F d := by
    intro x
    apply hi
    rw [h, hd, hd, hB]
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_horizontal hq hs hc
  have he : B = RatFunc.C c • A := by
    apply Matrix.mulVecLin_injective
    refine LinearMap.ext fun x ↦ ?_
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.smul_mulVec, ← hd, hc]
    simp [Matrix.mulVec_smul]
  refine ⟨c, he, fun y hy ↦ ?_⟩
  exact RatFunc.C_injective (smul_left_injective (RatFunc K) hA (hy.symm.trans he))

end QPainleve.ToricQConnection
