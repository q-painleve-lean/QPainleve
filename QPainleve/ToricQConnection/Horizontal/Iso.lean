/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Horizontal.Basic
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
  have hi := Function.Semiconj.bijective_of_semilinear (F := F.toLinearMap)
    (H := H.toLinearMap) (f := A.mulVecLin) h hs rfl
    (fun hz ↦ hA (Matrix.mulVecLin_injective (hz.trans Matrix.mulVecLin_zero.symm)))
  obtain ⟨U, rfl⟩ := Matrix.mulVec_injective_iff_isUnit.mp hi.injective
  exact ⟨U, rfl, LocalFrames.singularSupport_eq_empty_of_regular
    (IsFunctionField.ratFunc K) G G' U hd hreg⟩

/-- Over algebraically closed constants and for a shift of infinite order,
any nonzero horizontal map generates the horizontal maps by constant multiples. -/
theorem horizontal_iff_existsUnique_scalar [IsAlgClosed K] (hq : ¬IsOfFinOrder q)
    (hs : ∀ W : Submodule (RatFunc K) (Fin n → RatFunc K), Set.MapsTo F W W → W = ⊥ ∨ W = ⊤)
    (h : Function.Semiconj A.mulVec F H) (hA : A ≠ 0)
    {B : Matrix (Fin n) (Fin n) (RatFunc K)} :
    Function.Semiconj B.mulVec F H ↔ ∃! c : K, B = RatFunc.C c • A := by
  have hB := Function.Semiconj.iff_existsUnique_smul_of_semilinear (F := F)
    (H := H.toLinearMap) (f := A.mulVecLin) (g := B.mulVecLin) RatFunc.C
    (RatFunc.rescale_eq_self_iff_mem_range_C hq) hs rfl h
    (fun hz ↦ hA (Matrix.mulVecLin_injective (hz.trans Matrix.mulVecLin_zero.symm)))
  have he (c : K) : B.mulVecLin = RatFunc.C c • A.mulVecLin ↔ B = RatFunc.C c • A := by
    have hsm : (RatFunc.C c • A).mulVecLin = RatFunc.C c • A.mulVecLin := by
      refine LinearMap.ext fun x ↦ ?_
      rw [Matrix.mulVecLin_apply, LinearMap.smul_apply, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    rw [← hsm, Matrix.mulVecLin_inj]
  simp only [he] at hB
  exact hB

end QPainleve.ToricQConnection
