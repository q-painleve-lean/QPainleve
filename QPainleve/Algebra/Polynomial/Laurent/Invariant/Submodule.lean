/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Polynomial.Laurent.Invariant.Ideal
public import QPainleve.Algebra.Module.LocalizedModule.Invariant
import QPainleve.Algebra.Module.Submodule.InvariantSaturation
import QPainleve.RingTheory.Noetherian.Semilinear
import TauCeti.Algebra.Polynomial.Laurent.PrincipalIdealRing
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Invariant submodules of a Laurent difference module

Let `F` be a surjective semilinear operator over `X ↦ q X` on a finite Laurent
module. When `q` has infinite order, every forward invariant submodule is saturated.
In particular the module and its invariant quotients are free, and the invariant
submodules can be recovered exactly from their rational spans.
-/

public section

open scoped nonZeroDivisors LaurentPolynomial
open LaurentPolynomial Submodule

namespace LaurentPolynomial

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K[T;T⁻¹] M]
    {q : Kˣ} {F : M →ₛₗ[(rescaleEquiv q).toRingEquiv.toRingHom] M}

/-- Every forward invariant submodule of a finite Laurent difference module
at infinite order is saturated, including the zero submodule. -/
theorem isClosed_saturation_of_mapsTo [Module.Finite K[T;T⁻¹] M]
    (hq : ¬ IsOfFinOrder q) (hf : Function.Surjective F)
    (P : Submodule K[T;T⁻¹] M) (hp : Set.MapsTo F P P) :
    (saturation K[T;T⁻¹]⁰).IsClosed P := by
  refine isClosed_saturation_of_comap_eq ?_ ?_ (comap_eq_self_of_mapsTo hf hp)
    (IsNoetherian.noetherian _)
  · intro r hr
    exact ⟨rescaleEquiv q r, map_mem_nonZeroDivisors _ (rescaleEquiv q).injective hr, dvd_refl _⟩
  · rintro I hi ⟨r, hr, hI⟩
    apply Ideal.eq_top_of_rescale (q := q⁻¹) (mt IsOfFinOrder.of_inv hq)
    · intro a ha
      apply hi
      change rescaleEquiv q (rescale K q⁻¹ a) ∈ I
      simpa using ha
    · rintro rfl
      exact nonZeroDivisors.ne_zero hr hI

variable [Module.Finite K[T;T⁻¹] M] (hq : ¬ IsOfFinOrder q) (hf : Function.Surjective F)

include hq hf

/-- An invariant quotient admits a Laurent basis. -/
theorem free_quotient_of_mapsTo {P : Submodule K[T;T⁻¹] M} (hp : Set.MapsTo F P P) :
    Module.Free K[T;T⁻¹] (M ⧸ P) := by
  have := isClosed_saturation_nonZeroDivisors_iff.mp
    (isClosed_saturation_of_mapsTo hq hf P hp)
  infer_instance

/-- Freeness of the ambient Laurent module requires no separate torsion assumption. -/
theorem free_of_rescale : Module.Free K[T;T⁻¹] M := by
  have ht := isClosed_saturation_of_mapsTo hq hf ⊥ (by
    intro x hx
    exact (congrArg F (show x = 0 from hx)).trans (map_zero F))
  have : Module.IsTorsionFree K[T;T⁻¹] M := by
    rw [isTorsionFree_iff_torsion_eq_bot]
    exact (bot_saturation _).symm.trans ((saturation _).isClosed_iff.mp ht)
  infer_instance

end LaurentPolynomial
