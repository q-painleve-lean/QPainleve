/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.LocalizedModule.Semilinear
public import TauCeti.Algebra.Polynomial.Laurent.RatFunc
public import TauCeti.FieldTheory.RatFunc.Mobius

/-! # Extending a Laurent difference operator to rational functions -/

public section

open scoped LaurentPolynomial nonZeroDivisors
open LaurentPolynomial TauCeti

variable {K : Type*} [Field K] {q : Kˣ}

/-- The Laurent embedding into the rational function field intertwines
the two rescalings with the same multiplier. -/
@[simp]
theorem TauCeti.RatFunc.rescale_laurentToRatFunc (q : Kˣ) (a : K[T;T⁻¹]) :
    TauCeti.RatFunc.rescale q (laurentToRatFunc K a) =
      laurentToRatFunc K (LaurentPolynomial.rescale K q a) := by
  have he : (TauCeti.RatFunc.rescale q).toAlgHom.comp (laurentToRatFunc K) =
      (laurentToRatFunc K).comp (LaurentPolynomial.rescale K q) := by
    apply LaurentPolynomial.algHom_ext
    simp [RatFunc.algebraMap_eq_C]
  exact DFunLike.congr_fun he a

/-- A bijective Laurent shift extends uniquely to a bijective rational shift,
with the standard rescaling on rational functions. No finiteness or order
hypothesis is necessary for the extension. -/
theorem LaurentPolynomial.existsUnique_ratFunc_shift
    {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [Module K[T;T⁻¹] M] [Module K[T;T⁻¹] N] [Module (RatFunc K) N]
    (f : M →ₗ[K[T;T⁻¹]] N) [IsLocalizedModule K[T;T⁻¹]⁰ f]
    {F : M →ₛₗ[(rescaleEquiv q).toRingEquiv.toRingHom] M} (hf : Function.Bijective F) :
    let : Algebra K[T;T⁻¹] (RatFunc K) := (laurentToRatFunc K).toRingHom.toAlgebra
    IsScalarTower K[T;T⁻¹] (RatFunc K) N →
      ∃! G : N →ₛₗ[(TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom] N,
        Function.Bijective G ∧ Function.Semiconj f F G := by
  intro alg ht
  have : IsFractionRing K[T;T⁻¹] (RatFunc K) := isFractionRing_ratFunc_of_laurent K
  have hq : (K[T;T⁻¹]⁰).map (rescaleEquiv q).toRingEquiv.toRingHom = K[T;T⁻¹]⁰ :=
    MulEquivClass.map_nonZeroDivisors (rescaleEquiv q)
  refine IsLocalizedModule.existsUnique_bijective_semilinear (RatFunc K) (RatFunc K)
    f f F (p := K[T;T⁻¹]⁰) (q := K[T;T⁻¹]⁰) (Submonoid.map_le_iff_le_comap.mp hq.le)
      ?_ hf ?_
  · intro t ht
    obtain ⟨r, hr, rfl⟩ := hq.ge ht
    exact ⟨r, hr, dvd_refl _⟩
  intro a
  change TauCeti.RatFunc.rescale q (laurentToRatFunc K a) =
    laurentToRatFunc K (rescaleEquiv q a)
  rw [TauCeti.RatFunc.rescale_laurentToRatFunc, rescaleEquiv_apply]
