/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Laurent.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Module.LocalizedModule.Basic
import QPainleve.Algebra.Module.LocalizedModule.Semilinear
import Mathlib.RingTheory.Localization.Module

/-! # The shift on the rationalization of a Laurent representation -/

public noncomputable section

open scoped nonZeroDivisors
open LaurentPolynomial TauCeti

namespace QPainleve.IntegralTorus.Operators

variable {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M] {q : Kˣ}
    (p : Operators q (Module.End K M))
    [Module K[T;T⁻¹] M] [IsScalarTower K K[T;T⁻¹] M]
    (hx : Algebra.lsmul K K M (T 1 : K[T;T⁻¹]) = p.X.val)
    (L : Type*) [CommRing L] [Algebra K[T;T⁻¹] L] [IsFractionRing K[T;T⁻¹] L]
    {W : Type*} [AddCommGroup W] [Module K[T;T⁻¹] W] [Module L W]
    [IsScalarTower K[T;T⁻¹] L W]
    (f : M →ₗ[K[T;T⁻¹]] W) [IsLocalizedModule K[T;T⁻¹]⁰ f]

variable {τ : L →+* L}
    (ht : ∀ z, τ (algebraMap K[T;T⁻¹] L z) = algebraMap K[T;T⁻¹] L (rescale K q z))

include hx ht in
/-- A bijective shift extends uniquely along any localization at the regular
Laurent polynomials, over any compatible endomorphism of the total quotient ring. -/
theorem existsUnique_rationalShift :
    ∃! G : W →ₛₗ[τ] W, Function.Bijective G ∧ ∀ z, f (p.F.val z) = G (f z) := by
  simpa only [laurentShift_apply] using
    IsLocalizedModule.existsUnique_bijective_semilinear_of_map_eq L L f f (p.laurentShift hx)
      (MulEquivClass.map_nonZeroDivisors (rescaleEquiv q)) (p.laurentShift_bijective hx)
      (τ := τ) (fun z ↦ by
        change _ = algebraMap K[T;T⁻¹] L (rescaleEquiv q z)
        rw [ht, rescaleEquiv_apply])

/-- The invertible shift on any realization of the rationalized module. -/
def rationalShift : W →ₛₗ[τ] W :=
  (p.existsUnique_rationalShift hx L f ht).choose

theorem bijective_rationalShift : Function.Bijective (p.rationalShift hx L f ht) :=
  (p.existsUnique_rationalShift hx L f ht).choose_spec.1.1

@[simp] theorem rationalShift_apply (z : M) :
    p.rationalShift hx L f ht (f z) = f (p.F.val z) :=
  ((p.existsUnique_rationalShift hx L f ht).choose_spec.1.2 z).symm

theorem eq_rationalShift_iff (G : W →ₛₗ[τ] W) :
    G = p.rationalShift hx L f ht ↔ Function.Semiconj f p.F.val G := by
  constructor
  · rintro rfl z
    exact (p.rationalShift_apply hx L f ht z).symm
  · intro h
    have hs := span_eq_top_of_isLocalizedModule L K[T;T⁻¹]⁰ f (Submodule.span_univ (R := K[T;T⁻¹]))
    rw [Set.image_univ] at hs
    refine LinearMap.ext_on_range hs fun z ↦ ?_
    exact (h z).symm.trans (p.rationalShift_apply hx L f ht z).symm

end QPainleve.IntegralTorus.Operators
