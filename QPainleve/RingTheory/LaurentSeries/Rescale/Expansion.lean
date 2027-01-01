/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
public import TauCeti.RingTheory.LaurentSeries.Rescale
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower

/-! # Rescaling a Laurent expansion and its power series span -/

public section

open scoped LaurentSeries PowerSeries

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommSemiring R] (q : Rˣ)

open LaurentPolynomial in
/-- Rescaling before or after passage to Laurent series gives the same expansion. -/
@[simp] theorem rescale_toLaurentSeries (p : R[T;T⁻¹]) :
    rescale q (toLaurentSeries p) = toLaurentSeries (LaurentPolynomial.rescale R q p) := by
  ext n
  rw [coeff_rescale, coeff_toLaurentSeries, coeff_toLaurentSeries, LaurentPolynomial.coeff_rescale]

open LaurentPolynomial in
theorem rescale_algebraMap_laurentPolynomial (p : R[T;T⁻¹]) :
    rescale q (algebraMap R[T;T⁻¹] R⸨X⸩ p) =
      algebraMap R[T;T⁻¹] R⸨X⸩ (rescaleEquiv q p) := by
  rw [algebraMap_eq_toLaurentSeries, algebraMap_eq_toLaurentSeries, rescaleEquiv_apply,
    rescale_toLaurentSeries]

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [Module R⸨X⸩ M] [Module R⸨X⸩ N] [Module R⟦X⟧ M] [Module R⟦X⟧ N]
    [IsScalarTower R⟦X⟧ R⸨X⸩ M] [IsScalarTower R⟦X⟧ R⸨X⸩ N]

/-- A semilinear map for rescaling takes the power series span onto the span
of the images, without any injectivity condition on the map. -/
theorem image_span_powerSeries
    (f : M →ₛₗ[((rescale q).toRingEquiv : R⸨X⸩ →+* R⸨X⸩)] N) (s : Set M) :
    f '' (Submodule.span R⟦X⟧ s : Set M) = (Submodule.span R⟦X⟧ (f '' s) : Set N) := by
  let τ := PowerSeries.rescale (q : R)
  have : RingHomSurjective τ := by
    refine ⟨fun a ↦ ⟨PowerSeries.rescale (q⁻¹ : Rˣ).val a, ?_⟩⟩
    change PowerSeries.rescale (q : R) _ = a
    simp [PowerSeries.rescale_rescale]
  let g := f.restrictScalarsₛₗ (τ := τ) (rescale_coe q)
  have hg : ⇑g = ⇑f := LinearMap.coe_restrictScalarsₛₗ _ _
  simpa only [Submodule.map_coe, hg] using
    congrArg SetLike.coe (Submodule.map_span g s)

end TauCeti.LaurentSeries
