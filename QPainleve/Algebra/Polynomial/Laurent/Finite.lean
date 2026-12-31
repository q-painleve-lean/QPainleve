/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Polynomial.Laurent.Torsion
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Torsion
public import TauCeti.Algebra.Module.LocalizedModule.Saturation
import QPainleve.Algebra.Polynomial.Laurent.Span
import TauCeti.LinearAlgebra.End.AdicLocallyFinite

/-! # Finite-dimensional Laurent modules over a field -/

public section

open scoped nonZeroDivisors
open Submodule Module

namespace LaurentPolynomial

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [Module K[T;T⁻¹] M] [IsScalarTower K K[T;T⁻¹] M]

/-- A Laurent module is finite-dimensional over the field exactly when
it is finitely generated over the Laurent ring and torsion. -/
theorem finiteDimensional_iff_finite_and_torsion_eq_top :
    FiniteDimensional K M ↔ Module.Finite K[T;T⁻¹] M ∧ torsion K[T;T⁻¹] M = ⊤ := by
  let X := Algebra.lsmul K K M (T 1 : K[T;T⁻¹])
  have ht : X.IsLocallyFinite ⊥ ↔ torsion K[T;T⁻¹] M = ⊤ := by
    rw [End.isLocallyFinite_bot_iff_locallyFiniteSubmodule_eq_top,
      End.locallyFiniteSubmodule_lsmul_T_one, restrictScalars_eq_top_iff]
  constructor
  · intro h
    exact ⟨Module.Finite.of_restrictScalars_finite K _ _, ht.mp End.isLocallyFinite_of_finite⟩
  rintro ⟨h, htors⟩
  obtain ⟨s, hs, hspan⟩ := fg_def.mp (Module.Finite.fg_top (R := K[T;T⁻¹]) (M := M))
  obtain ⟨P, hp, hfin, hle⟩ :=
    (ht.mpr htors).exists_fg_mem_invtSubmodule (fg_span (R := K) hs)
  have := Module.Finite.iff_fg.mpr hfin
  have hi : Function.Injective X := (isUnit_T _).smul_bijective.injective
  have he : P.map X = P := Submodule.eq_of_le_of_finrank_le
    ((End.mem_invtSubmodule_iff_map_le X).mp hp) (P.equivMapOfInjective X hi).finrank_eq.le
  have hall : span K[T;T⁻¹] (P : Set M) = ⊤ := by
    apply top_unique
    rw [← hspan, span_le]
    exact fun _ hx ↦ subset_span (hle (subset_span hx))
  have htop : P = ⊤ := by
    rw [← (P.restrictScalars_span_laurent_eq_iff).mpr he, hall, restrictScalars_top]
  exact Module.Finite.of_fg_top (htop ▸ hfin)

end LaurentPolynomial

namespace Submodule

open LaurentPolynomial

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [Module K[T;T⁻¹] M] [IsScalarTower K K[T;T⁻¹] M]

/-- A Laurent subquotient is finite-dimensional precisely when it is finitely
generated over the Laurent ring and the rational spans are nested. -/
theorem finiteDimensional_subquotient_iff_finite_and_span_image_le
    (P Q : Submodule K[T;T⁻¹] M)
    {W : Type*} [AddCommMonoid W] [Module K[T;T⁻¹] W]
    (f : M →ₗ[K[T;T⁻¹]] W) [IsLocalizedModule K[T;T⁻¹]⁰ f]
    (L : Type*) [CommSemiring L] [Algebra K[T;T⁻¹] L] [IsLocalization K[T;T⁻¹]⁰ L]
    [Module L W] [IsScalarTower K[T;T⁻¹] L W] :
    FiniteDimensional K ((P.restrictScalars K).Subquotient (Q.restrictScalars K)) ↔
      Module.Finite K[T;T⁻¹] (P.Subquotient Q) ∧ span L (f '' P) ≤ span L (f '' Q) := by
  change FiniteDimensional K (P.Subquotient Q) ↔ _
  rw [LaurentPolynomial.finiteDimensional_iff_finite_and_torsion_eq_top,
    ← localized'_eq_span L K[T;T⁻¹]⁰ f P, ← localized'_eq_span L K[T;T⁻¹]⁰ f Q,
    (localized'gi L K[T;T⁻¹]⁰ f).gc P]
  simp only [comap_localized']
  exact and_congr_right' (torsion'_subquotient_eq_top_iff P Q _)

end Submodule
