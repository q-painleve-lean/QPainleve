/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
import QPainleve.Algebra.Polynomial.Laurent.Submodule

/-! # Recognizing a Laurent polynomial submodule by the local variable -/

public section

open scoped LaurentSeries LaurentPolynomial Pointwise
open LaurentPolynomial TauCeti.LaurentSeries

open scoped Polynomial PowerSeries in
/-- Polynomial scalars compatible with power series are also compatible
with Laurent polynomial scalars on a Laurent series module. -/
theorem QPainleve.laurentPolynomial_isScalarTower_of_laurentSeries (R V : Type*)
    [CommSemiring R]
    [AddCommMonoid V] [Module R[X] V] [Module R[T;T⁻¹] V] [Module R⟦X⟧ V] [Module R⸨X⸩ V]
    [IsScalarTower R[X] R⟦X⟧ V] [IsScalarTower R⟦X⟧ R⸨X⸩ V]
    [IsScalarTower R[T;T⁻¹] R⸨X⸩ V] : IsScalarTower R[X] R[T;T⁻¹] V := by
  have : IsScalarTower R[X] R⟦X⟧ R⸨X⸩ := .of_algebraMap_eq fun p ↦ by simp; rfl
  have := IsScalarTower.to₁₃₄ R[X] R⟦X⟧ R⸨X⸩ V
  exact IsScalarTower.to₁₂₄ R[X] R[T;T⁻¹] R⸨X⸩ V

namespace Submodule

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Module R⸨X⸩ M] [Module R[T;T⁻¹] M]
    [IsScalarTower R[T;T⁻¹] R⸨X⸩ M] [IsScalarTower R R[T;T⁻¹] M]

/-- An additive space of expansions is a Laurent polynomial submodule
exactly when multiplication by the local variable maps it onto itself. -/
theorem exists_restrictScalars_laurentPolynomial_iff (P : Submodule R M) :
    (∃ Q : Submodule R[T;T⁻¹] M, Q.restrictScalars R = P) ↔
      (unitX : R⸨X⸩ˣ) • (P : Set M) = P := by
  have he : (unitX : R⸨X⸩ˣ) • (P : Set M) =
      (P.map (Algebra.lsmul R R M (T 1 : R[T;T⁻¹])) : Set M) := by
    change (fun x : M ↦ (unitX : R⸨X⸩ˣ) • x) '' (P : Set M) = _
    rw [map_coe]
    apply Set.image_congr
    intro x _
    rw [Algebra.lsmul_apply, ← algebraMap_smul R⸨X⸩ (T 1 : R[T;T⁻¹]),
      algebraMap_eq_toLaurentSeries, toLaurentSeries_T, Units.smul_def, val_unitX]
  rw [he]
  constructor
  · rintro ⟨Q, rfl⟩
    rw [map_lsmul_T_restrictScalars]
  · intro h
    have hmap : P.map (Algebra.lsmul R R M (T 1 : R[T;T⁻¹])) = P := SetLike.coe_injective h
    exact ⟨laurentOfMapEq hmap, restrictScalars_laurentOfMapEq hmap⟩

section

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module R⸨X⸩ M] [IsScalarTower R R⸨X⸩ M]

/-- With the canonical Laurent polynomial action, a shift-stable coefficient
submodule is the underlying set of a Laurent polynomial submodule. -/
theorem exists_laurentPolynomial_of_unitX_smul_eq (P : Submodule R M)
    (hz : (unitX : R⸨X⸩ˣ) • (P : Set M) = P) :
    letI := Module.compHom M (algebraMap R[T;T⁻¹] R⸨X⸩)
    ∃ Q : Submodule R[T;T⁻¹] M, (Q : Set M) = P := by
  let := Module.compHom M (algebraMap R[T;T⁻¹] R⸨X⸩)
  have := IsScalarTower.of_compHom R[T;T⁻¹] R⸨X⸩ M
  have := IsScalarTower.to₁₂₄ R R[T;T⁻¹] R⸨X⸩ M
  obtain ⟨Q, hQ⟩ := P.exists_restrictScalars_laurentPolynomial_iff.mpr hz
  exact ⟨Q, by rw [← Submodule.coe_restrictScalars R, hQ]⟩

end

end Submodule
