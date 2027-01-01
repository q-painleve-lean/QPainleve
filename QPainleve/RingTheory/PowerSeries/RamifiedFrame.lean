/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.End.Power.Frame
public import QPainleve.LinearAlgebra.End.QuotientRangePow.Basic
public import QPainleve.LinearAlgebra.Basis.RegularLift
public import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.LinearAlgebra.End.Basic

/-!
# Consecutive frames for a ramified parameter

If the m-th power of the secondary parameter has image XM, a basis
modulo that parameter supplies m consecutive blocks of a power series basis.
-/

public section

open Module LinearMap Submodule
open scoped Pointwise PowerSeries

namespace PowerSeries

section Construction

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R⟦X⟧ M] [IsScalarTower R R⟦X⟧ M] {m : ℕ}

/-- For an injective parameter whose m-th image is exactly XM, each
choice of lifts works. No locality or reducedness is imposed on R. -/
theorem exists_basis_ramified [Module.Finite R⟦X⟧ M]
    {U : Module.End R M} (hu : Function.Injective U)
    (hx : IsSMulRegular M (X : R⟦X⟧))
    (hm : range (U ^ m) = ((X : R⟦X⟧) • (⊤ : Submodule R⟦X⟧ M)).restrictScalars R)
    (b : Basis ι R (M ⧸ range U)) (v : ι → M) (hv : ∀ i, (range U).mkQ (v i) = b i) :
    ∃ B : Basis (Fin m × ι) R⟦X⟧ M, ∀ j i, B (j, i) = (U ^ (j : Fin m).val) (v i) := by
  obtain ⟨c, hc⟩ := Module.End.exists_basis_quotient_range_pow hu b v hv m
  have he := Basis.exists_basis_of_regular_section (quotientSpanXAlgEquiv R R).symm
    (by rw [ideal_span_singleton_smul]; exact hm) c
    (fun p ↦ (U ^ p.1.val) (v p.2)) (fun p ↦ (hc p.1 p.2).symm) rfl hx
    (IsAdicComplete.le_jacobson _)
  obtain ⟨B, hB⟩ := he
  exact ⟨B, fun j i ↦ hB (j, i)⟩

variable {U : Module.End R⟦X⟧ M}

/-- The relation between the two parameters up to a change of frame supplies
both injectivity and the required image. -/
theorem exists_basis_of_pow_eq_X_smul [Module.Finite R⟦X⟧ M]
    (hm : 0 < m) (hx : IsSMulRegular M (X : R⟦X⟧))
    (e : M ≃ₗ[R⟦X⟧] M) (he : U ^ m = (X : R⟦X⟧) • e.toLinearMap)
    (b : Basis ι R (M ⧸ range (U.restrictScalars R))) (v : ι → M)
    (hv : ∀ i, (range (U.restrictScalars R)).mkQ (v i) = b i) :
    ∃ B : Basis (Fin m × ι) R⟦X⟧ M, ∀ j i, B (j, i) = (U ^ (j : Fin m).val) (v i) := by
  have hu : Function.Injective (U.restrictScalars R) :=
    Module.End.injective_of_iterate_injective (f' := U) hm.ne'
      (by rw [he]; exact hx.comp e.injective)
  have hr : range (U.restrictScalars R ^ m : Module.End R M) =
      ((X : R⟦X⟧) • (⊤ : Submodule R⟦X⟧ M)).restrictScalars R := by
    rw [← Module.End.restrictScalars_pow, range_restrictScalars, he]
    apply SetLike.coe_injective
    change Set.range (fun y : M ↦ (X : R⟦X⟧) • e y) = (X : R⟦X⟧) • (Set.univ : Set M)
    rw [Set.range_smul, Set.range_eq_univ.mpr e.surjective]
  obtain ⟨B, hB⟩ := exists_basis_ramified hu hx hr b v hv
  exact ⟨B, fun j i ↦ by rw [hB, ← Module.End.restrictScalars_pow]; rfl⟩

end Construction

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R⟦X⟧ M]
    {U : Module.End R⟦X⟧ M} {m : ℕ}

/-- For the first quotient only the initial block is visible. -/
theorem mem_range_iff_first_constantCoeff_eq_zero [NeZero m]
    (hm : range (U ^ m) = (X : R⟦X⟧) • (⊤ : Submodule R⟦X⟧ M))
    (B : Basis (Fin m × ι) R⟦X⟧ M) (v : ι → M)
    (hB : ∀ j i, B (j, i) = (U ^ (j : Fin m).val) (v i)) (y : M) :
    y ∈ range U ↔ ∀ i, constantCoeff (B.repr y (0, i)) = 0 := by
  have h := Module.End.mem_range_pow_iff_dvd_repr hm B v hB (NeZero.pos m) y
  simpa [Nat.lt_one_iff, Fin.val_eq_zero_iff, X_dvd_iff] using h

/-- Modulo X, the kernel of the ramified parameter consists exactly of
the last block. Its lifts are the numerators allowed for a simple pole.
This description also holds when `U` has a kernel on the original module. -/
theorem apply_mem_X_smul_iff_last_block
    (hm : range (U ^ (m + 1)) = (X : R⟦X⟧) • (⊤ : Submodule R⟦X⟧ M))
    (B : Basis (Fin (m + 1) × ι) R⟦X⟧ M) (v : ι → M)
    (hB : ∀ j i, B (j, i) = (U ^ (j : Fin (m + 1)).val) (v i)) (y : M) :
    U y ∈ (X : R⟦X⟧) • (⊤ : Submodule R⟦X⟧ M) ↔
      ∀ j : Fin (m + 1), j ≠ Fin.last m → ∀ i, constantCoeff (B.repr y (j, i)) = 0 := by
  have hx : (Ideal.span {(X : R⟦X⟧)}).IsSubtractive := by
    rw [← ker_constantCoeff]
    exact RingHom.isSubtractive_ker _
  simpa only [X_dvd_iff] using Module.End.apply_mem_smul_iff_last_block hx hm B v hB y

end PowerSeries
