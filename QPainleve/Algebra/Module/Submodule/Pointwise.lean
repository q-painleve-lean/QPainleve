/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Algebra.Basic
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.Algebra.Module.LinearMap.UnitSMul

/-!
# Comparing pointwise translates after restriction of scalars
-/

public section

open scoped Pointwise

namespace Submodule

/-- Multiplication by a target unit preserves the image of a semilinear map. -/
theorem map_smul_of_isUnit {R S M N C : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]
    {σ : R →+* S} [RingHomSurjective σ] (P : Submodule R M) (f : M →ₛₗ[σ] N)
    [Monoid C] [DistribMulAction C N] [SMulCommClass S C N] [SMul C S] [IsScalarTower C S N]
    {r : C} (hr : IsUnit r) : P.map (r • f) = P.map f := by
  rw [← LinearMap.range_domRestrict, ← LinearMap.range_domRestrict]
  exact LinearMap.range_smul_of_isUnit (f.domRestrict P) hr

/-- A pointwise unit multiple has the same image, including for noncentral scalars
when the two maps are separately linear. -/
theorem map_eq_of_apply_eq_smul {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] (P : Submodule R M)
    {f g : M →ₗ[R] N} {r : R} (hr : IsUnit r) (h : ∀ x, g x = r • f x) :
    P.map g = P.map f := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [h]
    exact (P.map f).smul_mem _ (mem_map_of_mem hx)
  · rintro _ ⟨x, hx, rfl⟩
    have hs := (P.map g).smul_mem (↑hr.unit⁻¹ : R) (mem_map_of_mem hx)
    rw [h, smul_smul, hr.val_inv_mul, one_smul] at hs
    exact hs

variable {R S A M : Type*} [Semiring R] [Semiring S] [AddCommMonoid M]
    [Module R M] [Module S M] [SMul R S] [IsScalarTower R S M]

/-- Equivariant maps carry a translate to the corresponding translate of the
image, even when the source has additional scalars. -/
theorem smul_map_restrictScalars_of_forall {N α β : Type*} [AddCommMonoid N] [Module R N]
    [Monoid α] [Monoid β] [DistribMulAction α N] [DistribMulAction β M]
    [SMulCommClass α R N] [SMulCommClass β S M] (ι : M →ₗ[R] N)
    (x : α) (z : β) (h : ∀ m : M, x • ι m = ι (z • m)) (L : Submodule S M) :
    x • (L.restrictScalars R).map ι = ((z • L).restrictScalars R).map ι := by
  exact SetLike.coe_injective (Set.image_comm h)

section Algebra

variable {K : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    [Module K M] [Module A M] [IsScalarTower K A M]

/-- Scalar units embedded into an algebra fix every submodule over the scalar ring. -/
@[simp]
theorem units_map_algebraMap_smul (u : Kˣ) (N : Submodule K M) :
    Units.map (algebraMap K A : K →* A) u • N = N :=
  (units_smul_eq_smul_of_val_eq rfl N).trans (smul_eq_self_of_isUnit u.isUnit)

/-- Unit rescaling preserves all powers of a scalar action on a submodule. -/
@[simp] theorem units_smul_pow_smul (u : Kˣ) (y : A) (n : ℕ) (L : Submodule K M) :
    ((u : K) • y) ^ n • L = y ^ n • L := by
  rw [smul_pow, Algebra.smul_def, mul_smul]
  exact units_map_algebraMap_smul (A := A) (u ^ n) _

end Algebra

end Submodule
