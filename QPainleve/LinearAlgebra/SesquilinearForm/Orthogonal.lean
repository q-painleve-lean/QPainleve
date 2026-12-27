/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.Orthogonal

/-! # Orthogonals of ranges under adjoint maps -/

public section

open LinearMap

namespace Submodule

/-- For an adjoint pair, orthogonality to a sum of two ranges imposes the
first orthogonality condition and the vanishing of the adjoint of the second map. -/
theorem orthogonalBilin_range_coprod_eq_inf_ker {R A M N M' N' P : Type*} [CommSemiring R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']
    [AddCommMonoid P] [Module R P]
    {B : M →ₗ[R] N →ₗ[R] P} {C : M' →ₗ[R] N' →ₗ[R] P} (hC : C.SeparatingRight)
    (f : A →ₗ[R] M) {d : M' →ₗ[R] M} {d' : N →ₗ[R] N'} (hd : ∀ x y, B (d x) y = C x (d' y)) :
    (range (f.coprod d)).orthogonalBilin B = (range f).orthogonalBilin B ⊓ ker d' := by
  rw [range_coprod, orthogonalBilin_sup, ← Submodule.map_top d,
    orthogonalBilin_map_eq_comap_orthogonalBilin hd, orthogonalBilin_top_eq_ker,
    LinearMap.separatingRight_iff_flip_ker_eq_bot.mp hC, comap_bot]

end Submodule
