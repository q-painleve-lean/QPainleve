/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
import TauCeti.Algebra.Module.Projective.Complement

/-! # Finite equations for scalar extensions of a linear map -/

public section

namespace LinearMap

universe u

variable {R P N : Type*} [CommSemiring R] [AddCommMonoid P] [Module R P]
    [AddCommMonoid N] [Module R N]

/-- A map with finitely generated image in a projective module has the same kernel
as a map into a finite free module after tensoring on the left with any module.
Neither finite generation of the target nor flatness of the tensor factor is required. -/
theorem exists_ker_lTensor_eq_of_projective (f : P →ₗ[R] N)
    [Module.Finite R f.range] [Module.Projective R N] :
    ∃ (n : ℕ) (d : P →ₗ[R] Fin n → R), ∀ (S : Type u) [AddCommMonoid S] [Module R S],
      ker (d.lTensor S) = ker (f.lTensor S) := by
  obtain ⟨n, b, a, h⟩ := f.range.subtype.exists_comp_comp_eq_self_of_projective
  have he : a.comp (b.comp f) = f := by
    ext x
    exact LinearMap.congr_fun h (f.rangeRestrict x)
  refine ⟨n, b.comp f, fun S _ _ ↦ le_antisymm ?_ ?_⟩
  · have hh := ker_le_ker_comp ((b.comp f).lTensor S) (a.lTensor S)
    rwa [← lTensor_comp, he] at hh
  · rw [lTensor_comp]
    exact ker_le_ker_comp _ _

/-- A map with finitely generated image in a projective module has the same kernel
as a map into a finite free module after every extension of scalars.
The target can be infinitely generated and the extension need not be flat. -/
theorem exists_ker_baseChange_eq_of_projective (f : P →ₗ[R] N)
    [Module.Finite R f.range] [Module.Projective R N] :
    ∃ (n : ℕ) (d : P →ₗ[R] Fin n → R), ∀ (S : Type u) [Semiring S] [Algebra R S],
      ker (d.baseChange S) = ker (f.baseChange S) := by
  obtain ⟨n, d, hd⟩ := f.exists_ker_lTensor_eq_of_projective.{u}
  refine ⟨n, d, fun S _ _ ↦ ?_⟩
  ext z
  exact SetLike.ext_iff.mp (hd S) z

end LinearMap
