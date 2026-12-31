/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import QPainleve.LinearAlgebra.Submodule.ElementaryModification.Factorization
import TauCeti.RingTheory.Ideal.Colon
import TauCeti.LinearAlgebra.Matrix.Range

/-! # The annihilator of a matrix cokernel and denominators of the inverse -/

public section

namespace Matrix

variable {R S m n : Type*} [CommRing R] [Fintype n] [DecidableEq m]

/-- A scalar kills the cokernel precisely when the scalar matrix factors
through the given matrix. The presentation can be rectangular. -/
theorem mem_annihilator_cokernel_mulVecLin_iff_exists_mul_eq_smul_one
    [Finite m] (A : Matrix m n R) (r : R) :
    r ∈ Module.annihilator R ((m → R) ⧸ LinearMap.range A.mulVecLin) ↔
      ∃ B : Matrix n m R, A * B = r • 1 := by
  let := Fintype.ofFinite m
  constructor
  · rw [Submodule.mem_annihilator_quotient_iff]
    intro h
    exact Matrix.exists_mul_eq_of_range_le fun j ↦ h ((1 : Matrix m m R).col j)
  · rintro ⟨B, h⟩
    apply LinearMap.mem_annihilator_cokernel (Y := B.mulVecLin)
    rw [← mulVecLin_mul, h, mulVecLin, map_smul, ← mulVecLin, mulVecLin_one]

variable [Semiring S] [Fintype m]

/-- After an injective change of rings inverting the matrix, the annihilator
of the original cokernel is exactly the ideal of common denominators of
the entries of the inverse. -/
theorem mem_annihilator_cokernel_mulVecLin_iff_mul_mem_range (A : Matrix m m R)
    {f : R →+* S} (hf : Function.Injective f)
    {g : GL m S} (hg : A.map f = g.val) (r : R) :
    r ∈ Module.annihilator R ((m → R) ⧸ LinearMap.range A.mulVecLin) ↔
      ∀ i j, (g⁻¹).val i j * f r ∈ Set.range f := by
  have he (B : Matrix m m R) :
      A * B = r • 1 ↔ B.map f = (g⁻¹).val * diagonal (fun _ ↦ f r) := by
    rw [← (Matrix.map_injective hf).eq_iff, Matrix.map_mul,
      Matrix.map_smulₛₗ f f r (fun x ↦ map_mul f r x),
      Matrix.map_one f (map_zero f) (map_one f), hg,
      ← Units.eq_inv_mul_iff_mul_eq g, smul_one_eq_diagonal]
  simp_rw [mem_annihilator_cokernel_mulVecLin_iff_exists_mul_eq_smul_one, he]
  constructor
  · rintro ⟨B, h⟩ i j
    exact ⟨B i j, (congrFun (congrFun h i) j).trans (mul_diagonal ..)⟩
  · intro h
    choose b hb using h
    refine ⟨Matrix.of b, Matrix.ext fun i j ↦ ?_⟩
    rw [mul_diagonal]
    exact hb i j

end Matrix
