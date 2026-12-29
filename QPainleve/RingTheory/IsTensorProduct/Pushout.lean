/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.IsTensorProduct.Pushout
import TauCeti.RingTheory.TensorProduct.Quotient

/-! # Pasting algebra pushouts and extending quotient ideals -/

public section

namespace Algebra.IsPushout

section Semiring

variable (R A S B : Type*) [CommSemiring R] [CommSemiring A] [CommSemiring S] [CommSemiring B]
  [Algebra R A] [Algebra R S] [Algebra R B] [Algebra A B] [Algebra S B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R A S B]

/-- Pasting two base changes along the base rings gives the outer pushout. -/
theorem comp_baseChange
    (T C : Type*) [CommSemiring T] [CommSemiring C] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] [Algebra R C] [Algebra S C] [Algebra A C] [Algebra B C] [Algebra T C]
    [IsScalarTower R A C] [IsScalarTower R T C] [IsScalarTower A B C]
    [IsScalarTower S B C] [IsScalarTower S T C] [Algebra.IsPushout S B T C] :
    Algebra.IsPushout R A T C := by
  have : IsScalarTower R B C := .to₁₃₄ R A B C
  have : Algebra.IsPushout R S A B := .symm inferInstance
  exact .symm ((Algebra.IsPushout.comp_iff R S A B).mpr (.symm inferInstance))

end Semiring

/-- In a pushout along a surjection, the defining ideal extends to the new base. -/
theorem ker_algebraMap_of_surjective (R A S B : Type*) [CommRing R] [CommRing A]
    [CommRing S] [CommRing B] [Algebra R A] [Algebra R S] [Algebra R B]
    [Algebra A B] [Algebra S B] [IsScalarTower R A B] [IsScalarTower R S B]
    [Algebra.IsPushout R A S B] (h : Function.Surjective (algebraMap R A)) :
    RingHom.ker (algebraMap S B) = (RingHom.ker (algebraMap R A)).map (algebraMap R S) := by
  rw [← Algebra.TensorProduct.ker_includeRight_of_surjective (T := S) h]
  ext x
  rw [RingHom.mem_ker, RingHom.mem_ker,
    ← map_eq_zero_iff (equiv R A S B).symm (equiv R A S B).symm.injective,
    equiv_symm_algebraMap_right]
  rfl

end Algebra.IsPushout
