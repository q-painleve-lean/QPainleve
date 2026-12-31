/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! # Faithfulness over the intermediate ring after a faithfully flat extension -/

public section

open TensorProduct

/-- If the extension of a module to `S` is faithful, its extension to
a faithfully flat `S`-algebra remains faithful as an `S`-module. -/
theorem Module.FaithfullyFlat.faithfulSMul_tensorProduct
    (R S T W : Type*) [CommSemiring R] [CommRing S] [CommRing T] [Algebra R S]
    [Algebra R T] [Algebra S T] [IsScalarTower R S T] [AddCommMonoid W] [Module R W]
    [Module.FaithfullyFlat S T] [FaithfulSMul S (S ⊗[R] W)] :
    FaithfulSMul S (T ⊗[R] W) := by
  let e := AlgebraTensorModule.cancelBaseChange R S T T W
  exact FaithfulSMul.of_injective ((e.restrictScalars S).toLinearMap.comp
    (TensorProduct.mk S T (S ⊗[R] W) 1)) (e.injective.comp
      (Module.FaithfullyFlat.tensorProduct_mk_injective (A := S) (B := T) (S ⊗[R] W)))
