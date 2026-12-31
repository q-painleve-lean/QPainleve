/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.FreeLocalization
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-! # Free terms after scalar extension on a common basic open -/

public section

open CategoryTheory TensorProduct

universe u v

namespace CochainComplex

variable {R : Type u} [CommRing R]

/-- Around a prime of the coefficient ring, one basic open makes all terms
of a bounded finite projective complex free over every algebra inverting
the defining element. -/
theorem exists_forall_free_extendScalars (P : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    (hP : ∀ i, Module.Finite R (P.X i) ∧ Module.Projective R (P.X i))
    (p : PrimeSpectrum R) :
    ∃ r ∉ p.asIdeal, ∀ (S : Type v) [CommRing S] [Algebra R S],
      IsUnit (algebraMap R S r) → ∀ i,
        Module.Free S ((ModuleCat.extendScalars.{u, v, u} (algebraMap R S)).obj (P.X i)) := by
  obtain ⟨r, hr, h⟩ := P.exists_free_tensor_away a b hP p
  refine ⟨r, hr, fun S _ _ hu i ↦ ?_⟩
  let A := Localization.Away r
  let f : A →+* S := IsLocalization.Away.lift r hu
  let : Algebra A S := f.toAlgebra
  let : IsScalarTower R A S := .of_algebraMap_eq' (IsLocalization.Away.lift_comp r hu).symm
  have := h i
  have : Module.Free S (S ⊗[R] P.X i) :=
    Module.Free.of_equiv (AlgebraTensorModule.cancelBaseChange R A S S (P.X i))
  exact Module.Free.of_equiv (ModuleCat.extendScalarsAlgebraMapIso (P.X i)).symm.toLinearEquiv

end CochainComplex
