/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.Embedding.CochainComplex
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-! # Free terms after scalar extension on a common basic open -/

public section

open TensorProduct

universe u v

namespace CochainComplex

variable {R : Type u} [CommRing R]

/-- If all terms of a bounded complex are finitely presented and free at a
prime, one basic open around that prime makes every term free over every
algebra inverting the defining element. -/
theorem exists_forall_free_extendScalars (P : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    (p : PrimeSpectrum R)
    (hP : ∀ i, Module.FinitePresentation R (P.X i) ∧ p ∈ Module.freeLocus R (P.X i)) :
    ∃ r ∉ p.asIdeal, ∀ (S : Type v) [CommRing S] [Algebra R S],
      IsUnit (algebraMap R S r) → ∀ i,
        Module.Free S ((ModuleCat.extendScalars.{u, v, u} (algebraMap R S)).obj (P.X i)) := by
  obtain ⟨r, hr, h⟩ := Module.exists_free_tensor_away (Finset.Icc a b) (fun i ↦ P.X i) p
    (fun i _ ↦ hP i)
  refine ⟨r, hr, fun S _ _ hu i ↦ ?_⟩
  let A := Localization.Away r
  let f : A →+* S := IsLocalization.Away.lift r hu
  let : Algebra A S := f.toAlgebra
  let : IsScalarTower R A S := .of_algebraMap_eq' (IsLocalization.Away.lift_comp r hu).symm
  have : Module.Free A (A ⊗[R] P.X i) := by
    by_cases hi : i ∈ Finset.Icc a b
    · exact h i hi
    · have : Subsingleton (P.X i) := ModuleCat.subsingleton_of_isZero
        (P.isZero_X_of_notMem_Icc a b hi)
      infer_instance
  have : Module.Free S (S ⊗[R] P.X i) :=
    Module.Free.of_equiv (AlgebraTensorModule.cancelBaseChange R A S S (P.X i))
  exact Module.Free.of_equiv (ModuleCat.extendScalarsAlgebraMapIso (P.X i)).symm.toLinearEquiv

end CochainComplex
