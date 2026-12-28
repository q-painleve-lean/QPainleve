/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Band
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import QPainleve.RingTheory.Flat.Polynomial.Twisted.Away
import QPainleve.RingTheory.Flat.ScalarTower

/-! # Projectivity of a one-sided polynomial model from a single band -/

public section

open scoped Pointwise
open Polynomial Module LinearMap

universe u

namespace Submodule

variable {R : Type u} {M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]
    {P : ι → Submodule R[X] M} {V : ℕ → Submodule R M}
    {q : Rˣ} {F : Module.End R M}

local notation "E" => (⨅ i, P i)
local notation "z" => (X : R[X])

/-- If the initial band is finite projective and lifts all simultaneous first
jets, the polynomial intersection is finite projective exactly when the
first jets are finite projective. Only the punctured module carries the
twisted shift. It need not preserve any individual bound. -/
theorem finite_projective_iInf_iff_of_band
    [Module.Finite R ↥((V 0).comap ((E).subtype.restrictScalars R))]
    [Projective R ↥((V 0).comap ((E).subtype.restrictScalars R))]
    [IsLocalizedModule (Submonoid.powers z) (E).subtype]
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    (hf : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      Function.Injective (F.baseChange K))
    (h : ∀ x, F (z • x) = (q : R) • z • F x)
    (hv : Monotone V) (hex : (E).restrictScalars R ≤ ⨆ k, V k)
    (hs : ∀ k (x : ↥E), z • x.val ∈ V (k + 1) ↔ x.val ∈ V k)
    (hl : ∀ y : ∀ i, P i, ∃ x ∈ V 0, ∀ i, x - (y i).val ∈ z • P i) :
    Module.Finite R[X] ↥E ∧ Projective R[X] ↥E ↔
      Module.Finite R (∀ i, (P i).Subquotient (z • P i)) ∧
      Projective R (∀ i, (P i).Subquotient (z • P i)) := by
  have hz : Function.Bijective fun x : M ↦ z • x :=
    (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units (E).subtype
      ⟨z, Submonoid.mem_powers _⟩)
  have := finitePresentation_of_projective R
    ↥((V 0).comap ((E).subtype.restrictScalars R))
  have hp := finitePresentation_iInf_iff_of_band (P := P) hv hex
    (fun k x ↦ (hs k x).mp) hz.1 (.inr hz.2) hl
  have ht [FinitePresentation R[X] ↥E] :
      Projective R[X] ↥E ↔ Flat R M ∧ IsSMulRegular ↥E z ∧
        Flat R (∀ i, (P i).Subquotient (z • P i)) := by
    refine projective_polynomial_iff_of_twisted_localization hq hf (E).subtype h
      (g := (Subquotient.restriction P (fun i ↦ z • P i)).restrictScalars R)
      (Subquotient.exact_smul_restriction P z hz.1 (.inr hz.2)) ?_
    exact Function.Surjective.of_comp
      ((surjective_restriction_comp_subtype_iff P _ (V 0)
        (fun _ ↦ smul_le_self_of_tower _ _)).mpr hl)
  constructor
  · rintro ⟨hfin, hpj⟩
    have := finitePresentation_of_projective R[X] ↥E
    have := hp.mp this
    have := (ht.mp hpj).2.2
    exact ⟨inferInstance, Flat.projective_of_finitePresentation⟩
  · rintro ⟨hfin, hpj⟩
    have := hp.mpr (finitePresentation_of_projective R (∀ i, (P i).Subquotient (z • P i)))
    have := flat_iInf_of_band (P := P) hv hs hz.1 (.inr hz.2) hl hex
    refine ⟨inferInstance, ht.mpr ⟨Flat.of_isLocalizedModule_of_tower
      (Submonoid.powers z) (E).subtype, ?_, inferInstance⟩⟩
    exact fun _ _ he ↦ Subtype.ext (hz.1 (congrArg Subtype.val he))

end Submodule
