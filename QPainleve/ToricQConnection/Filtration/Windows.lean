/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.BaseChange
public import QPainleve.Algebra.Module.Filtration.Shift
public import QPainleve.ToricQConnection.Filtration.Defs
import Mathlib.RingTheory.LocalProperties.Invertible

/-!
# Testing positive filtration windows on residue fields

For decreasing exhaustive filtrations with nonnegative weights the positive
conditions on all base changes follow from finite generation, flatness
and tests on closed fibres. No claim is made at Euler characteristic zero.
-/

public section

open Submodule

namespace QPainleve.ToricQConnection

universe u

variable {ι : Type*} [Fintype ι] {R : Type u} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] {F : ι → ℤ → Submodule R M} {d : ι → ℤ} {e : ℤ}

namespace Filtration.HasExpectedFibers

/-- For a finite flat intersection the remaining conditions can all be
checked on closed fibres. In particular constant dimension there suffices
for projectivity, even over a non-Noetherian base. -/
theorem iff_closedFibers :
    HasExpectedFibers F d e ↔ ∀ h : ι → ℤ, h ⬝ᵥ d < e →
      Module.Finite R (intersectionStep F h) ∧ Module.Flat R (intersectionStep F h) ∧
      ∀ p : Ideal R, [p.IsMaximal] →
        Function.Injective ((intersectionStep F h).subtype.lTensor p.ResidueField) ∧
        (intersectionStep F h).baseChange p.ResidueField =
          ⨅ i, (F i (h i)).baseChange p.ResidueField ∧
        Module.finrank p.ResidueField (p.Fiber (intersectionStep F h)) = (e - h ⬝ᵥ d).toNat := by
  constructor
  · intro H h hh
    have := H.projective h hh
    refine ⟨H.finite h hh, inferInstance, fun p _ ↦
      ⟨H.injective h hh p, ?_, H.rank h hh ⟨p, inferInstance⟩⟩⟩
    apply Submodule.restrictScalars_injective R _ _
    rw [Submodule.restrictScalars_iInf]
    exact (H.intersection h hh p).symm
  · intro H
    have hr (h : ι → ℤ) (hh : h ⬝ᵥ d < e) (p : Ideal R) [p.IsMaximal] :
        Module.rankAtStalk (intersectionStep F h) ⟨p, inferInstance⟩ = (e - h ⬝ᵥ d).toNat := by
      obtain ⟨_, _, hc⟩ := H h hh
      exact (Module.rankAtStalk_eq _).trans (hc p).2.2
    refine ⟨fun h hh ↦ (H h hh).1, ?_, fun h hh p _ ↦ ((H h hh).2.2 p).1, ?_, ?_⟩
    · intro h hh
      obtain ⟨_, _, _⟩ := H h hh
      have := Module.FinitePresentation.of_finite_of_flat_of_rankAtStalk_constant _ (hr h hh)
      exact Module.Flat.projective_of_finitePresentation
    · intro h hh p _
      have hc := congrArg (Submodule.restrictScalars R) ((H h hh).2.2 p).2.1.symm
      rw [Submodule.restrictScalars_iInf] at hc
      exact hc
    · intro h hh p
      obtain ⟨_, _, _⟩ := H h hh
      obtain ⟨m, hm, hpm⟩ := p.asIdeal.exists_le_maximal p.isPrime.ne_top
      exact (Module.rankAtStalk_eq p).symm.trans <|
        (Module.rankAtStalk_eq_of_le_of_finite_of_flat' _ hpm).trans (hr h hh m)

/-- Only the original ring and the maximal residue fields need to occur
as test algebras in the window hypothesis. -/
theorem of_windows
    (hR : ∀ h : ι → ℤ, h ⬝ᵥ d < e → WindowCondition R (e - h ⬝ᵥ d) (fun i ↦ F i (h i)))
    (hk : ∀ h : ι → ℤ, h ⬝ᵥ d < e → ∀ p : Ideal R, [p.IsMaximal] →
      WindowCondition p.ResidueField (e - h ⬝ᵥ d) (fun i ↦ F i (h i))) :
    HasExpectedFibers F d e where
  finite h hh := by
    rw [intersectionStep_def]
    exact (hR h hh).finite (sub_pos.mpr hh)
  projective h hh := by
    rw [intersectionStep_def]
    exact (hR h hh).projective (sub_pos.mpr hh)
  injective h hh p _ := by
    rw [intersectionStep_def]
    exact ((hR h hh).injective (sub_pos.mpr hh)).lTensor_injective _
  intersection h hh p _ := by
    rw [intersectionStep_def]
    have H := congrArg (Submodule.restrictScalars R)
      ((hk h hh p).comparison (sub_pos.mpr hh)).symm
    rw [Submodule.restrictScalars_iInf] at H
    exact H
  rank h hh p := by
    rw [intersectionStep_def]
    have := (hR h hh).finite (sub_pos.mpr hh)
    have := (hR h hh).projective (sub_pos.mpr hh)
    exact (Module.rankAtStalk_eq p).symm.trans ((hR h hh).rank (sub_pos.mpr hh) p)

variable (hf : HasExpectedFibers F d e) (ha : ∀ i, Antitone (F i))
    (hex : ∀ i, ⨆ n, F i n = ⊤) (hd : 0 ≤ d)

include hf in
/-- Stalk rank of a positive intersection. -/
theorem rankAtStalk_intersectionStep {h : ι → ℤ} (hh : h ⬝ᵥ d < e) (p : PrimeSpectrum R) :
    Module.rankAtStalk (intersectionStep F h) p = (e - h ⬝ᵥ d).toNat := by
  have := hf.finite h hh
  have := hf.projective h hh
  exact (Module.rankAtStalk_eq p).trans (hf.rank h hh p)

include hf in
/-- Translating the steps by any tuple translates the Euler constant by
minus its weighted degree. The weights may have arbitrary signs here. -/
theorem shift (a : ι → ℤ) : HasExpectedFibers (shiftSteps a F) d (e - a ⬝ᵥ d) := by
  rw [iff_closedFibers] at hf ⊢
  intro h hh
  have he : (h + a) ⬝ᵥ d < e := by rw [add_dotProduct]; omega
  have he' : e - a ⬝ᵥ d - h ⬝ᵥ d = e - (h + a) ⬝ᵥ d := by rw [add_dotProduct]; omega
  have hi : intersectionStep (shiftSteps a F) h = intersectionStep F (h + a) := by
    simp only [intersectionStep_def, shiftSteps_apply, Pi.add_apply]
  rw [hi]
  simpa only [shiftSteps_apply, Pi.add_apply, he'] using hf (h + a) he

/-- Reindexing by the opposite tuple recovers the original fibre test. -/
theorem shift_iff (a : ι → ℤ) :
    HasExpectedFibers (shiftSteps a F) d (e - a ⬝ᵥ d) ↔ HasExpectedFibers F d e := by
  refine ⟨fun H ↦ ?_, fun H ↦ H.shift a⟩
  simpa [shiftSteps_add, neg_dotProduct] using H.shift (-a)

include hf ha hex hd in
/-- Positive intersections satisfy the full window test after any base
extension, even if the given fibre tests were only on closed points. -/
theorem windowCondition {h : ι → ℤ} (hh : h ⬝ᵥ d < e) (S : Type*) [CommRing S] [Algebra R S] :
    WindowCondition S (e - h ⬝ᵥ d) (fun i ↦ F i (h i)) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ p ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun hn ↦ ?_⟩
  · rw [← intersectionStep_def]
    exact hf.finite _ hh
  · rw [← intersectionStep_def]
    exact hf.projective _ hh
  · rw [← intersectionStep_def]
    exact hf.rankAtStalk_intersectionStep hh p
  · rw [← intersectionStep_def, LinearMap.isPure_iff]
    exact fun P _ _ ↦ hf.injective_lTensor_intersectionStep ha hex hd hh P
  · simpa only [intersectionStep_def] using hf.baseChange_intersectionStep ha hex hd hh S
  · omega

include ha hex hd in
/-- Over all test algebras of the universe of the base the positive
window tests are equivalent to the fibre criterion. -/
theorem iff_windows :
    HasExpectedFibers F d e ↔ ∀ (S : Type u) [CommRing S] [Algebra R S] (h : ι → ℤ),
      h ⬝ᵥ d < e → WindowCondition S (e - h ⬝ᵥ d) (fun i ↦ F i (h i)) := by
  refine ⟨fun H S _ _ _ hh ↦ H.windowCondition ha hex hd hh S, ?_⟩
  exact fun H ↦ of_windows (H R) (fun h hh p _ ↦ H p.ResidueField h hh)

end Filtration.HasExpectedFibers

/-- A universal affine filtration supplies all fibre hypotheses for the
positive-interval and grade theorems. -/
theorem UniversalSteps.hasExpectedFibers (h : UniversalSteps.{u} d F) :
    Filtration.HasExpectedFibers F d :=
  .of_windows (fun t _ ↦ h.windows R t) (fun t _ p _ ↦ h.windows p.ResidueField t)

end QPainleve.ToricQConnection
