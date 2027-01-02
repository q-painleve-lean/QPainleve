/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Expansion.Lattice
public import QPainleve.RingTheory.LaurentSeries.Rescale.Punctured
import QPainleve.Algebra.Module.Filtration.Localization
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-! # Semilinear shifts of a punctured row

A rescaling taking each step into a translated step induces an operator
on every punctured completion. Its independence of the cut is proved on
completed models, without assuming that algebraic sections span.
-/

public noncomputable section

open scoped TensorProduct PowerSeries LaurentSeries
open Polynomial AdicCompletion Submodule TauCeti.LaurentSeries

attribute [local instance] Polynomial.powerSeriesModuleAdicCompletion
  Polynomial.isScalarTower_powerSeriesModuleAdicCompletion
  Polynomial.compatibleSMul_powerSeriesModuleAdicCompletion

namespace QPainleve

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (ha : ∀ i, 0 < b i → Antitone (F i))
    (hs : ∀ i, 0 < b i → ∀ n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)
    (i : {i // 0 < b i}) {q : Rˣ} {a : ℤ}

local notation "τ" => (AlgEquiv.toRingEquiv (rescale q) : R⸨X⸩ →+* R⸨X⸩)
local notation "P" => positiveStep ha hs i
local notation "V(" n ")" => puncturedCompletion R ↥(P n)
local notation "changeCut(" n "," l ")" => positiveStepExpansionEquiv ha hs i n l

variable (f : M →ₛₗ[(aeval (R := R) (C (q : R) * X)).toRingHom] M)
    (hf : ∀ l, Set.MapsTo f (positiveStep ha hs i l) (positiveStep ha hs i (l + a))) (n : ℤ)

local notation "rowMap(" l ")" => LinearMap.restrict f
  (p := P l) (q := P (l + a)) (fun _ hx ↦ hf l hx)
local notation "puncturedMap(" l ")" => LinearMap.rescaleLaurentCompletion rowMap(l)

/-- Complete the shift at a cut and transport its target back to the same cut. -/
def positiveStepLaurentShift : V(n) →ₛₗ[τ] V(n) :=
  (changeCut(n + a,n)).toLinearMap.comp puncturedMap(n)

local notation "shiftAt(" l ")" => positiveStepLaurentShift ha hs i f hf l

/-- Bijectivity on the reference step alone is sufficient. -/
theorem bijective_positiveStepLaurentShift (h : Set.BijOn f (P n) (P (n + a))) :
    Function.Bijective shiftAt(n) := by
  apply (changeCut(n + a,n)).bijective.comp
  apply LinearMap.bijective_rescaleLaurentCompletion
  rwa [LinearMap.bijective_restrict_iff]

variable (hz : Function.Bijective fun x : M ↦ (X : R[X]) • x) (hex : ⨆ k, F i k = ⊤)
local notation "j(" l ")" => positiveStepLaurentExpansion ha hs hz i hex l

/-- The completed operator extends the shift on all sections. -/
@[simp↓] theorem positiveStepLaurentShift_positiveStepLaurentExpansion (x : M) :
    shiftAt(n) (j(n) x) = j(n) (f x) := by
  let := isLocalizedModule_positiveStep ha hs i n hex hz
  let := isLocalizedModule_positiveStep ha hs i (n + a) hex hz
  have he := LinearMap.rescaleLaurentCompletion_puncturedExpansion (P n).subtype
    (P (n + a)).subtype rowMap(n) f (fun _ ↦ rfl) x
  rw [puncturedExpansion_subtype_positiveStep ha hs hz i hex n,
    puncturedExpansion_subtype_positiveStep ha hs hz i hex (n + a)] at he
  rw [positiveStepLaurentShift, LinearMap.comp_apply, he, LinearEquiv.coe_toLinearMap,
    positiveStepExpansionEquiv_positiveStepLaurentExpansion]

local notation "ht" => antitone_positiveStep ha hs i
local notation "I" => Ideal.span (singleton (X : R[X]) : Set R[X])
local notation "A(" l ")" => AdicCompletion I (P l)
local notation "incl(" h ")" => AdicCompletion.map I (Submodule.inclusion (ht h))

private theorem shift_tmul {k : ℤ} (h : n ≤ k) (x : A(k)) :
    shiftAt(n) (1 ⊗ₜ[R⟦X⟧] incl(h) x) =
      changeCut(n + a,n) (1 ⊗ₜ[R⟦X⟧] incl(add_le_add_left h a)
        ((rowMap(k)).rescaleCompletion x)) := by
  rw [positiveStepLaurentShift, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.rescaleLaurentCompletion_tmul, map_one,
    LinearMap.rescaleCompletion_map rowMap(k) rowMap(n) _ (Submodule.inclusion
      (ht (add_le_add_left h a))) (fun _ ↦ rfl)]

/-- Changing the reference cut intertwines the completed operators. -/
theorem positiveStepExpansionEquiv_shift (l : ℤ) (x : V(n)) :
    changeCut(n,l) (shiftAt(n) x) = shiftAt(l) (changeCut(n,l) x) := by
  suffices (changeCut(n,l)).toLinearMap.comp shiftAt(n) =
      (shiftAt(l)).comp (changeCut(n,l)).toLinearMap from LinearMap.congr_fun this x
  have hn := le_max_left n l
  have hl := le_max_right n l
  apply LinearMap.ext_on_range
    (isBaseChange_map_inclusion_positiveStep ha hs i (ht hn)).span_range_eq_top
  intro y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.restrictScalars_apply,
    TensorProduct.mk_apply, positiveStepExpansionEquiv_tmul ha hs i (ht hn) (ht hl),
    shift_tmul ha hs i f hf n hn, shift_tmul ha hs i f hf l hl]
  rw [positiveStepExpansionEquiv_trans_apply,
    ← positiveStepExpansionEquiv_tmul ha hs i (ht (add_le_add_left hn a))
      (ht (add_le_add_left hl a)), positiveStepExpansionEquiv_trans_apply]

local notation "g(" l ")" => TensorProduct.mk R⟦X⟧ R⸨X⸩ A(l) 1

/-- A bijection on a single polynomial step transports the corresponding
power series submodule, even in a different reference completion. -/
theorem image_positiveStepLaurentShift (l : ℤ) (h : Set.BijOn f (P l) (P (l + a))) :
    shiftAt(n) '' (positiveStepPuncturedSubmodule ha hs i n l : Set V(n)) =
      (positiveStepPuncturedSubmodule ha hs i n (l + a) : Set V(n)) := by
  have hb : Function.Bijective rowMap(l) := (LinearMap.bijective_restrict_iff _).mpr h
  have he := (rowMap(l)).image_range_rescaleLaurentCompletion
    ((rowMap(l)).bijective_rescaleCompletion q.isUnit hb).surjective
  simp only [positiveStepPuncturedSubmodule_def, Submodule.map_coe, LinearMap.coe_range]
  rw [← he, ← Set.image_comp, ← Set.image_comp]
  refine congrArg (fun u ↦ u '' Set.range g(l)) (funext fun x ↦ ?_)
  simp only [Function.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply]
  rw [← positiveStepExpansionEquiv_shift,
    positiveStepLaurentShift, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    positiveStepExpansionEquiv_trans_apply]

end QPainleve
