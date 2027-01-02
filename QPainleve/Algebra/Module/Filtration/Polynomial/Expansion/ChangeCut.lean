/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Expansion.Basic
import QPainleve.Algebra.Module.Filtration.Polynomial.Completion
import QPainleve.Order.Int
import TauCeti.Algebra.Module.LocalizedModule.ChangeSource
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Localization.Module

/-!
# Changing the reference cut of a punctured row

The comparison for nested cuts is induced by the map of completions.
Using a common larger bound compares arbitrary cuts. The construction
does not require projectivity or finiteness of any graded piece.
-/

public noncomputable section

open scoped TensorProduct PowerSeries LaurentSeries Pointwise
open Polynomial AdicCompletion Submodule

attribute [local instance] Polynomial.powerSeriesModuleAdicCompletion
  Polynomial.isScalarTower_powerSeriesModuleAdicCompletion
  Polynomial.compatibleSMul_powerSeriesModuleAdicCompletion

namespace QPainleve

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (ha : ∀ i, 0 < b i → Antitone (F i))
    (hs : ∀ i, 0 < b i → ∀ n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)
    (hz : Function.Bijective fun x : M ↦ (X : R[X]) • x) (i : {i // 0 < b i})
    (hex : ⨆ n, F i n = ⊤) (n : ℤ)

local notation "z" => (X : R[X])
local notation "I" => Ideal.span (singleton z : Set R[X])
local notation "P" => positiveStep ha hs i
local notation "V(" l ")" => puncturedCompletion R ↥(P l)

local notation "A(" l ")" => AdicCompletion I (P l)
local notation "j(" l ")" => positiveStepExpansion ha hs hz i hex l
local notation "p" => (PowerSeries.X : R⟦X⟧)
local notation "g(" l ")" => TensorProduct.mk R⟦X⟧ R⸨X⸩ A(l) 1

section

variable {n l : ℤ} (hl : positiveStep ha hs i l ≤ positiveStep ha hs i n)

local notation "c" =>
  LinearMap.restrictScalars R⟦X⟧ (AdicCompletion.map I (Submodule.inclusion hl))

include hl in
/-- Completing a deeper positive step into a shallower one still exhibits
the punctured completion as its Laurent scalar extension. -/
theorem isBaseChange_map_inclusion_positiveStep :
    IsBaseChange R⸨X⸩ ((g(n)).comp (c)) := by
  apply (isLocalizedModule_iff_isBaseChange (.powers p) R⸨X⸩ _).mp
  apply (IsLocalizedModule.comp_iff_bijective_localizedMap (.powers p) (c) (g(n))).mpr
  let k := (l - n).toNat
  apply LocalizedModule.bijective_map_of_smul_mem_range
    (show p ^ k ∈ Submonoid.powers p from ⟨k, rfl⟩)
  · intro y
    have he : p ^ k • y = z ^ k • y := by
      rw [← IsScalarTower.algebraMap_smul R⟦X⟧ (z ^ k), map_pow,
        show algebraMap R[X] R⟦X⟧ z = p from coe_X]
    change p ^ k • y ∈ LinearMap.range (AdicCompletion.map I (Submodule.inclusion hl))
    rw [he]
    apply ker_eval_le_range_map (pow_smul_top_le_range_inclusion_positiveStep ha hs i hl
      (Int.le_add_toNat_sub_nsmul n l i.prop))
    apply pow_smul_top_le_ker_eval
    rw [Ideal.span_singleton_pow, mem_span_singleton_smul_top_iff]
    exact ⟨y, rfl⟩
  · intro x hx
    rw [(map_eq_zero_iff _ (injective_map_inclusion_positiveStep ha hs i hl)).mp hx, smul_zero]

private theorem inclusion_apply (x : M) :
    (isBaseChange_map_inclusion_positiveStep ha hs i hl).equiv (j(l) x) = j(n) x := by
  let e := (isBaseChange_map_inclusion_positiveStep ha hs i hl).equiv
  let := isLocalizedModule_positiveStep ha hs hz i hex l
  let := isLocalizedModule_positiveStep ha hs hz i hex n
  let := isLocalizedModule_puncturedCompletion R ↥(P n)
  have he : (((e.toLinearMap.restrictScalars R⟦X⟧).restrictScalars R[X]).comp
      (P l).subtype.puncturedExpansion) = (P n).subtype.puncturedExpansion := by
    apply IsLocalizedModule.linearMap_ext (.powers z) (P l).subtype
      ((g(n)).restrictScalars R[X])
    ext y
    change e ((P l).subtype.puncturedExpansion ((P l).subtype y)) =
      (P n).subtype.puncturedExpansion ((P n).subtype (Submodule.inclusion hl y))
    rw [LinearMap.puncturedExpansion_apply, LinearMap.puncturedExpansion_apply]
    rw [show e = (isBaseChange_map_inclusion_positiveStep ha hs i hl).equiv from rfl,
      IsBaseChange.equiv_tmul, one_smul, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      AdicCompletion.map_of]
    rfl
  rw [positiveStepExpansion_eq_restrictScalars, positiveStepExpansion_eq_restrictScalars]
  exact LinearMap.congr_fun he x

end

/-- Canonical Laurent-linear change of reference cut, through the
completion at the deeper of the two indices. -/
def positiveStepExpansionEquiv (l : ℤ) : V(n) ≃ₗ[R⸨X⸩] V(l) :=
  let ht := antitone_positiveStep ha hs i
  (isBaseChange_map_inclusion_positiveStep ha hs i (ht (le_max_left n l))).equiv.symm.trans
    (isBaseChange_map_inclusion_positiveStep ha hs i (ht (le_max_right n l))).equiv

@[simp↓] theorem positiveStepExpansionEquiv_apply (l : ℤ) (x : M) :
    positiveStepExpansionEquiv ha hs i n l (j(n) x) = j(l) x := by
  rw [positiveStepExpansionEquiv, LinearEquiv.trans_apply]
  have ht := antitone_positiveStep ha hs i
  rw [← inclusion_apply ha hs hz i hex (ht (le_max_left n l)) x,
    LinearEquiv.symm_apply_apply, inclusion_apply]

section

variable {n l k : ℤ}

local notation "φ(" h ")" => AdicCompletion.map I (Submodule.inclusion h)

private theorem inclusion_tmul (h : P l ≤ P n) (h' : P k ≤ P l) (x : A(k)) :
    (isBaseChange_map_inclusion_positiveStep ha hs i h).equiv (1 ⊗ₜ[R⟦X⟧] φ(h') x) =
      1 ⊗ₜ[R⟦X⟧] φ(h'.trans h) x := by
  rw [IsBaseChange.equiv_tmul, one_smul, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    ← LinearMap.comp_apply, AdicCompletion.map_comp]
  rfl

/-- On any common included step, the change of cut identifies
the two natural inclusions into the punctured modules. -/
theorem positiveStepExpansionEquiv_tmul (hn : P k ≤ P n) (hl : P k ≤ P l) (x : A(k)) :
    positiveStepExpansionEquiv ha hs i n l (1 ⊗ₜ[R⟦X⟧] φ(hn) x) =
      1 ⊗ₜ[R⟦X⟧] φ(hl) x := by
  have ht := antitone_positiveStep ha hs i
  let r := max (max n l) k
  have hrm : P r ≤ P (max n l) := ht (le_max_left _ _)
  have hrk : P r ≤ P k := ht (le_max_right _ _)
  have hmap : (positiveStepExpansionEquiv ha hs i n l).toLinearMap.comp
      (isBaseChange_map_inclusion_positiveStep ha hs i hn).equiv.toLinearMap =
      (isBaseChange_map_inclusion_positiveStep ha hs i hl).equiv.toLinearMap := by
    apply (isBaseChange_map_inclusion_positiveStep ha hs i hrk).algHom_ext
    intro y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.restrictScalars_apply,
      TensorProduct.mk_apply, inclusion_tmul]
    rw [positiveStepExpansionEquiv, LinearEquiv.trans_apply,
      ← inclusion_tmul ha hs i (ht (le_max_left n l)) hrm y, LinearEquiv.symm_apply_apply,
      inclusion_tmul]
  have hx := LinearMap.congr_fun hmap (1 ⊗ₜ[R⟦X⟧] x)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, IsBaseChange.equiv_tmul, one_smul,
    LinearMap.restrictScalars_apply, TensorProduct.mk_apply] using hx

end

/-- The cocycle law holds without any generation or exhaustiveness assumption. -/
@[simp] theorem positiveStepExpansionEquiv_trans (l k : ℤ) :
    (positiveStepExpansionEquiv ha hs i n l).trans (positiveStepExpansionEquiv ha hs i l k) =
      positiveStepExpansionEquiv ha hs i n k := by
  have ht := antitone_positiveStep ha hs i
  let r := max (max n l) k
  have hn : P r ≤ P n := ht (le_max_of_le_left (le_max_left _ _))
  have hl : P r ≤ P l := ht (le_max_of_le_left (le_max_right _ _))
  have hk : P r ≤ P k := ht (le_max_right _ _)
  apply LinearEquiv.toLinearMap_injective
  apply (isBaseChange_map_inclusion_positiveStep ha hs i hn).algHom_ext
  intro x
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, TensorProduct.mk_apply,
    positiveStepExpansionEquiv_tmul ha hs i hn hl, positiveStepExpansionEquiv_tmul ha hs i hl hk,
    positiveStepExpansionEquiv_tmul ha hs i hn hk]

@[simp] theorem positiveStepExpansionEquiv_self :
    positiveStepExpansionEquiv ha hs i n n = LinearEquiv.refl _ _ := by
  rw [positiveStepExpansionEquiv, LinearEquiv.symm_trans_self]

@[simp] theorem positiveStepExpansionEquiv_symm (l : ℤ) :
    (positiveStepExpansionEquiv ha hs i n l).symm = positiveStepExpansionEquiv ha hs i l n := by
  ext x
  apply (positiveStepExpansionEquiv ha hs i n l).injective
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.trans_apply, positiveStepExpansionEquiv_trans,
    positiveStepExpansionEquiv_self, LinearEquiv.refl_apply]

/-- Laurent generation by the expanded module is independent of the reference cut. -/
theorem span_range_positiveStepExpansion_eq_top_iff (l : ℤ) :
    span R⸨X⸩ (Set.range j(n)) = ⊤ ↔ span R⸨X⸩ (Set.range j(l)) = ⊤ := by
  have hr : Set.range j(l) = positiveStepExpansionEquiv ha hs i n l '' Set.range j(n) := by
    rw [← Set.range_comp]
    exact congrArg Set.range
      (funext fun x ↦ (positiveStepExpansionEquiv_apply ha hs hz i hex n l x).symm)
  rw [hr, Submodule.span_image_linearEquiv, Submodule.map_eq_top_iff]

variable [Module.Finite R⟦X⟧
  (AdicCompletion (Ideal.span {(X : R[X])}) (positiveStep ha hs i n))] in
include n in
/-- Finiteness at a single cut gives Laurent generation at every cut. -/
theorem span_range_positiveStepExpansion_of_finite_at (l : ℤ) :
    span R⸨X⸩ (Set.range j(l)) = ⊤ :=
  (span_range_positiveStepExpansion_eq_top_iff ha hs hz i hex n l).mp
    (span_range_positiveStepExpansion ha hs hz i hex n)

/-- When expanded sections span the source, compatibility with expansion
on the original module determines the comparison uniquely. -/
theorem eq_positiveStepExpansionEquiv_iff (hsp : span R⸨X⸩ (Set.range j(n)) = ⊤)
    (l : ℤ) (e : V(n) →ₗ[R⸨X⸩] V(l)) :
    e = (positiveStepExpansionEquiv ha hs i n l).toLinearMap ↔ ∀ x, e (j(n) x) = j(l) x := by
  refine ⟨fun h x ↦ h.symm ▸ positiveStepExpansionEquiv_apply ha hs hz i hex n l x, fun h ↦ ?_⟩
  apply LinearMap.ext_on_range hsp
  intro x
  exact (h x).trans (positiveStepExpansionEquiv_apply ha hs hz i hex n l x).symm

end QPainleve
