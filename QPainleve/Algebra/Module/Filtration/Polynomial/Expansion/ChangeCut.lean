/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Step
public import QPainleve.RingTheory.LaurentSeries.Polynomial.Punctured
import QPainleve.Order.Int
import TauCeti.RingTheory.TensorProduct.IsBaseChange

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
    (i : {i // 0 < b i}) (n : ℤ)

local notation "z" => (X : R[X])
local notation "I" => Ideal.span (singleton z : Set R[X])
local notation "P" => positiveStep ha hs i
local notation "V(" l ")" => puncturedCompletion R ↥(P l)

local notation "A(" l ")" => AdicCompletion I (P l)

/-- Completing a deeper positive step into a shallower one still exhibits
the punctured completion as its Laurent scalar extension. -/
theorem isBaseChange_map_inclusion_positiveStep {n l : ℤ}
    (hl : positiveStep ha hs i l ≤ positiveStep ha hs i n) :
    IsBaseChange R⸨X⸩
      ((TensorProduct.mk R⟦X⟧ R⸨X⸩ (AdicCompletion I (P n)) 1).comp
        (LinearMap.restrictScalars R⟦X⟧ (AdicCompletion.map I (Submodule.inclusion hl)))) :=
  isBaseChange_mk_one_comp_adicCompletionMap
    (pow_smul_top_le_range_inclusion_positiveStep ha hs i hl
      (Int.le_add_toNat_sub_nsmul n l i.prop))
    (Submodule.inclusion_injective hl)

/-- Canonical Laurent-linear change of reference cut, through the
completion at the deeper of the two indices. -/
def positiveStepExpansionEquiv (l : ℤ) : V(n) ≃ₗ[R⸨X⸩] V(l) :=
  let ht := antitone_positiveStep ha hs i
  (isBaseChange_map_inclusion_positiveStep ha hs i (ht (le_max_left n l))).equiv.symm.trans
    (isBaseChange_map_inclusion_positiveStep ha hs i (ht (le_max_right n l))).equiv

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

@[simp] theorem positiveStepExpansionEquiv_trans_apply (l k : ℤ) (x : V(n)) :
    positiveStepExpansionEquiv ha hs i l k (positiveStepExpansionEquiv ha hs i n l x) =
      positiveStepExpansionEquiv ha hs i n k x := by
  rw [← LinearEquiv.trans_apply, positiveStepExpansionEquiv_trans]

@[simp] theorem positiveStepExpansionEquiv_self :
    positiveStepExpansionEquiv ha hs i n n = LinearEquiv.refl _ _ := by
  rw [positiveStepExpansionEquiv, LinearEquiv.symm_trans_self]

@[simp] theorem positiveStepExpansionEquiv_symm (l : ℤ) :
    (positiveStepExpansionEquiv ha hs i n l).symm = positiveStepExpansionEquiv ha hs i l n := by
  ext x
  apply (positiveStepExpansionEquiv ha hs i n l).injective
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.trans_apply, positiveStepExpansionEquiv_trans,
    positiveStepExpansionEquiv_self, LinearEquiv.refl_apply]

local notation "g(" k ")" => TensorProduct.mk R⟦X⟧ R⸨X⸩ A(k) 1

/-- The completed cut at level `l`, transported into the punctured
completion at level `n`, without finiteness or projectivity hypotheses. -/
def positiveStepPuncturedSubmodule (l : ℤ) : Submodule R⟦X⟧ V(n) :=
  (LinearMap.range (g(l))).map
    ((positiveStepExpansionEquiv ha hs i l n).restrictScalars R⟦X⟧).toLinearMap

theorem positiveStepPuncturedSubmodule_def (l : ℤ) :
    positiveStepPuncturedSubmodule ha hs i n l =
      (LinearMap.range (g(l))).map
        ((positiveStepExpansionEquiv ha hs i l n).restrictScalars R⟦X⟧).toLinearMap := (rfl)

/-- At its own defining cut, the transported submodule is the image of
the completion in the punctured module. -/
theorem positiveStepPuncturedSubmodule_self :
    positiveStepPuncturedSubmodule ha hs i n n = LinearMap.range (g(n)) := by
  rw [positiveStepPuncturedSubmodule, positiveStepExpansionEquiv_self]
  exact Submodule.map_id _

/-- Test any Laurent element by transporting it to its defining completion. -/
theorem mem_positiveStepPuncturedSubmodule_iff (l : ℤ) (x : V(n)) :
    x ∈ positiveStepPuncturedSubmodule ha hs i n l ↔
      positiveStepExpansionEquiv ha hs i n l x ∈ LinearMap.range (g(l)) := by
  rw [positiveStepPuncturedSubmodule, Submodule.mem_map_equiv,
    LinearEquiv.restrictScalars_symm_apply, positiveStepExpansionEquiv_symm]

/-- Each reference cut gives the same submodule under the canonical comparison. -/
@[simp] theorem map_positiveStepPuncturedSubmodule (l k : ℤ) :
    (positiveStepPuncturedSubmodule ha hs i n l).map
      ((positiveStepExpansionEquiv ha hs i n k).toLinearMap.restrictScalars R⟦X⟧) =
      positiveStepPuncturedSubmodule ha hs i k l := by
  ext x
  rw [← LinearEquiv.restrictScalars_toLinearMap, Submodule.mem_map_equiv,
    LinearEquiv.restrictScalars_symm_apply, positiveStepExpansionEquiv_symm,
    mem_positiveStepPuncturedSubmodule_iff, mem_positiveStepPuncturedSubmodule_iff,
    ← LinearEquiv.trans_apply, positiveStepExpansionEquiv_trans]

/-- Transporting a cut back to its own defining model recovers the image of
the completion in the punctured module. -/
theorem map_positiveStepPuncturedSubmodule_self (l : ℤ) :
    (positiveStepPuncturedSubmodule ha hs i n l).map
      ((positiveStepExpansionEquiv ha hs i n l).restrictScalars R⟦X⟧).toLinearMap =
      LinearMap.range (g(l)) := by
  simpa only [LinearEquiv.restrictScalars_toLinearMap, positiveStepPuncturedSubmodule_self] using
    map_positiveStepPuncturedSubmodule ha hs i n l l

/-- Every transported cut spans the punctured Laurent module. -/
theorem span_positiveStepPuncturedSubmodule_eq_top (l : ℤ) :
    span R⸨X⸩ (positiveStepPuncturedSubmodule ha hs i n l : Set V(n)) = ⊤ := by
  rw [positiveStepPuncturedSubmodule_def]
  change span R⸨X⸩
    (positiveStepExpansionEquiv ha hs i l n '' (LinearMap.range (g(l)) : Set V(l))) = ⊤
  rw [Submodule.span_image_linearEquiv, Submodule.map_eq_top_iff]
  rw [LinearMap.coe_range]
  exact (TensorProduct.isBaseChange R⟦X⟧ A(l) R⸨X⸩).span_range_eq_top

/-- In any model containing the defining step, the transported cut is the image
of the completed inclusion followed by the canonical map to the punctured module. -/
theorem positiveStepPuncturedSubmodule_eq_map_range (l : ℤ) (h : P l ≤ P n) :
    letI := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P l) ↥(P n)
    positiveStepPuncturedSubmodule ha hs i n l =
      (LinearMap.range ((AdicCompletion.map I (Submodule.inclusion h)).restrictScalars R⟦X⟧)).map
        (g(n)) := by
  let := compatibleSMul_powerSeriesModuleAdicCompletion R ↥(P l) ↥(P n)
  rw [positiveStepPuncturedSubmodule_def, ← LinearMap.range_comp, ← LinearMap.range_comp]
  congr 1
  apply LinearMap.ext
  intro x
  have he := positiveStepExpansionEquiv_tmul ha hs i (le_refl (P l)) h x
  rw [show Submodule.inclusion (le_refl (P l)) = LinearMap.id from rfl,
    AdicCompletion.map_id, LinearMap.id_apply] at he
  exact he

end QPainleve
