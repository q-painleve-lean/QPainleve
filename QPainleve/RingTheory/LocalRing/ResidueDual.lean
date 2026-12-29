/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.SimpleModule.Basic

/-! # Duality with values in the residue field for modules killed by the maximal ideal -/

public section

namespace IsLocalRing

variable {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

local notation "κ" => ResidueField R

theorem isSimpleModule_residueField (R : Type*) [CommRing R] [IsLocalRing R] :
    IsSimpleModule R (ResidueField R) :=
  (isSimpleModule_iff_isCoatom (m := maximalIdeal R)).mpr
    (Ideal.isMaximal_def.mp (maximalIdeal.isMaximal R))

variable (h : ∀ r ∈ maximalIdeal R, ∀ x : M, r • x = 0)
include h

private theorem exists_residueField_embedding {x : M} (hx : x ≠ 0) :
    ∃ f : κ →ₗ[R] M, Function.Injective f ∧ f 1 = x := by
  let f : κ →ₗ[R] M := (maximalIdeal R).liftQ (LinearMap.toSpanSingleton R M x)
    (fun r hr ↦ h r hr x)
  have hf : f 1 = x := one_smul R x
  have := isSimpleModule_residueField R
  exact ⟨f, LinearMap.injective_of_ne_zero (fun e ↦ hx (hf.symm.trans
    (LinearMap.congr_fun e 1))), hf⟩

/-- Modules annihilated by the maximal ideal are sums of copies of the residue field. -/
theorem isSemisimpleModule_of_maximalIdeal_smul_eq_zero : IsSemisimpleModule R M := by
  apply IsSemisimpleModule.of_sSup_simples_eq_top
  rw [eq_top_iff]
  intro x _
  by_cases hx : x = 0
  · exact hx.symm ▸ Submodule.zero_mem _
  obtain ⟨f, hf, he⟩ := exists_residueField_embedding h hx
  have hs := (LinearEquiv.ofInjective f hf).isSimpleModule_iff.mp
    (isSimpleModule_residueField R)
  exact (le_sSup (s := {m : Submodule R M | IsSimpleModule R m}) (a := LinearMap.range f)
    hs) (show x ∈ LinearMap.range f from ⟨1, he⟩)

/-- The residue dual detects vanishing without a finite generation hypothesis. -/
theorem subsingleton_linearMap_residueField_iff :
    Subsingleton (M →ₗ[R] κ) ↔ Subsingleton M := by
  refine ⟨fun hs ↦ subsingleton_of_forall_eq 0 fun x ↦ ?_, fun _ ↦ inferInstance⟩
  by_contra hx
  obtain ⟨f, hf, _⟩ := exists_residueField_embedding h hx
  have := isSemisimpleModule_of_maximalIdeal_smul_eq_zero h
  obtain ⟨g, hg⟩ := IsSemisimpleModule.extension_property f hf LinearMap.id
  have he := LinearMap.congr_fun hg 1
  rw [hs.elim g 0] at he
  exact zero_ne_one he

end IsLocalRing
