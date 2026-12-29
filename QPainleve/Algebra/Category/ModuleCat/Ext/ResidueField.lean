/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Depth.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.Algebra.Category.ModuleCat.Ext.Basic

/-! # Depth and Ext from the residue field -/

public section

open CategoryTheory CategoryTheory.Abelian

universe u

/-- In the universe of the local ring one can compute depth using the
residue field without a change of universe. -/
theorem IsLocalRing.depth_eq_depth_residueField {R : Type u} [CommRing R] [IsLocalRing R]
    (M : ModuleCat.{u} R) :
    depth M = ModuleCat.depth (ModuleCat.of R (ResidueField R)) M :=
  ModuleCat.depth_eq_of_iso_left _
    (Shrink.linearEquiv R (R ⧸ maximalIdeal R)).toModuleIso

/-- A noninvertible map between free modules of rank one over a local ring kills Ext
from any module over the residue field in every degree. -/
theorem CategoryTheory.Abelian.Ext.comp_mk₀_eq_zero_of_not_isIso_of_free_rank_one
    {R : Type u} [CommRing R] [IsLocalRing R] {P M N : ModuleCat.{u} R}
    (e : R ≃ₗ[R] M) (d : R ≃ₗ[R] N) (f : M ⟶ N) (hf : ¬ IsIso f)
    (hP : IsLocalRing.maximalIdeal R ≤ Module.annihilator R P) {n : ℕ} (a : Ext.{u} P M n) :
    a.comp (Ext.mk₀ f) (add_zero n) = 0 := by
  let g := e.symm.trans d
  obtain ⟨r, hr⟩ := d.surjective (f (e 1))
  have he : f = r • ModuleCat.ofHom g.toLinearMap := by
    apply ModuleCat.hom_ext
    apply (LinearMap.cancel_right e.surjective).mp
    apply LinearMap.ext_ring
    change f (e 1) = r • d (e.symm (e 1))
    rw [e.symm_apply_apply, ← map_smul, smul_eq_mul, mul_one, hr]
  have hm : r ∈ IsLocalRing.maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    apply hf
    rw [he, ConcreteCategory.isIso_iff_bijective]
    exact hu.smul_bijective.comp g.bijective
  have := Module.Free.of_equiv e
  have := Module.Finite.equiv e
  refine Ext.comp_mk₀_eq_zero_of_range_le_smul_top hP f ?_ a
  rintro _ ⟨x, rfl⟩
  rw [he]
  exact Submodule.smul_mem_smul hm (Submodule.mem_top : g x ∈ (⊤ : Submodule R N))
