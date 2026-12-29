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
theorem CategoryTheory.Abelian.Ext.comp_mk₀_eq_zero_of_not_isIso_of_rank_one
    {R : Type u} [CommRing R] [IsLocalRing R] {P M N : ModuleCat.{u} R}
    (e : R ≃ₗ[R] M) (d : R ≃ₗ[R] N) (f : M ⟶ N) (hf : ¬ IsIso f)
    (hP : IsLocalRing.maximalIdeal R ≤ Module.annihilator R P) {n : ℕ} (a : Ext.{u} P M n) :
    a.comp (Ext.mk₀ f) (add_zero n) = 0 := by
  let g := e.symm.trans d
  obtain ⟨r, hr⟩ := d.surjective (f (e 1))
  have he : f = r • ModuleCat.ofHom g.toLinearMap := by
    ext x
    obtain ⟨x, rfl⟩ := e.surjective x
    change f (e x) = r • d (e.symm (e x))
    rw [e.symm_apply_apply, ← map_smul]
    conv_lhs => rw [← mul_one x, ← smul_eq_mul, map_smul, map_smul, ← hr, ← map_smul]
    rw [smul_eq_mul, smul_eq_mul, mul_comm]
  have hm : r ∈ IsLocalRing.maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    apply hf
    rw [he, ConcreteCategory.isIso_iff_bijective]
    exact hu.smul_bijective.comp g.bijective
  rw [he, Ext.mk₀_smul, Ext.comp_smul]
  exact Ext.smul_eq_zero_of_mem_annihilator_left (hP hm) _
