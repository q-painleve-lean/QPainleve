/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Ext.Skyscraper
public import TauCeti.AlgebraicGeometry.Modules.DepthAtPoint
public import QPainleve.AlgebraicGeometry.IdealSheaf.Image.Stalk
import QPainleve.Algebra.Category.ModuleCat.Ext.ResidueField

/-!
# Detecting the zero locus of a line bundle section by Ext from closed points

The vanishing test takes any nonzero Ext class from the point. In particular,
it does not require the Ext group to be one-dimensional.
-/

public section

open CategoryTheory CategoryTheory.Abelian IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- A line bundle has the depth of the local ring at every point. -/
theorem stalkDepth_eq_depth_of_isInvertible (L : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L] (x : X) :
    L.stalkDepth x = depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)) := by
  rw [stalkDepth_def]
  exact depth_eq_of_iso (nonempty_linearEquiv_stalk_of_isInvertible L x).some.symm.toModuleIso

variable [IsLocallyNoetherian X] {x : X} {n : ℕ}

/-- The depth at a closed point is the first nonvanishing Ext degree from
its skyscraper. In particular, at depth two a nonzero point class exists. -/
theorem stalkDepth_eq_iff_nontrivial_ext_skyscraperResidueField
    {M : X.Modules} [M.IsQuasicoherent] (hx : IsClosed ({x} : Set X)) :
    M.stalkDepth x = n ↔ Nontrivial (Ext.{u} (skyscraperResidueField x) M n) ∧
      ∀ i < n, Subsingleton (Ext.{u} (skyscraperResidueField x) M i) := by
  rw [stalkDepth_def, depth_eq_depth_residueField, ModuleCat.depth_eq_iff]
  refine and_congr (skyscraperResidueFieldExtAddEquiv hx M n).toEquiv.nontrivial_congr.symm ?_
  exact forall_congr' fun i ↦ forall_congr' fun _ ↦
    (skyscraperResidueFieldExtAddEquiv hx M i).toEquiv.subsingleton_congr.symm


/-- Ext from a closed point vanishes strictly below the depth of the target at that point. -/
theorem subsingleton_ext_skyscraperResidueField_of_lt_stalkDepth
    {M : X.Modules} [M.IsQuasicoherent] (hx : IsClosed ({x} : Set X))
    (hn : n < M.stalkDepth x) :
    Subsingleton (Ext.{u} (skyscraperResidueField x) M n) := by
  apply (skyscraperResidueFieldExtAddEquiv hx M n).toEquiv.subsingleton_congr.mpr
  apply ModuleCat.subsingleton_ext_of_lt_depth
  rwa [stalkDepth_def, depth_eq_depth_residueField] at hn

/-- A map killing a nonzero Ext class from a closed point cannot be invertible there. -/
theorem not_isIso_linearStalkFunctor_map_of_comp_eq_zero
    (hx : IsClosed ({x} : Set X)) {M N : X.Modules} [M.IsQuasicoherent] (f : M ⟶ N)
    {a : Ext.{u} (skyscraperResidueField x) M n} (ha : a ≠ 0)
    (h : a.comp (Ext.mk₀ f) (add_zero n) = 0) :
    ¬ IsIso ((linearStalkFunctor x).map f) := by
  intro hi
  apply ha
  apply (mapExt_linearStalkFunctor_bijective_skyscraperResidueField hx M n).injective
  have he := congrArg (Ext.mapExactFunctor (linearStalkFunctor x)) h
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_zero] at he
  have he' := congrArg
    (fun b ↦ b.comp (Ext.mk₀ (inv ((linearStalkFunctor x).map f))) (add_zero n)) he
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, IsIso.hom_inv_id,
    Ext.comp_mk₀_id, Ext.zero_comp] at he'
  rw [Functor.mapExtAddHom_coe, Ext.mapExactFunctor_zero]
  exact he'

/-- A map of line bundles that fails to be an isomorphism at a closed point kills
every Ext class from that point. -/
theorem comp_eq_zero_of_not_isIso_linearStalkFunctor_map
    (hx : IsClosed ({x} : Set X)) {M N : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    (f : M ⟶ N) (hf : ¬ IsIso ((linearStalkFunctor x).map f))
    (a : Ext.{u} (skyscraperResidueField x) M n) :
    a.comp (Ext.mk₀ f) (add_zero n) = 0 := by
  apply (skyscraperResidueFieldExtAddEquiv hx N n).injective
  rw [skyscraperResidueFieldExtAddEquiv_comp_mk₀, map_zero]
  apply Ext.comp_mk₀_eq_zero_of_not_isIso_of_rank_one
    (nonempty_linearEquiv_stalk_of_isInvertible M x).some
    (nonempty_linearEquiv_stalk_of_isInvertible N x).some
  · rw [← linearStalkFunctor_map_hom]
    exact hf
  · exact le_of_eq Ideal.annihilator_quotient.symm

/-- A functional on a line bundle kills a nonzero Ext class from a closed
point exactly when the point belongs to its zero locus. This includes the
case where the section vanishes identically on some components. -/
theorem Hom.comp_mk₀_eq_zero_iff_mem_support_imageIdealSheaf
    {L : X.Modules} [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
    (s : L ⟶ Modules.unit X) (hx : IsClosed ({x} : Set X))
    {a : Ext.{u} (skyscraperResidueField x) L n} (ha : a ≠ 0) :
    a.comp (Ext.mk₀ s) (add_zero n) = 0 ↔ x ∈ s.imageIdealSheaf.support := by
  rw [← not_iff_not, ← s.epi_linearStalkFunctor_map_iff_notMem_support_imageIdealSheaf x]
  constructor
  · intro h
    have := not_not.mp (mt (fun h ↦ comp_eq_zero_of_not_isIso_linearStalkFunctor_map hx s h a) h)
    infer_instance
  · intro h he
    exact not_isIso_linearStalkFunctor_map_of_comp_eq_zero hx s ha he
      (s.isIso_linearStalkFunctor_map_of_epi x)

end AlgebraicGeometry.Scheme.Modules
