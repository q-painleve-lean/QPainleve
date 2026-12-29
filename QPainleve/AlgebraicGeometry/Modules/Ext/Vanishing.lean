/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Ext.Skyscraper
public import TauCeti.AlgebraicGeometry.Modules.DepthAtPoint
import QPainleve.AlgebraicGeometry.LineBundle.Stalk
public import QPainleve.AlgebraicGeometry.IdealSheaf.Image.Stalk
import QPainleve.Algebra.Category.ModuleCat.Ext.ResidueField

/-!
# Detecting the zero locus of a functional by Ext from closed points

The vanishing test takes any nonzero Ext class from the point. In particular,
it does not require the Ext group to be one-dimensional.
-/

public section

open CategoryTheory CategoryTheory.Abelian IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

variable [IsLocallyNoetherian X] {x : X} {n : ℕ}

/-- The depth at a closed point is the first nonvanishing Ext degree from
its skyscraper. In particular, at depth two a nonzero point class exists. -/
theorem stalkDepth_eq_iff_ext_skyscraperResidueField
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
theorem not_isIso_linearStalkFunctor_map_of_comp_mk₀_eq_zero
    (hx : IsClosed ({x} : Set X)) {M N : X.Modules} [M.IsQuasicoherent] (f : M ⟶ N)
    {a : Ext.{u} (skyscraperResidueField x) M n} (ha : a ≠ 0)
    (h : a.comp (Ext.mk₀ f) (add_zero n) = 0) :
    ¬ IsIso ((linearStalkFunctor x).map f) := by
  intro hi
  apply ha
  apply (mapExt_linearStalkFunctor_bijective_skyscraperResidueField hx M n).injective
  have he := congrArg (Ext.mapExactFunctor (linearStalkFunctor x)) h
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_zero] at he
  let F := extFunctorObj.{u} ((linearStalkFunctor x).obj (skyscraperResidueField x)) n
  apply (AddCommGrpCat.mono_iff_injective (F.map ((linearStalkFunctor x).map f))).mp inferInstance
  rw [Functor.mapExtAddHom_coe, Ext.mapExactFunctor_zero, map_zero]
  exact he

/-- A noninvertible map between free stalks of rank one at a closed point kills
every Ext class from that point. -/
theorem comp_mk₀_eq_zero_of_not_isIso_linearStalkFunctor_map
    (hx : IsClosed ({x} : Set X)) {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent]
    (eM : X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] M.presheaf.stalk x)
    (eN : X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] N.presheaf.stalk x)
    (f : M ⟶ N) (hf : ¬ IsIso ((linearStalkFunctor x).map f))
    (a : Ext.{u} (skyscraperResidueField x) M n) :
    a.comp (Ext.mk₀ f) (add_zero n) = 0 := by
  apply (skyscraperResidueFieldExtAddEquiv hx N n).injective
  rw [skyscraperResidueFieldExtAddEquiv_comp_mk₀, map_zero]
  apply Ext.comp_mk₀_eq_zero_of_not_isIso_of_free_rank_one
    eM eN
  · rw [← linearStalkFunctor_map_hom]
    exact hf
  · exact le_of_eq Ideal.annihilator_quotient.symm

/-- A functional with source free of rank one at the point kills a nonzero Ext class from a closed
point exactly when the point belongs to its zero locus. This includes the
case where the section vanishes identically on some components. -/
theorem Hom.comp_mk₀_eq_zero_iff_mem_support_imageIdealSheaf
    {L : X.Modules} [L.IsQuasicoherent]
    (e : X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] L.presheaf.stalk x)
    (s : L ⟶ Modules.unit X) (hx : IsClosed ({x} : Set X))
    {a : Ext.{u} (skyscraperResidueField x) L n} (ha : a ≠ 0) :
    a.comp (Ext.mk₀ s) (add_zero n) = 0 ↔ x ∈ s.imageIdealSheaf.support := by
  let := stalkModule (SheafOfModules.unit X.ringCatSheaf : X.Modules) x
  rw [← not_iff_not, ← s.epi_linearStalkFunctor_map_iff_notMem_support_imageIdealSheaf x]
  constructor
  · intro h
    have := not_not.mp (mt (fun h ↦
      comp_mk₀_eq_zero_of_not_isIso_linearStalkFunctor_map hx e (unitStalkLinearEquiv x) s h a) h)
    infer_instance
  · intro h he
    have := Module.Finite.equiv (unitStalkLinearEquiv x)
    let i := e.symm.trans (unitStalkLinearEquiv x)
    exact not_isIso_linearStalkFunctor_map_of_comp_mk₀_eq_zero hx s ha he
      (s.isIso_linearStalkFunctor_map_of_epi i.toLinearMap i.injective)

end AlgebraicGeometry.Scheme.Modules
