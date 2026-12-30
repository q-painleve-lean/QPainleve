/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Ext.Target
public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.ResidueField
import QPainleve.Algebra.Homology.DerivedCategory.Ext.Linear
import TauCeti.Algebra.Homology.DerivedCategory.Ext.Stalk
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes

/-!
# Orthogonality of residue field skyscrapers

By the stalk–skyscraper adjunction it suffices to work at the target point.
For a strict specialization `p ⤳ q`, a scalar in the maximal ideal at `q` outside
the prime of `p` acts invertibly on the source stalk and by zero on the target.
-/

public section

open CategoryTheory Abelian Limits DerivedCategory

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {p q : X}

open IsLocalRing

/-- A scalar surviving at a generalization acts invertibly on its skyscraper stalk. -/
theorem isIso_smul_stalk_skyscraperResidueField (h : p ⤳ q)
    (r : X.presheaf.stalk q)
    (hr : X.presheaf.stalkSpecializes h r ∉ maximalIdeal (X.presheaf.stalk p)) :
    IsIso (r • 𝟙 ((linearStalkFunctor q).obj (skyscraperResidueField p))) := by
  let e := skyscraperResidueFieldStalkAddEquiv h
  let a : X.residueField p := IsLocalRing.residue _ (X.presheaf.stalkSpecializes h r)
  have ha : IsUnit a := isUnit_iff_ne_zero.mpr (mt (residue_eq_zero_iff _).mp hr)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (fun m : (skyscraperResidueField p).presheaf.stalk q ↦ r • m)
  rw [← Function.Bijective.of_comp_iff' e.bijective]
  suffices (e ∘ fun m ↦ r • m) = (fun b ↦ a • b) ∘ e by
    rw [this]
    exact ha.smul_bijective.comp e.bijective
  funext m
  change e (r • m) = a * e m
  exact skyscraperResidueFieldStalkAddEquiv_smul h r m

/-- Ext between residue field skyscrapers of distinct points vanishes in every degree. -/
theorem subsingleton_ext_skyscraperResidueField_of_ne (hne : p ≠ q) (n : ℕ) :
    Subsingleton (Ext.{u} (skyscraperResidueField p) (skyscraperResidueField q) n) := by
  refine (Equiv.ofBijective _
    (mapExt_linearStalkFunctor_bijective_of_iso_skyscraper q (skyscraperResidueField p)
      (skyscraperResidueFieldIsoSkyscraper q) n)).subsingleton_congr.mpr ?_
  by_cases h : p ⤳ q
  · let P := (maximalIdeal (X.presheaf.stalk p)).comap (X.presheaf.stalkSpecializes h).hom
    have hP : P < maximalIdeal (X.presheaf.stalk q) :=
      lt_of_le_of_ne (le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance))
        (mt (TauCeti.AlgebraicGeometry.Scheme.comap_stalkSpecializes_maximalIdeal_eq_iff h).mp hne)
    obtain ⟨r, hr, hr'⟩ := exists_mem_notMem_of_lt hP
    refine Ext.subsingleton_of_isIso_smul_left_of_smul_right_eq_zero
      (isIso_smul_stalk_skyscraperResidueField h r hr') ?_ n
    ext x
    change (skyscraperResidueField q).presheaf.stalk q at x
    apply (skyscraperResidueFieldStalkLinearEquiv q).injective
    change skyscraperResidueFieldStalkLinearEquiv q (r • x) =
      skyscraperResidueFieldStalkLinearEquiv q 0
    rw [LinearEquiv.map_smul, map_zero, ResidueField.smul_eq_zero_of_mem_maximalIdeal hr]
  · exact TauCeti.subsingleton_ext_of_isZero_left
      (ModuleCat.isZero_iff_subsingleton.mpr (subsingleton_stalk_skyscraperResidueField h)) _ n

/-- Residue field skyscrapers of distinct points are orthogonal in every shift,
even when one point specializes to the other. -/
theorem subsingleton_hom_skyscraperResidueField_shift_of_ne
    [HasDerivedCategory.{w} X.Modules] (hne : p ≠ q) (i : ℤ) :
    Subsingleton ((singleFunctor X.Modules 0).obj (skyscraperResidueField p) ⟶
      ((singleFunctor X.Modules 0).obj (skyscraperResidueField q))⟦i⟧) := by
  by_cases hi : i = 0
  · subst i
    exact (Ext.homEquiv.{w, u} (n := 0)).subsingleton_congr.mp
      (subsingleton_ext_skyscraperResidueField_of_ne hne 0)
  exact (subsingleton_singleFunctor_shift_iff.{_, _, u, w} _ _).mpr
    (fun n ↦ subsingleton_ext_skyscraperResidueField_of_ne hne (n + 1)) i hi

end AlgebraicGeometry.Scheme.Modules
