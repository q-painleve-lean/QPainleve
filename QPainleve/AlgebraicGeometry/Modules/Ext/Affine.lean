/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Ext.FullyFaithful
public import QPainleve.Algebra.Homology.DerivedCategory.Ext.Map
public import QPainleve.AlgebraicGeometry.Modules.Tilde.Stalk
public import QPainleve.Algebra.Category.ModuleCat.Ext.Localization
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Tilde
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine

/-! # Ext over affine schemes and their local rings -/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {R : CommRingCat.{u}}

/-- Forming associated sheaves on an affine scheme preserves Ext in every degree, computed
in the category of all sheaves of modules. -/
theorem tilde.mapExt_bijective (M N : ModuleCat.{u} R) (n : ℕ) :
    Function.Bijective ((tilde.functor R).mapExtAddHom.{u, u} M N n) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} R)
  let := HasDerivedCategory.standard (Spec R).Modules
  exact (tilde.functor R).mapExt_bijective_of_fullyFaithful_mapDerivedCategory
    (TauCeti.AlgebraicGeometry.Coherent.fullyFaithfulMapDerivedCategoryTildeFunctor R) M N n

/-- On an affine scheme, taking stalks compares Ext out of an associated sheaf with
Ext over the local ring whenever all primes in its support generalize the point. -/
theorem tilde.mapExt_linearStalkFunctor_bijective_of_support_subset [IsNoetherianRing R]
    (p : Spec R) (M N : ModuleCat.{u} R) [Module.Finite R M]
    (h : Module.support R M ⊆ Set.Iic (p : PrimeSpectrum R)) (n : ℕ) :
    Function.Bijective ((Scheme.Modules.linearStalkFunctor (X := Spec R) p).mapExtAddHom.{u, u}
      (tilde M) (tilde N) n) := by
  let : Algebra R ((Spec R).presheaf.stalk p) := StructureSheaf.stalkAlgebra R p
  have : (p : PrimeSpectrum R).asIdeal.IsPrime := (p : PrimeSpectrum R).isPrime
  have : IsLocalization.AtPrime ((Spec R).presheaf.stalk p) (p : PrimeSpectrum R).asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R p
  have := IsLocalization.flat ((Spec R).presheaf.stalk p) (p : PrimeSpectrum R).asIdeal.primeCompl
  have hb := (Functor.mapExt_bijective_iff_of_natIso.{u, u}
    (extendScalarsIsoStalkFunctor (R := R) p) M N n).mp
    (ModuleCat.mapExtAddHom_extendScalars_bijective_of_support_subset M N n (p : PrimeSpectrum R) h)
  rw [Functor.mapExtAddHom_comp.{u, u, u}] at hb
  exact (Function.Bijective.of_comp_iff _ (tilde.mapExt_bijective M N n)).mp hb

/-- For quasi-coherent modules on a Noetherian spectrum, the stalk computes Ext if
the finite type source is supported on generalizations of the point. -/
theorem Scheme.Modules.mapExt_linearStalkFunctor_bijective_of_spec [IsNoetherianRing R]
    (p : Spec R) (M N : (Spec R).Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    [N.IsQuasicoherent] (h : ∀ q ∈ M.stalkSupport, q ⤳ p) (n : ℕ) :
    Function.Bijective ((linearStalkFunctor p).mapExtAddHom.{u, u} M N n) := by
  let i := asIso M.fromTildeΓ
  let j := asIso N.fromTildeΓ
  rw [← Functor.mapExt_bijective_iff_of_iso _ i j]
  have : Module.Finite R ((modulesSpecToSheaf.obj M).presheaf.obj (.op ⊤)) := M.finite_moduleSpecΓ
  apply tilde.mapExt_linearStalkFunctor_bijective_of_support_subset
  intro q hq
  apply (PrimeSpectrum.le_iff_specializes _ _).mpr
  apply h
  rw [← stalkSupport_eq_of_iso i, tilde.stalkSupport]
  exact hq

end AlgebraicGeometry
