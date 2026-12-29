/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Ext.Adjunction
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
public import TauCeti.AlgebraicGeometry.Modules.Restriction.ExtensionByZero.Basic
import TauCeti.AlgebraicGeometry.Modules.Stalk.Iso
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Modules.Restriction.Stalk

/-!
# Excision for Ext of module sheaves

Restriction to an open containing the stalk support of the first argument preserves
Ext in every degree. The second argument is arbitrary.
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Extension by zero recovers a module from its restriction precisely when the open
contains its stalk support. -/
theorem isIso_extendByZeroAdjunction_counit_app_iff_stalkSupport_subset
    (U : X.Opens) (M : X.Modules) :
    IsIso ((extendByZeroAdjunction U).counit.app M) ↔ M.stalkSupport ⊆ U := by
  constructor
  · intro h
    rw [← stalkSupport_eq_of_iso (N := M) (asIso ((extendByZeroAdjunction U).counit.app M)),
      Functor.comp_obj]
    intro x hx
    by_contra hU
    exact (not_nontrivial_iff_subsingleton.mpr
      (subsingleton_stalk_extendByZero U _ hU)) (mem_stalkSupport.mp hx)
  · intro h
    refine (Hom.isIso_iff_forall_bijective_stalkₗ _).mpr fun x ↦ ?_
    by_cases hx : x ∈ U
    · have h' := isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app M hx
      dsimp only [stalkFunctor_obj, stalkFunctor_map] at h'
      rw [ConcreteCategory.isIso_iff_bijective, ← Hom.coe_stalkₗ] at h'
      exact h'
    · dsimp only [Functor.comp_obj, Functor.id_obj]
      have := subsingleton_stalk_extendByZero U ((restrictFunctor U.ι).obj M) hx
      have : Subsingleton (M.presheaf.stalk x) :=
        not_nontrivial_iff_subsingleton.mp fun hx' ↦ hx (h (mem_stalkSupport.mpr hx'))
      exact Function.bijective_of_subsingleton' _

/-- Restricting along an open immersion whose image contains the stalk support of the
source induces a bijection on Ext for every target. -/
theorem mapExt_restrictFunctor_bijective_of_stalkSupport_subset
    {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (M N : X.Modules) (hM : M.stalkSupport ⊆ Set.range j) (n : ℕ) :
    Function.Bijective ((restrictFunctor j).mapExtAddHom.{u, u} M N n) := by
  -- Factor restriction through the open image and transport the adjunction.
  let e := (restrictEquivalence j.isoOpensRange).symm
  let i : restrictFunctor j.opensRange.ι ⋙ e.inverse ≅ restrictFunctor j :=
    by simpa [e] using restrictFunctorOpensRangeIso j
  let adj := (e.toAdjunction.comp (extendByZeroAdjunction j.opensRange)).ofNatIsoRight i
  have := (isIso_extendByZeroAdjunction_counit_app_iff_stalkSupport_subset j.opensRange M).mpr hM
  have : IsIso (adj.counit.app M) := by
    simp only [adj, Adjunction.ofNatIsoRight, NatTrans.comp_app,
      Functor.whiskerRight_app, Adjunction.comp_counit_app]
    infer_instance
  exact adj.mapExt_bijective_of_isIso_counit_app.{u, u} M N n

/-- If the target vanishes on an open neighborhood of the source support, all Ext
groups vanish. Neither sheaf needs to be quasi-coherent. -/
theorem subsingleton_ext_of_disjoint_stalkSupport_closure
    (M N : X.Modules) (h : Disjoint M.stalkSupport (closure N.stalkSupport)) (n : ℕ) :
    Subsingleton (Abelian.Ext.{u} M N n) := by
  let U : X.Opens := ⟨(closure N.stalkSupport)ᶜ, isClosed_closure.isOpen_compl⟩
  have hs : M.stalkSupport ⊆ Set.range U.ι := by
    simpa using (show M.stalkSupport ⊆ (U : Set X) from Set.disjoint_left.mp h)
  have hz : Limits.IsZero (N.restrict U.ι) := by
    apply (isZero_iff_forall_subsingleton_stalk _).mpr
    intro x
    apply not_nontrivial_iff_subsingleton.mp
    intro hx
    exact x.property (subset_closure (mem_stalkSupport.mpr
      ((restrictStalkAddEquiv U.ι N x).toEquiv.nontrivial_congr.mp hx)))
  have := TauCeti.subsingleton_ext_of_isZero_right.{u} (M.restrict U.ι) hz n
  exact (mapExt_restrictFunctor_bijective_of_stalkSupport_subset U.ι M N hs n).1.subsingleton

end AlgebraicGeometry.Scheme.Modules
