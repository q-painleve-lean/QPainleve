/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
public import TauCeti.AlgebraicGeometry.Modules.Restriction.ExtensionByZero.Basic
import TauCeti.AlgebraicGeometry.Modules.Stalk.Iso

/-! # Extension by zero and stalk support -/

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

end AlgebraicGeometry.Scheme.Modules
