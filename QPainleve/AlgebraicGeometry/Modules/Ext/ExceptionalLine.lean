/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.Modules.Linear
import QPainleve.AlgebraicGeometry.Modules.Ext.Cohomology
import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
import TauCeti.Algebra.Homology.DerivedCategory.Ext.Stalk

/-! # Exceptional line bundles -/

public section

open CategoryTheory Abelian MonoidalCategory DerivedCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] (D : InvertibleSheaf X)

local notation "F" => (singleFunctor X.Modules (0 : ℤ))
local notation "E" => (Functor.obj F D.obj)

/-- If every global function is a unique constant, every derived endomorphism of a
line bundle is multiplication by a unique scalar. -/
theorem bijective_algebraMap_end_singleFunctor {k : Type u} [CommRing k]
    [X.Over (Spec (.of k))] (h : Function.Bijective (baseRingToGlobalSections k X)) :
    Function.Bijective (algebraMap k (End E)) := by
  let e := (Functor.FullyFaithful.ofFullyFaithful F).algEquivEnd k D.obj
  convert e.bijective.comp ((globalSectionsAction_bijective D.obj).comp h) using 1
  funext r
  rw [Function.comp_apply, Function.comp_apply, ← e.commutes]
  apply congrArg e
  apply End.ext
  rw [End.algebraMap_asHom, smul_eq_comp_globalSectionsSmul, Category.id_comp,
    globalSectionsAction_apply]

/-- Vanishing of positive structure sheaf cohomology makes a line bundle orthogonal
to all its nonzero shifts. -/
theorem subsingleton_hom_singleFunctor_shift
    (h : ∀ i : ℕ, Subsingleton (Cohomology (𝟙_ X.Modules) (i + 1))) :
    ∀ j : ℤ, j ≠ 0 → Subsingleton (E ⟶ (E)⟦j⟧) := by
  apply (subsingleton_singleFunctor_shift_iff.{_, _, u, v} _ _).mpr
  intro i
  obtain ⟨e⟩ := nonempty_extTensorLeftAddEquivCohomology D (𝟙_ X.Modules) (i + 1)
  exact ((TauCeti.extAddEquivOfIso (Iso.refl D.obj) (ρ_ D.obj).symm (i + 1)).trans
    e).toEquiv.subsingleton_congr.mpr (h i)

end AlgebraicGeometry.Scheme.Modules
