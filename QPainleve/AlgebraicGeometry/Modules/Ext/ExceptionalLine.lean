/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.Modules.Linear
import QPainleve.AlgebraicGeometry.Modules.Ext.Cohomology
import QPainleve.AlgebraicGeometry.Modules.Tensor.Sections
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
  let M := 𝟙_ X.Modules
  let e := tensorWithSectionEquiv k D.obj M
  let s : Γ(M, ⊤) := (1 : Γ(X, ⊤))
  have he : e s = (ρ_ D.obj).inv := by
    have hu : M.unitHomEquivTop.symm s = 𝟙 M :=
      (Equiv.symm_apply_eq _).mpr (unitHomEquivTop_apply M (𝟙 M)).symm
    unfold e
    rw [tensorWithSectionEquiv_apply, tensorWithSection_def, hu, whiskerLeft_id, Category.comp_id]
  let a := (ρ_ D.obj).homToEquiv (Z := D.obj)
  let b := (Functor.FullyFaithful.ofFullyFaithful F).homEquiv (X := D.obj) (Y := D.obj)
  convert (End.homEquiv (X := E)).symm.bijective.comp
    (b.bijective.comp (a.bijective.comp (e.bijective.comp h))) using 1
  funext r
  apply End.ext
  rw [End.algebraMap_asHom]
  change r • 𝟙 E = (F).map (e (baseRingToGlobalSections k X r) ≫ (ρ_ D.obj).hom)
  have hr : (baseRingToGlobalSections k X r : Γ(M, ⊤)) = r • s := by
    rw [base_smul_globalSections]
    exact (mul_one _).symm
  rw [hr, _root_.map_smul, he, Linear.smul_comp, Iso.inv_hom_id, Functor.map_smul,
    CategoryTheory.Functor.map_id]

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
