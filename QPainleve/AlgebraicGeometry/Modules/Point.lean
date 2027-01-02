/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
import TauCeti.Algebra.Category.ModuleCat.Equivalence
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections

/-! # Modules over an affine scheme with at most one point -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {R : CommRingCat.{u}} [Subsingleton (Spec R)]

/-- On a spectrum with at most one point, global sections reflect isomorphisms
of all sheaves of modules. Every open is either empty or the whole space. -/
theorem isIso_of_moduleSpecΓFunctor_map_of_subsingleton {M N : (Spec R).Modules} (f : M ⟶ N)
    [IsIso (moduleSpecΓFunctor.map f)] : IsIso f := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  rw [ConcreteCategory.isIso_iff_bijective]
  cases isEmpty_or_nonempty U with
  | inl h => exact Function.bijective_of_subsingleton' _
  | inr h =>
    obtain ⟨x, hx⟩ := h
    have hu : U = ⊤ := top_unique fun y _ ↦ (Subsingleton.elim x y) ▸ hx
    subst U
    have he := (ConcreteCategory.isIso_iff_bijective _).mp
      (inferInstance : IsIso (moduleSpecΓFunctor.map f))
    have hh := N.moduleSpecΓAddEquiv.bijective.comp (he.comp M.moduleSpecΓAddEquiv.symm.bijective)
    simpa only [Function.comp_def, f.moduleSpecΓAddEquiv_naturality,
      AddEquiv.apply_symm_apply] using hh

/-- On this spectrum all modules are recovered from their sections. -/
theorem moduleSpecΓFunctor_isEquivalence_of_subsingleton :
    (moduleSpecΓFunctor (R := R)).IsEquivalence := by
  have : IsIso (tilde.adjunction (R := R)).counit := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro M
    apply isIso_of_moduleSpecΓFunctor_map_of_subsingleton
  exact (tilde.adjunction (R := R)).toEquivalence.isEquivalence_inverse

/-- Every sheaf of modules on a spectrum with at most one point is
quasi-coherent, without a finiteness hypothesis. -/
theorem Scheme.Modules.isQuasicoherent_of_subsingleton_spec (M : (Spec R).Modules) :
    M.IsQuasicoherent := by
  rw [isQuasicoherent_iff_isIso_fromTildeΓ]
  exact isIso_of_moduleSpecΓFunctor_map_of_subsingleton ((tilde.adjunction (R := R)).counit.app M)

namespace Scheme.Modules

/-- On an affine scheme with at most one point, sections of an exhaustive
family of subobjects span the whole module. -/
theorem iSup_sections_eq_top {R : CommRingCat.{u}} [Subsingleton (Spec R)]
    {X : (Spec R).Modules} {ι : Type*} {P : ι → Subobject X} (h : ⨆ i, P i = ⊤) :
    ⨆ i, LinearMap.range (moduleSpecΓFunctor.map (P i).arrow).hom = ⊤ := by
  have := moduleSpecΓFunctor_isEquivalence_of_subsingleton (R := R)
  simpa only [OrderIso.map_iSup, OrderIso.map_top,
    Equivalence.subobjectOrderIsoSubmodule_apply] using!
    congrArg ((moduleSpecΓFunctor (R := R)).asEquivalence.symm.subobjectOrderIsoSubmodule X) h

/-- On an affine scheme with at most one point, vanishing of an intersection
of subobjects is equivalent to vanishing of the intersection of their ranges
on global sections. -/
theorem iInf_eq_bot_iff_iInf_range_eq_bot {R : CommRingCat.{u}} [Subsingleton (Spec R)]
    {X : (Spec R).Modules} {ι : Type*} (P : ι → Subobject X) :
    (⨅ i, P i) = ⊥ ↔
      (⨅ i, LinearMap.range (moduleSpecΓFunctor.map (P i).arrow).hom) = ⊥ := by
  let G := moduleSpecΓFunctor (R := R)
  have := moduleSpecΓFunctor_isEquivalence_of_subsingleton (R := R)
  rw [← (G.asEquivalence.symm.subobjectOrderIsoSubmodule X).injective.eq_iff]
  simp only [OrderIso.map_iInf, OrderIso.map_bot, Equivalence.subobjectOrderIsoSubmodule_apply]
  rfl

end Scheme.Modules

end AlgebraicGeometry
