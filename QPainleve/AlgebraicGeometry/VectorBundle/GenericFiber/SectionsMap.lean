/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.GenericFiber.Basic
import TauCeti.Algebra.Module.Torsion.Basic

/-! # Maps of affine sections and their generic fibers -/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X]
    {E F : FiniteLocallyFreeSheaf X} {U : X.Opens} [Nonempty U]

/-- If a map of sections is induced by a linear map on the generic fibers,
it intertwines any two actions of the same regular function. The function
may vanish, and the open need not be affine. -/
theorem semiconj_smul_of_genericFiber_map
    (φ : (genericFiber X).obj E ⟶ (genericFiber X).obj F)
    {f : Γ(E.obj, U) → Γ(F.obj, U)}
    (hφ : ∀ s, φ.hom (E.sectionsToGenericFiber U s) = F.sectionsToGenericFiber U (f s))
    (z : Γ(X, U)) {a : Γ(E.obj, U) → Γ(E.obj, U)} {b : Γ(F.obj, U) → Γ(F.obj, U)}
    (ha : ∀ s, a s = z • s) (hb : ∀ s, b s = z • s) :
    Function.Semiconj f a b := by
  intro s
  apply F.sectionsToGenericFiber_injective U
  erw [ha, hb, ← hφ, map_smulₛₗ, map_smul, hφ, map_smulₛₗ]

/-- Every linear map on sections over a nonempty affine open determines
a unique morphism of generic fibers. -/
theorem existsUnique_genericFiber_map_of_sections (hU : IsAffineOpen U)
    (f : Γ(E.obj, U) →ₗ[Γ(X, U)] Γ(F.obj, U)) :
    ∃! φ : (genericFiber X).obj E ⟶ (genericFiber X).obj F,
      ∀ s, φ.hom (E.sectionsToGenericFiber U s) = F.sectionsToGenericFiber U (f s) := by
  let := Module.compHom ((genericFiber X).obj E).obj (X.germToFunctionField U).hom
  let := Module.compHom ((genericFiber X).obj F).obj (X.germToFunctionField U).hom
  have := IsScalarTower.of_compHom Γ(X, U) X.functionField ((genericFiber X).obj E).obj
  have := IsScalarTower.of_compHom Γ(X, U) X.functionField ((genericFiber X).obj F).obj
  have h := E.isBaseChange_sectionsToGenericFiber U hU
  let g := ((F.sectionsToGenericFiber U).toLinearMapOfCompHom fun _ _ ↦ rfl).comp f
  let φ : (genericFiber X).obj E ⟶ (genericFiber X).obj F :=
    ObjectProperty.homMk (ModuleCat.ofHom (h.lift g))
  have hφ (s) : φ.hom (E.sectionsToGenericFiber U s) = F.sectionsToGenericFiber U (f s) := by
    change ModuleCat.ofHom (h.lift g) _ = _
    rw [ModuleCat.ofHom_apply]
    simpa only [LinearMap.comp_apply, LinearMap.coe_toLinearMapOfCompHom, g] using h.lift_eq g s
  refine ⟨φ, hφ, fun ψ hψ ↦ ?_⟩
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply h.algHom_ext
  intro s
  rw [LinearMap.coe_toLinearMapOfCompHom]
  exact (hψ s).trans (hφ s).symm

/-- The inverse image of a submodule of affine sections has torsion quotient
exactly when the generic span of the submodule contains the generic image of the bundle map. -/
theorem isTorsion_quotient_comap_appₗ_iff (hU : IsAffineOpen U)
    (S : Submodule Γ(X, U) Γ(E.obj, U)) (i : F ⟶ E) :
    Module.IsTorsion Γ(X, U) (Γ(F.obj, U) ⧸ S.comap (i.hom.appₗ U)) ↔
      LinearMap.range ((genericFiber X).map i).hom.hom ≤
        Submodule.span X.functionField (E.sectionsToGenericFiber U '' S) := by
  refine (Submodule.isTorsion'_quotient_iff (S.comap (i.hom.appₗ U))
    (nonZeroDivisors Γ(X, U))).trans ?_
  simp only [mem_nonZeroDivisors_iff_ne_zero, Submodule.mem_comap, map_smul,
    Scheme.Modules.Hom.appₗ_apply]
  constructor
  · rintro ht _ ⟨v, rfl⟩
    obtain ⟨c, hc, t, ht'⟩ := F.exists_sectionsToGenericFiber_eq_smul hU v
    obtain ⟨a, ha, hmem⟩ := ht t
    have ha' := (map_ne_zero_iff _ (X.germToFunctionField_injective U)).mpr ha
    rw [← Submodule.smul_mem_iff _ hc, ← map_smul, ← ht',
      ← Submodule.smul_mem_iff _ ha']
    exact Submodule.subset_span ⟨_, hmem, by rw [map_smulₛₗ, sectionsToGenericFiber_naturality]⟩
  intro hi x
  obtain ⟨a, ha, s, hs, he⟩ := E.exists_sectionsToGenericFiber_eq_smul_of_mem_span hU S
    (v := E.sectionsToGenericFiber U (i.hom.app U x))
    (hi ⟨F.sectionsToGenericFiber U x, (sectionsToGenericFiber_naturality i U x).symm⟩)
  refine ⟨a, ha, ?_⟩
  have heq : s = a • i.hom.app U x := E.sectionsToGenericFiber_injective U (by rwa [map_smulₛₗ])
  rwa [← heq]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
