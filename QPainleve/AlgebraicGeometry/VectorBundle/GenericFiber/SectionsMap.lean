/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.GenericFiber.Basic

/-! # Extending a map on affine sections to the generic fiber -/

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

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
