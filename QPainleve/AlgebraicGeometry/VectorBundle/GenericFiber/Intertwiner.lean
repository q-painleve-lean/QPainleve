/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.GenericFiber.Basic

/-! # Testing generic intertwiners on one affine open -/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {E F : FiniteLocallyFreeSheaf X}
    {U : X.Opens} [Nonempty U] {τ : X.functionField →+* X.functionField}

/-- A bundle map intertwines two semilinear maps of generic fibers precisely
when it intertwines their actions on sections of one nonempty affine open. -/
theorem semiconj_genericFiber_map_iff (f : E ⟶ F) (hU : IsAffineOpen U)
    {G : ((genericFiber X).obj E).obj →ₛₗ[τ] ((genericFiber X).obj E).obj}
    {H : ((genericFiber X).obj F).obj →ₛₗ[τ] ((genericFiber X).obj F).obj}
    {g : Γ(E.obj, U) → Γ(E.obj, U)} {h : Γ(F.obj, U) → Γ(F.obj, U)}
    (hg : Function.Semiconj (E.sectionsToGenericFiber U) g G)
    (hh : Function.Semiconj (F.sectionsToGenericFiber U) h H) :
    Function.Semiconj ((genericFiber X).map f).hom G H ↔ Function.Semiconj (f.hom.app U) g h := by
  constructor
  · intro he x
    apply F.sectionsToGenericFiber_injective U
    rw [sectionsToGenericFiber_naturality, hg x, he, hh, sectionsToGenericFiber_naturality]
  · intro he
    let a := ((genericFiber X).map f).hom.hom
    have hc : a.comp G = H.comp a := by
      apply LinearMap.ext_on_range (E.span_range_sectionsToGenericFiber_eq_top U hU)
      intro x
      simp only [LinearMap.comp_apply, a]
      rw [← hg x, ← sectionsToGenericFiber_naturality, he, hh, sectionsToGenericFiber_naturality]
    exact DFunLike.congr_fun hc

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
