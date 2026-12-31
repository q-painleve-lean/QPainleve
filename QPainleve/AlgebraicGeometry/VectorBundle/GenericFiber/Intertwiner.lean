/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.GenericFiber.Basic

/-! # Testing generic intertwiners on sections -/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {E F : FiniteLocallyFreeSheaf X}
    {U : X.Opens} [Nonempty U] {τ : X.functionField →+* X.functionField}

/-- A bundle map intertwines two semilinear maps of generic fibers precisely
when the section square commutes on a source spanning the generic fiber.
The shifts may take values on a different nonempty open. -/
theorem semiconj_genericFiber_map_iff {V : X.Opens} [Nonempty V] (f : E ⟶ F)
    (hs : Submodule.span X.functionField (Set.range (E.sectionsToGenericFiber U)) = ⊤)
    {G : ((genericFiber X).obj E).obj →ₛₗ[τ] ((genericFiber X).obj E).obj}
    {H : ((genericFiber X).obj F).obj →ₛₗ[τ] ((genericFiber X).obj F).obj}
    {g : Γ(E.obj, U) → Γ(E.obj, V)} {h : Γ(F.obj, U) → Γ(F.obj, V)}
    (hg : ∀ s, E.sectionsToGenericFiber V (g s) = G (E.sectionsToGenericFiber U s))
    (hh : ∀ s, F.sectionsToGenericFiber V (h s) = H (F.sectionsToGenericFiber U s)) :
    Function.Semiconj ((genericFiber X).map f).hom G H ↔
      ∀ s, f.hom.app V (g s) = h (f.hom.app U s) := by
  constructor
  · intro he x
    apply F.sectionsToGenericFiber_injective V
    rw [sectionsToGenericFiber_naturality, hg x, he, hh, sectionsToGenericFiber_naturality]
  · intro he
    let a := ((genericFiber X).map f).hom.hom
    have hc : a.comp G = H.comp a := by
      apply LinearMap.ext_on_range hs
      intro x
      simp only [LinearMap.comp_apply, a]
      rw [← hg x, ← sectionsToGenericFiber_naturality, he, hh, sectionsToGenericFiber_naturality]
    exact DFunLike.congr_fun hc

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
