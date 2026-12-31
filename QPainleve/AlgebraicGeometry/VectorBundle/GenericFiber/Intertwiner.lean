/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.GenericFiber.Basic
import QPainleve.Algebra.Module.LinearMap.Semiconj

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
  rw [LinearMap.semiconj_iff_of_span_range_eq_top ((genericFiber X).map f).hom.hom G H hs]
  refine forall_congr' fun s ↦ ?_
  rw [← (F.sectionsToGenericFiber_injective V).eq_iff,
    sectionsToGenericFiber_naturality f V _, hg, hh, sectionsToGenericFiber_naturality f U s]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
