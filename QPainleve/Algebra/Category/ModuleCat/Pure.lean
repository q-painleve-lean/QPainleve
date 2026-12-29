/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.RingTheory.Pure.Basic

/-! # Scalar extension of pure short exact sequences -/

public section

open CategoryTheory

universe u v t

variable {R : Type u} [CommRing R] {S : Type t} [CommRing S]

/-- A pure linear map gives a monomorphism after arbitrary scalar extension. -/
theorem ModuleCat.mono_extendScalars_of_isPure (f : R →+* S)
    {X Y : ModuleCat.{v} R} {g : X ⟶ Y} (hg : g.hom.IsPure) :
    Mono ((ModuleCat.extendScalars f).map g) := by
  let _ := f.toAlgebra
  exact (ModuleCat.mono_iff_injective _).mpr (hg.lTensor_injective S)

/-- Scalar extension preserves short exact sequences with pure first map.
The new scalar ring can live in a larger universe than the original modules. -/
theorem CategoryTheory.ShortComplex.ShortExact.extendScalars_of_isPure
    {T : ShortComplex (ModuleCat.{v} R)} (h : T.ShortExact) (f : R →+* S)
    (hp : T.f.hom.IsPure) : (T.map (ModuleCat.extendScalars f)).ShortExact := by
  let _ := f.toAlgebra
  refine ShortComplex.ShortExact.mk' ?_ (ModuleCat.mono_extendScalars_of_isPure f hp) ?_
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact lTensor_exact S
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).mp h.exact)
      h.moduleCat_surjective_g
  · exact (ModuleCat.epi_iff_surjective _).mpr
      (LinearMap.lTensor_surjective S h.moduleCat_surjective_g)
