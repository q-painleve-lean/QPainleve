/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Perfect.Basic
public import TauCeti.Algebra.Module.PseudoCoherent.FiniteProjectiveDimension

/-!
# Perfect objects from finite projective resolutions

An `m`-fpd module gives a perfect complex concentrated in any degree. The
finite generation condition on the successive syzygies is important over
non-noetherian bases.
-/

public section

open CategoryTheory DerivedCategory TauCeti.DerivedDeRham

universe w u v

namespace TauCeti.Module.IsFPD

variable {R : Type u} [Ring R] [Small.{v} R] [HasDerivedCategory.{w} (ModuleCat.{v} R)]
  {M : Type v} [AddCommGroup M] [Module R M] {m : ℕ}

private theorem isPerfect_single_zero (h : TauCeti.Module.IsFPD R M m) :
    IsPerfect R ((singleFunctor (ModuleCat.{v} R) 0).obj (ModuleCat.of R M)) := by
  induction m generalizing M with
  | zero =>
    obtain ⟨_, _⟩ := zero_iff.mp h
    exact ModuleCat.isPerfect_single (ModuleCat.of R M) 0
  | succ m ih =>
    have := h.isPseudoCoherentOver.finite
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
    let e := Shrink.linearEquiv.{v} R (Fin k → R)
    have : Module.Finite R (Shrink.{v} (Fin k → R)) := .equiv e.symm
    have : Module.Projective R (Shrink.{v} (Fin k → R)) := .of_equiv e.symm
    let g := f ∘ₗ e.toLinearMap
    have hg : Function.Surjective g := hf.comp e.surjective
    exact ObjectProperty.ext_of_isTriangulatedClosed₃ (IsPerfect R) _
      (g.shortExact_shortComplexKer hg).singleTriangle_distinguished
      (ih ((succ_iff_ker hg).mp h))
      (ModuleCat.isPerfect_single (ModuleCat.of R (Shrink.{v} (Fin k → R))) 0)

/-- A module admitting a finite resolution by finite projective modules is
perfect when placed in any degree. -/
theorem isPerfect_single (h : TauCeti.Module.IsFPD R M m) (n : ℤ) :
    IsPerfect R ((singleFunctor (ModuleCat.{v} R) n).obj (ModuleCat.of R M)) :=
  (h.isPerfect_single_zero.shift (-n)).of_iso
    (((singleFunctors (ModuleCat.{v} R)).shiftIso (-n) n 0 (neg_add_cancel n)).app _)

end TauCeti.Module.IsFPD
