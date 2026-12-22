/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import QPainleve.RingTheory.AdicCompletion.Lifting
import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.LocalContraction
import TauCeti.RingTheory.Length

/-!
# Compatible lifts for an exceptional contraction

A compatible family of regular functions on the infinitesimal thickenings
of the scheme-theoretic exceptional fiber lifts to a single element of the
completed local base ring. The finite-level lifts come from the cohomology
of the exceptional ideal powers.

## References

* The Stacks Project, [Lemma 54.16.4](https://stacks.math.columbia.edu/tag/0C2L).
-/

public section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind

variable {R : Type u} [CommRing R] [IsLocalRing R]
  {X : Scheme.{u}} {E : X.IdealSheafData}

local notation "𝔪" => maximalIdeal R
local notation "𝔐" => ofIdealTop (Ideal.map
  (CommRingCat.Hom.hom (Iso.inv (Scheme.ΓSpecIso (CommRingCat.of R)))) (maximalIdeal R))
local notation "powLE" => pow_le_pow_right_of_le_one (a := E)
  (le_of_le_of_eq le_top (Eq.symm (one_eq_top (X := X))))

variable [IsNoetherianRing R]

/-- Every compatible family on the thickenings of the scheme-theoretic exceptional
fiber of a proper contraction over a Noetherian local spectrum lifts to the completed
base ring. Pulling back any representative of a truncation of the lift gives the
prescribed section on that thickening. -/
theorem exists_completion_lift_of_fiber_thickenings (hE : E.IsExceptionalCurveOfFirstKind)
    (f : X ⟶ Spec (.of R)) [IsProper f] (hI : (𝔐).comap f = E)
    (hU : (𝔐).support.compl ≤ f.isoLocus) [IsIso (f.app ⊤)]
    (s : ∀ n : ℕ, Γ((E ^ (n + 1)).subscheme, ⊤))
    (hs : ∀ n : ℕ, (inclusion (powLE (Nat.le_succ (n + 1)))).appTop (s (n + 1)) = s n) :
    ∃ x : AdicCompletion 𝔪 R, ∀ (n : ℕ) (r : R),
      AdicCompletion.evalₐ 𝔪 (n + 1) x = Ideal.Quotient.mk _ r →
        ((E ^ (n + 1)).subschemeι ≫ f).appTop ((Scheme.ΓSpecIso (.of R)).inv r) = s n := by
  have : IsIso f.appTop := ‹IsIso (f.app ⊤)›
  let q (n : ℕ) := (hE.quotientMaximalIdealPowRingEquiv f hI hU (n + 1)).toRingHom
  let t (n : ℕ) := (inclusion (powLE (Nat.le_succ (n + 1)))).appTop.hom
  have hq (n : ℕ) : Function.Surjective (q n) := RingEquiv.surjective _
  have hmk (n : ℕ) (r : R) : q n (Ideal.Quotient.mk _ r) =
      ((E ^ (n + 1)).subschemeι ≫ f).appTop ((Scheme.ΓSpecIso (.of R)).inv r) := by
    rw [Scheme.Hom.comp_appTop]
    exact hE.quotientMaximalIdealPowRingEquiv_mk f hI hU (n + 1) r
  have ht (n : ℕ) : (t n).comp (q (n + 1)) = (q n).comp
      (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))) := by
    apply Ideal.Quotient.ringHom_ext
    refine RingHom.ext fun r ↦ ?_
    have hj := congrArg Scheme.Hom.appTop
      (inclusion_subschemeι_assoc (powLE (Nat.le_succ (n + 1))) f)
    rw [Scheme.Hom.comp_appTop] at hj
    simp only [RingHom.comp_apply, Ideal.Quotient.factor_mk, hmk]
    exact ConcreteCategory.congr_hom hj ((Scheme.ΓSpecIso (.of R)).inv r)
  let (n : ℕ) : IsArtinian R (R ⧸ 𝔪 ^ (n + 1)) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp
      (TauCeti.isFiniteLength_quotient_maximalIdeal_pow (n + 1))).2
  obtain ⟨x, hx⟩ := AdicCompletion.exists_evalₐ_eq_of_compatible_quotients 𝔪 q t hq ht s hs
  exact ⟨x, fun n r hr ↦ (hmk n r).symm.trans ((congrArg (q n) hr).symm.trans (hx n))⟩

end AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind
