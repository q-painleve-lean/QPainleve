/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.TorsionDivisor
public import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.EulerPairing
public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Derived.Weight
import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.Pullback

/-! # Computing the derived weight from a strictly perfect representative -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

open DerivedCategory TauCeti.AlgebraicGeometry.Chow

namespace AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect

universe w

variable {X : Scheme.{u}} [IsIntegral X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [HasDerivedCategory.{w} X.Modules] {K : CochainComplex X.Modules ℤ}
    (k : Type u) [Field k] [X.Over (Spec (.of k))]

/-- The weight uses the same class as the alternating determinant of a strictly
perfect representative. -/
theorem derivedWeightedEulerChar_eq_classIntersectionNumber_determinantClass_add
    [IsNoetherian X] (h : isStrictlyPerfect X K)
    (hd : ∀ (i : ℤ) (x : X), HasProjectiveDimensionLE
      (ModuleCat.of (X.presheaf.stalk x) ((K.homology i).presheaf.stalk x)) 1)
    (ht : ∀ i, genericPoint X ∉ (K.homology i).stalkSupport)
    (H : LineBundleClass X) (d : ℤ) :
    derivedWeightedEulerChar k H d (Q.obj K) =
      classIntersectionNumber k X H h.determinantClass +
        d * derivedLengthEulerChar k (Q.obj K) := by
  rw [derivedWeightedEulerChar_def, h.derivedTorsionClass_eq_determinantClass hd ht]
  rfl

/-- For an effective Cartier curve the intersection term is minus the Euler pairing
with any line on the curve, since generic exactness kills the virtual rank. -/
theorem derivedWeightedEulerChar_eq_neg_eulerPairingBelow_add
    [IsProper (X ↘ Spec (.of k))] (h : isStrictlyPerfect X K)
    (hd : ∀ (i : ℤ) (x : X), HasProjectiveDimensionLE
      (ModuleCat.of (X.presheaf.stalk x) ((K.homology i).presheaf.stalk x)) 1)
    (ht : ∀ i, genericPoint X ∉ (K.homology i).stalkSupport)
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) (hC : topologicalKrullDim I.subscheme ≤ 1)
    (L : InvertibleSheaf I.subscheme) (d : ℤ) :
    letI := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    derivedWeightedEulerChar k (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ d (Q.obj K) =
      -h.eulerPairingBelow k ((pushforward I.subschemeι).obj L.obj) 2 +
        d * derivedLengthEulerChar k (Q.obj K) := by
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have hr (c : I.subscheme) : h.virtualRank (I.subschemeι c) = 0 :=
    (h.isLocallyConstant_virtualRank.apply_eq_of_preconnectedSpace _ _).trans
      (h.virtualRank_eq_zero_of_notMem_stalkSupport _ ht)
  rw [h.derivedWeightedEulerChar_eq_classIntersectionNumber_determinantClass_add k hd ht,
    classIntersectionNumber_comm,
    classIntersectionNumber_eq_intersectionNumber_of_isEffectiveCartier k hI hC,
    h.eulerPairingBelow_pushforward_eq k hC I.subschemeι L hr, zero_mul, zero_sub, neg_neg]

end AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect
