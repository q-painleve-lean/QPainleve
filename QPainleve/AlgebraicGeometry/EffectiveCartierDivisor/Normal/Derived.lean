/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Normal
public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Twist
import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.ResidueField

/-! # The positive twist triangle and the normal line -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated CategoryTheory.MonoidalCategory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {I : X.IdealSheafData}
    [HasDerivedCategory.{v} X.Modules] (hI : I.IsEffectiveCartier)

/-- A class closed under cones and isomorphisms contains the pushed-forward normal
line whenever it contains the structure sheaf and the positive divisor line. -/
theorem IsEffectiveCartier.prop_normalPushforward
    {P : ObjectProperty (DerivedCategory X.Modules)}
    [P.IsTriangulatedClosed₃] [P.IsClosedUnderIsomorphisms]
    (h₀ : P ((singleFunctor _ 0).obj (𝟙_ X.Modules)))
    (h₁ : P ((singleFunctor _ 0).obj hI.toInvertibleSheaf.dual.obj)) :
    P ((singleFunctor _ 0).obj hI.normalPushforward) := by
  rw [hI.normalPushforward_def]
  let L := hI.toInvertibleSheaf.dual
  have hs := I.shortExact_tensor_toPushforwardSubscheme L.obj
  exact P.ext_of_isTriangulatedClosed₃ _ hs.singleTriangle_distinguished
    (P.prop_of_iso ((singleFunctor _ 0).mapIso hI.dualTensorIdealIso.symm) h₀)
    (P.prop_of_iso ((singleFunctor _ 0).mapIso (ρ_ L.obj).symm) h₁)

/-- The pushforward of the normal line of an effective Cartier divisor is perfect
on the ambient scheme by the two-term Cartier resolution. -/
theorem IsEffectiveCartier.isPerfect_normalPushforward :
    isPerfect X ((singleFunctor _ 0).obj hI.normalPushforward) :=
  hI.prop_normalPushforward
    (isPerfect_singleFunctor_obj
      (X.isInvertible_le_isFiniteLocallyFree _ (SheafOfModules.isInvertible_unit _)) 0)
    (isPerfect_singleFunctor_obj
      (X.isInvertible_le_isFiniteLocallyFree _ hI.toInvertibleSheaf.dual.property) 0)

/-- If a line bundle restricts trivially to the divisor, its positive twist is an
extension of the pushed-forward normal line by the original line bundle. -/
theorem IsEffectiveCartier.prop_positiveTwist_of_normalPushforward
    {P : ObjectProperty (DerivedCategory X.Modules)}
    [P.IsTriangulatedClosed₂] [P.IsClosedUnderIsomorphisms]
    (M : InvertibleSheaf X)
    (htr : LineBundleClass.pullback I.subschemeι (LineBundleClass.mk M) = 1)
    (hM : P ((singleFunctor _ 0).obj M.obj))
    (hN : P ((singleFunctor _ 0).obj hI.normalPushforward)) :
    P ((singleFunctor _ 0).obj (M.obj ⊗ hI.toInvertibleSheaf.dual.obj)) := by
  have : PreservesLimits (tensorLeft M.obj) :=
    SheafOfModules.preservesLimits_tensorLeft_of_isLocallyFree M.obj
  obtain ⟨e⟩ := I.nonempty_iso_tensor_pushforwardSubscheme_of_pullback_eq_one M htr
  let L := hI.toInvertibleSheaf.dual
  let a := ((β_ M.obj L.obj) ▷ᵢ I.pushforwardSubscheme) ≪≫
    (α_ L.obj M.obj I.pushforwardSubscheme) ≪≫ (tensorLeft L.obj).mapIso e
  have hs := hI.shortExact_toPositiveTwist M.obj
  refine P.ext_of_isTriangulatedClosed₂ _ hs.singleTriangle_distinguished hM ?_
  rw [hI.normalPushforward_def] at hN
  exact P.prop_of_iso ((singleFunctor _ 0).mapIso a.symm) hN

end AlgebraicGeometry.Scheme.IdealSheafData
