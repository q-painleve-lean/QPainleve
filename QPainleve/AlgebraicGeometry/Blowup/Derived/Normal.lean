/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Derived.Generation
public import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Normal.Derived
import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Single

/-! # Replacing positive twists by the pushed-forward normal line -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated CategoryTheory.MonoidalCategory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData) [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{u} I.blowup.Modules] [CompactSpace X] [QuasiSeparatedSpace X]
    {ι : Type*} [Nonempty ι] [_root_.Small.{u} ι]

local notation "π" => (Scheme.IdealSheafData.blowupToBase I)
local notation "hE" => (Scheme.IdealSheafData.isEffectiveCartier_comap_blowupToBase I)
local notation "S" => (singleFunctor (Scheme.Modules (Scheme.IdealSheafData.blowup I)) 0)
local notation "M[" L "]" => ObjectProperty.FullSubcategory.obj
  (Functor.obj (InvertibleSheaf.pullback π) L)

/-- If the base has a small generating family of line bundles trivial on the centre,
their pullbacks and the pushed-forward normal line of the exceptional divisor generate
all perfect complexes of the blowup. No trivializations are part of the data. -/
theorem isPerfect_le_of_pullback_of_normalPushforward
    (hI : ∀ x ∈ I.support, ∃ U : X.affineOpens, x ∈ U.val ∧
      ∃ a b : Γ(X, U), Ideal.span {a, b} = I.ideal U)
    (B : ι → InvertibleSheaf X)
    (hB : (ofObj fun i ↦ (singleFunctor _ 0).obj (B i).obj).triangEnvelope = isPerfect X)
    (ht : ∀ i, LineBundleClass.pullback I.subschemeι (LineBundleClass.mk (B i)) = 1)
    {P : ObjectProperty (DerivedCategory I.blowup.Modules)}
    [P.IsTriangulated] [P.IsStableUnderRetracts]
    (hp : ∀ i, P ((S).obj (M[B i])))
    (he : P ((S).obj (hE).normalPushforward)) :
    isPerfect I.blowup ≤ P := by
  rw [← I.triangEnvelope_derivedPullback_blowupToBase_twist_eq_isPerfect hI _ hB,
    triangEnvelope_le_iff, ofObj_le_iff]
  let L := (hE).toInvertibleSheaf.dual
  let e (i : ι) := ((π).nonempty_iso_derivedPullback_singleFunctor_invertibleSheaf (B i) 0).some
  rintro (i | i)
  · exact P.prop_of_iso (e i).symm (hp i)
  · let N := (InvertibleSheaf.pullback π).obj (B i)
    have hN : LineBundleClass.pullback (I.comap π).subschemeι (LineBundleClass.mk N) = 1 := by
      rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp,
        ← subschemeMap_subschemeι (I.comap π) I π (I.le_map_comap π),
        ← LineBundleClass.pullback_comp, ht i, LineBundleClass.pullback_one]
    let t := (derivedTensorRight L).mapIso (e i) ≪≫
      ((tensorRight L.obj).mapDerivedCategorySingleFunctor 0).app N.obj
    exact P.prop_of_iso t.symm ((hE).prop_positiveTwist_of_normalPushforward N hN (hp i) he)

end AlgebraicGeometry.Scheme.IdealSheafData
