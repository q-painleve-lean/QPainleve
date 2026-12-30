/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic
import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.Basic
import TauCeti.AlgebraicGeometry.Modules.Derived.KFlat
import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.KFlat

/-! # Preservation of perfect complexes under arbitrary derived pullback -/

public section

open CategoryTheory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Termwise pullback of a K-flat perfect complex is perfect. On the inverse
image of each trivializing open, pull back its strictly perfect model. -/
theorem isPerfectComplex_map_pullback {K : CochainComplex Y.Modules ℤ} [K.IsKFlat]
    (hK : isPerfectComplex Y K) :
    isPerfectComplex X (((pullback f).mapHomologicalComplex (.up ℤ)).obj K) := by
  rw [isPerfectComplex_iff]
  intro x
  obtain ⟨U, hx, P, hP, g, hg⟩ := (isPerfectComplex_iff K).mp hK (f x)
  have := hP.isKFlat
  let e : Scheme.Modules.restrictFunctor U.ι ⋙ pullback (f ∣_ U) ≅
      pullback f ⋙ Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι :=
    Functor.isoWhiskerRight (restrictFunctorIsoPullback U.ι) _ ≪≫
      pullbackCompIsoOfCommSq (CommSq.mk (morphismRestrict_ι f U)) ≪≫
      Functor.isoWhiskerLeft _ (restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).symm
  exact ⟨f ⁻¹ᵁ U, hx, _, hP.map_pullback (f ∣_ U),
    ((pullback (f ∣_ U)).mapHomologicalComplex _).map g ≫
      (Functor.mapHomologicalComplexCompIso e _).hom.app K, inferInstance⟩

/-- Derived pullback along any morphism of schemes preserves perfect complexes. -/
theorem isPerfect_le_inverseImage_derivedPullback [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} Y.Modules] :
    isPerfect Y ≤ (isPerfect X).inverseImage f.derivedPullback := by
  intro K hK
  obtain ⟨P, _, ⟨e⟩⟩ := K.exists_isKFlat_Q_obj_iso
  have hp := (isPerfect_Q_obj_iff P).mp ((isPerfect Y).prop_of_iso e.symm hK)
  exact (isPerfect X).prop_of_iso
    ((asIso (f.derivedPullbackCounit.app P)).symm ≪≫ f.derivedPullback.mapIso e)
    ((isPerfect_Q_obj_iff _).mpr (f.isPerfectComplex_map_pullback hp))

end AlgebraicGeometry.Scheme.Hom
