/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
public import QPainleve.CategoryTheory.Sites.Descent.Discrete.Comparison
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj
public import TauCeti.CategoryTheory.Sites.Descent.Yoneda

/-!
# Pulling a fully faithful family back to a test object

The local-image sieve records exactly which maps into the test object lift.
Its presheaf of arrows represents the entire 2-fibre product over the test,
including morphisms of lifts.
-/

public section

open CategoryTheory Bicategory Opposite TauCeti.Stack
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C]
    {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}} (η : F ⟶ G)
    {U : C} (x : G.obj (.mk (op U)))

/-- The first projection from the pullback along a test family has
precisely its lifting sieve as essential image. -/
@[simp] theorem mem_essImage_fst_yonedaPullbackObj_iff {T : C} (f : T ⟶ U) :
    f ∈ (twoFiberProduct.fst (yonedaPullbackObj G U x) η).essImage.obj (op T) ↔
      η.localImageSieve x f := by
  rw [mem_essImage_twoFiberProduct_fst_iff, yonedaPullbackObj_app,
    yonedaPullbackApp_toFunctor_obj, Equiv.apply_symm_apply, η.mem_localImageSieve_iff]
  rfl

variable [∀ i, (η.app i).toFunctor.Full] [∀ i, (η.app i).toFunctor.Faithful]

/-- A subpresheaf of the test object presents the 2-fibre product over
that test precisely when its arrows form the lifting sieve. -/
theorem localImageSieve_eq_sieveOfSubfunctor_iff {P : Cᵒᵖ ⥤ Type v}
    (i : P ⟶ yoneda.obj U) [Mono i] :
    η.localImageSieve x = Sieve.sieveOfSubfunctor i ↔
      ∃ e : Bicategory.Equivalence (ofPresheaf.{w} P)
        (twoFiberProduct (yonedaPullbackObj G U x) η),
        e.hom ≫ twoFiberProduct.fst (yonedaPullbackObj G U x) η = ofPresheafMap i := by
  have : ∀ T, ((ofPresheafMap.{w} i).app T).toFunctor.Full := fun T ↦
    (full_ofPresheafMap_app_iff i T).mpr ((mono_iff_injective _).mp inferInstance)
  rw [← essImage_eq_iff_exists_equivalence, essImage_ofPresheafMap]
  constructor
  · intro h
    ext T f
    rw [mem_essImage_fst_yonedaPullbackObj_iff, h]
    rfl
  · intro h
    ext T f
    rw [← mem_essImage_fst_yonedaPullbackObj_iff, ← h]
    rfl

/-- Base change to a representable gives the discrete pseudofunctor
of the lifting sieve, with its projection to the representable. -/
theorem exists_equivalence_localImageSieve :
    ∃ e : Bicategory.Equivalence (ofPresheaf.{w} (η.localImageSieve x).functor)
      (twoFiberProduct (yonedaPullbackObj G U x) η),
      e.hom ≫ twoFiberProduct.fst (yonedaPullbackObj G U x) η =
        ofPresheafMap (η.localImageSieve x).functorInclusion :=
  (η.localImageSieve_eq_sieveOfSubfunctor_iff x _).mp
    (η.localImageSieve x).sieveOfSubfunctor_functorInclusion.symm

/-- A monomorphism represents the base change if and only if it generates
the lifting sieve. The equivalence is over the original test object. -/
theorem localImageSieve_eq_generateSingleton_iff {V : C} (i : V ⟶ U) [Mono i] :
    η.localImageSieve x = Sieve.generateSingleton i ↔
      ∃ e : Bicategory.Equivalence (ofPresheaf.{w} (yoneda.obj V))
        (twoFiberProduct (yonedaPullbackObj G U x) η),
        e.hom ≫ twoFiberProduct.fst (yonedaPullbackObj G U x) η =
          ofPresheafMap (yoneda.map i) :=
  η.localImageSieve_eq_sieveOfSubfunctor_iff x (yoneda.map i)

end CategoryTheory.Pseudofunctor.StrongTrans
