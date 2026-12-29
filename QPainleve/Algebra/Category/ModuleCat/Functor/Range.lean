/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Functor.Limits

/-! # Detecting the range of an inclusion by an additive rank -/

public section

open CategoryTheory Limits LinearMap Function

universe u

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] {R : Type*} [Ring R]
    (W : C ⥤ ModuleCat.{u} R) [W.PreservesMonomorphisms] {Z Y U : C}

/-- A factorization of two inclusions with identical range induces an
isomorphism on the common module. -/
theorem bijective_map_of_fac_of_range_eq {j : Z ⟶ Y} {g : U ⟶ Y} [Mono j] [Mono g]
    {f : Z ⟶ U} (h : f ≫ g = j)
    (he : range (W.map j).hom = range (W.map g).hom) :
    Bijective (W.map f).hom := by
  have := mono_of_mono_fac h
  refine ⟨(ModuleCat.mono_iff_injective _).mp inferInstance, range_eq_top.mp ?_⟩
  apply Submodule.map_injective_of_injective
    (show Injective (W.map g).hom from (ModuleCat.mono_iff_injective _).mp inferInstance)
  rw [Submodule.map_top, ← range_comp, ← ModuleCat.hom_comp, ← W.map_comp, h, he]

/-- If rank is positive exactly on objects with nonzero image, the rank of
a subobject is strictly intermediate precisely when its image is nonzero
and proper. Only additivity at this inclusion is needed. -/
theorem rank_pos_and_lt_iff_range_ne_bot_and_ne_top [HasZeroMorphisms C]
    [W.PreservesZeroMorphisms] (j : Z ⟶ Y) [Mono j] [HasCokernel j]
    [PreservesColimit (parallelPair j 0) W] {r : C → ℤ}
    (hpos : ∀ X, 0 < r X ↔ ¬IsZero (W.obj X))
    (hadd : r Y = r Z + r (cokernel j)) :
    0 < r Z ∧ r Z < r Y ↔ range (W.map j).hom ≠ ⊥ ∧ range (W.map j).hom ≠ ⊤ := by
  have he := LinearEquiv.ofInjective (W.map j).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)
  rw [hadd, lt_add_iff_pos_right, hpos, hpos, ModuleCat.isZero_iff_subsingleton,
    ModuleCat.isZero_iff_subsingleton, he.toEquiv.subsingleton_congr,
    (W.cokernelLinearEquiv j).toEquiv.subsingleton_congr,
    Submodule.Quotient.subsingleton_iff, Submodule.subsingleton_iff_eq_bot]

end CategoryTheory.Functor
