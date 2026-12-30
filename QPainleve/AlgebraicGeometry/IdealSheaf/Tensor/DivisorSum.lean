/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.LineBundle
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.IdealSheaf.MulSequence

/-! # Twisting a restricted line by an ordered sum of Cartier divisors -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open CategoryTheory.MonoidalCategory CategoryTheory.ObjectProperty
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules Scheme.Modules Scheme.IdealSheafData
open LineBundleClass

universe u v

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

variable [HasDerivedCategory.{v} X.Modules]
local notation "F" => (singleFunctor X.Modules (0 : ℤ))

/-- Twisting on one Cartier divisor by a second divisor preserves membership
when both outer terms of the two product sequences on the second divisor
belong to the class. -/
theorem prop_single_tensor_pushforwardSubscheme_iff_tensor_ideal
    {P : ObjectProperty (DerivedCategory X.Modules)}
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₁]
    [P.IsTriangulatedClosed₂] [P.IsTriangulatedClosed₃]
    {J : X.IdealSheafData} (hJ : J.IsEffectiveCartier) (L : InvertibleSheaf X)
    (h₁ : P ((F).obj (L.obj ⊗ (I.sheaf ⊗ J.pushforwardSubscheme))))
    (h₃ : P ((F).obj (L.obj ⊗ J.pushforwardSubscheme))) :
    P ((F).obj (L.obj ⊗ I.pushforwardSubscheme)) ↔
      P ((F).obj ((L.tensorProduct hJ.toInvertibleSheaf).obj ⊗ I.pushforwardSubscheme)) := by
  have t := ((shortExact_mulSequence I J).map_of_exact
    (tensorLeft L.obj)).singleTriangle_distinguished
  have u := ((shortExact_mulSequence J I).map_of_exact
    (tensorLeft L.obj)).singleTriangle_distinguished
  have e := (F).mapIso ((L.tensorProductObjIso hJ.toInvertibleSheaf ▷ᵢ I.pushforwardSubscheme)
    ≪≫ (α_ _ _ _))
  rw [P.prop_iff_of_iso e, hJ.toInvertibleSheaf_obj]
  refine Iff.trans (b := P ((F).obj (L.obj ⊗ (J * I).pushforwardSubscheme)))
    ⟨P.ext_of_isTriangulatedClosed₂ _ u h₁, P.ext_of_isTriangulatedClosed₃ _ u h₁⟩ ?_
  rw [mul_comm]
  exact ⟨fun h ↦ P.ext_of_isTriangulatedClosed₁ _ t h h₃,
    fun h ↦ P.ext_of_isTriangulatedClosed₂ _ t h h₃⟩

/-- Membership of a restricted line in a triangulated class is unchanged by
adding divisors whose normal sheaves belong to the class, provided the initial
line and divisor and every earlier divisor restrict trivially to the later ones. -/
theorem prop_single_tensor_pushforwardSubscheme_iff_of_prod
    {P : ObjectProperty (DerivedCategory X.Modules)}
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₁]
    [P.IsTriangulatedClosed₂] [P.IsTriangulatedClosed₃]
    {ι : Type*} [LinearOrder ι] (J : ι → X.IdealSheafData) (hJ : ∀ i, (J i).IsEffectiveCartier)
    (s : Finset ι) (hI : I.IsEffectiveCartier)
    (ht : ∀ i ∈ s, ∀ j ∈ s, i < j →
      LineBundleClass.pullback (J j).subschemeι (LineBundleClass.mk (hJ i).toInvertibleSheaf) = 1)
    (hi : ∀ j ∈ s, LineBundleClass.pullback (J j).subschemeι
      (LineBundleClass.mk hI.toInvertibleSheaf) = 1)
    (hg : ∀ j ∈ s, P ((F).obj ((hJ j).toInvertibleSheaf.dual.obj ⊗
      (J j).pushforwardSubscheme)))
    (A : InvertibleSheaf X)
    (ha : ∀ j ∈ s, LineBundleClass.pullback (J j).subschemeι (LineBundleClass.mk A) = 1)
    (L : InvertibleSheaf X)
    (hL : LineBundleClass.mk L =
      LineBundleClass.mk A * ∏ j ∈ s, (LineBundleClass.mk (hJ j).toInvertibleSheaf)⁻¹) :
    P ((F).obj (L.obj ⊗ I.pushforwardSubscheme)) ↔
      P ((F).obj (A.obj ⊗ I.pushforwardSubscheme)) := by
  induction s using Finset.induction_on_max generalizing L with
  | empty =>
    rw [Finset.prod_empty, mul_one, mk_eq_mk_iff] at hL
    obtain ⟨e⟩ := hL
    exact P.prop_iff_of_iso ((F).mapIso (e ▷ᵢ _))
  | insert j s hj ih =>
    have hn : j ∉ s := fun h ↦ (hj j h).false
    have hm (i) (hi : i ∈ s) : i ∈ insert j s := Finset.mem_insert_of_mem hi
    have hmem := Finset.mem_insert_self j s
    rw [Finset.prod_insert hn, mul_comm _ (∏ x ∈ s, _), ← mul_assoc] at hL
    have he : P ((F).obj (L.obj ⊗ (J j).pushforwardSubscheme)) := by
      refine P.prop_of_iso ((F).mapIso (Classical.choice
        ((J j).nonempty_iso_tensor_pushforwardSubscheme_of_pullback_eq
          (hJ j).toInvertibleSheaf.dual L ?_))) (hg j hmem)
      rw [← inv_mk, hL, ← pullbackHom_apply, ← pullbackHom_apply, map_mul, map_mul,
        map_prod, pullbackHom_apply _ (LineBundleClass.mk A), ha j hmem, one_mul]
      rw [Finset.prod_eq_one (fun i hi ↦ ?_), one_mul]
      rw [map_inv, pullbackHom_apply, ht i (hm i hi) j hmem (hj i hi), inv_one]
    obtain ⟨e⟩ := (J j).nonempty_iso_tensor_pushforwardSubscheme_of_pullback_eq_one
      hI.toInvertibleSheaf (hi j hmem)
    rw [hI.toInvertibleSheaf_obj] at e
    have h₁ : P ((F).obj (L.obj ⊗ (I.sheaf ⊗ (J j).pushforwardSubscheme))) :=
      P.prop_of_iso ((F).mapIso (L.obj ◁ᵢ e.symm)) he
    exact (I.prop_single_tensor_pushforwardSubscheme_iff_tensor_ideal (hJ j) L h₁ he).trans
      (ih (fun i hi k hk ↦ ht i (hm i hi) k (hm k hk)) (fun k hk ↦ hi k (hm k hk))
        (fun i hi ↦ hg i (hm i hi)) (fun i hi ↦ ha i (hm i hi)) _
        (by rw [mk_tensorProduct, hL, mul_assoc, inv_mul_cancel, mul_one]))

end AlgebraicGeometry.Scheme.IdealSheafData
