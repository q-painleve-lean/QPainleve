/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.Restriction
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic

import QPainleve.AlgebraicGeometry.Cohomology.CartierPairing
import TauCeti.AlgebraicGeometry.IdealSheaf.GenericPoint
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic

/-!
# Evaluation on closed subschemes

The restriction of a globally generated line bundle to a rational point is onto on
sections. Here both the source and the point are closed subschemes of the same ambient
scheme. The restriction map is the one used for Mayer–Vietoris gluing.

The same comparison proves global generation on a union glued at a rational point.
We do not need global generation on the ambient scheme. The comparison
with pullback carries nonvanishing sections across the inclusion.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Function Module
open CategoryTheory.Limits MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

variable {X : Scheme.{u}} (k : Type u) [Field k] [X.Over (Spec (.of k))]
  (L : InvertibleSheaf X) {I J P : X.IdealSheafData}

local notation "S" => Spec (CommRingCat.of k)

/-- A line bundle restricted to a rational point has a one-dimensional space of sections. -/
theorem finrank_cohomology_zero_tensor_pushforwardSubscheme_of_isIso
    (P : X.IdealSheafData) [IsIso (P.subscheme ↘ S)] :
    finrank k (Cohomology (L.obj ⊗ P.pushforwardSubscheme) 0) = 1 := by
  let f := inv (P.subscheme ↘ S)
  have : f.IsOver S := ⟨by simp [f, specOverSpec_over]⟩
  let M := (InvertibleSheaf.pullback f).obj ((InvertibleSheaf.pullback P.subschemeι).obj L)
  let e' := (P.cohomologyTensorRestrictionEquiv k L 0).trans
    (f.cohomologyPullbackBaseLinearEquivOfIsIso k _ 0).symm
  have he : (Scheme.Modules.pullback f).obj
      ((Scheme.Modules.pullback P.subschemeι).obj L.obj) = M.obj := by
    simp only [M, InvertibleSheaf.pullback_obj_obj]
  rw [e'.finrank_eq, he, finrank_cohomology_zero_eq_finrank_globalSections]
  exact M.obj.globalSectionsModuleSpecΓLinearEquiv.finrank_eq.trans
    (Module.Invertible.finrank_eq_one k _)

variable {k L}

/-- A single global section nonvanishing at the rational point suffices for surjectivity. -/
theorem surjective_tensorRestrictionMap_of_exists_nonvanishing
    (h : I ≤ P) [IsIso (P.subscheme ↘ S)]
    (hL : ∃ (y : P.subscheme) (s : Γ(((InvertibleSheaf.pullback I.subschemeι).obj L).obj, ⊤)),
      inclusion h y ∈ ((InvertibleSheaf.pullback I.subschemeι).obj L).obj.nonvanishingLocus s) :
    Function.Surjective (tensorRestrictionMap k L.obj h) := by
  have hd := finrank_cohomology_zero_tensor_pushforwardSubscheme_of_isIso k L P
  apply surjective_of_ne_zero_of_finrank_eq_one hd
  intro he
  obtain ⟨y, s, hs⟩ := hL
  obtain ⟨x, hx⟩ := (bijective_tensorRestrictionSection I
    ((InvertibleSheaf.toFiniteLocallyFree X).obj L)).surjective s
  have ht := tensorRestrictionSection_map h L.obj x
  have heval : tensorRestrictionMap k L.obj h x =
      (cohomologyFunctor X 0).map (L.obj ◁ pushforwardSubschemeMap h) x := by
    rw [tensorRestrictionMap_def, cohomologyMapBaseLinear_apply]
    rfl
  rw [← heval] at ht
  change tensorRestrictionSection L.obj I x = _ at hx
  rw [hx, he, LinearMap.zero_apply, tensorRestrictionSection_zero, map_zero] at ht
  change y ∈ (inclusion h) ⁻¹ᵁ ((Modules.pullback I.subschemeι).obj L.obj).nonvanishingLocus s at hs
  erw [← Scheme.Hom.nonvanishingLocus_pullbackSectionsLE_top, ← ht,
    nonvanishingLocus_zero] at hs
  exact hs

/-- Restriction to a rational closed point is surjective when the line bundle is globally
generated on the source subscheme. The ambient scheme need not be proper or reduced. -/
theorem surjective_tensorRestrictionMap_of_isGloballyGenerated
    (h : I ≤ P) [IsIso (P.subscheme ↘ S)]
    (hL : ((InvertibleSheaf.pullback I.subschemeι).obj L).IsGloballyGenerated) :
    Function.Surjective (tensorRestrictionMap k L.obj h) := by
  have : IsIntegral P.subscheme := IsIntegral.of_isIso (inv (P.subscheme ↘ S))
  exact surjective_tensorRestrictionMap_of_exists_nonvanishing h
    ⟨genericPoint P.subscheme, InvertibleSheaf.isGloballyGenerated_iff.mp hL _⟩

section

variable {R : Type u} [CommRing R] [X.Over (Spec (.of R))]

private theorem exists_nonvanishing_of_surjective_tensorRestrictionMap
    (h : I ≤ J) (hs : Function.Surjective (tensorRestrictionMap R L.obj h))
    (hJ : ((InvertibleSheaf.pullback J.subschemeι).obj L).IsGloballyGenerated)
    (x : I.subscheme) (hx : I.subschemeι x ∈ J.support) :
    ∃ s, x ∈ ((InvertibleSheaf.pullback I.subschemeι).obj L).obj.nonvanishingLocus
      (U := ⊤) s := by
  let N := (InvertibleSheaf.pullback I.subschemeι).obj L
  have hp := (surjective_tensorRestrictionMap_iff_pullbackSectionsLE h R
    ((InvertibleSheaf.toFiniteLocallyFree X).obj L)).mp hs
  have hg : ((InvertibleSheaf.pullback (inclusion h)).obj N).IsGloballyGenerated :=
    (InvertibleSheaf.isGloballyGenerated_iff_of_iso
      ((ObjectProperty.ι _).mapIso
        ((InvertibleSheaf.pullbackCompIsoOfEq (inclusion_subschemeι h)).app L))).mpr hJ
  obtain ⟨y, hy⟩ := J.range_subschemeι.ge hx
  have he : inclusion h y = x := I.subschemeι.injective (by
    rw [← Scheme.Hom.comp_apply, inclusion_subschemeι, hy])
  rw [← he]
  obtain ⟨t, ht⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hg y
  obtain ⟨s, hs⟩ :=
    (inclusion h).exists_preimage_nonvanishingLocus_eq_of_surjective_pullbackSectionsLE
      N hp t
  exact ⟨s, show y ∈ (inclusion h) ⁻¹ᵁ N.obj.nonvanishingLocus s from hs.symm ▸ ht⟩

/-- Sections generating both pieces also generate the union if each piece
can extend every section on the intersection. -/
theorem isGloballyGenerated_pullback_inf_of_surjective
    (hI : ((InvertibleSheaf.pullback I.subschemeι).obj L).IsGloballyGenerated)
    (hJ : ((InvertibleSheaf.pullback J.subschemeι).obj L).IsGloballyGenerated)
    (hi : Function.Surjective (tensorRestrictionMap R L.obj (le_sup_left : I ≤ I ⊔ J)))
    (hj : Function.Surjective (tensorRestrictionMap R L.obj (le_sup_right : J ≤ I ⊔ J))) :
    ((InvertibleSheaf.pullback (I ⊓ J).subschemeι).obj L).IsGloballyGenerated := by
  have : PreservesLimits (tensorLeft L.obj) :=
    SheafOfModules.preservesLimits_tensorLeft_of_isLocallyFree L.obj
  apply InvertibleSheaf.isGloballyGenerated_iff.mpr
  intro x
  have hx : (I ⊓ J).subschemeι x ∈ (I ⊓ J).support :=
    (I ⊓ J).range_subschemeι.le ⟨x, rfl⟩
  rw [support_inf] at hx
  rcases hx with hx | hx
  · exact exists_nonvanishing_of_surjective_tensorRestrictionMap inf_le_left
      (surjective_tensorRestrictionMap_inf_le_left hj) hI x hx
  · exact exists_nonvanishing_of_surjective_tensorRestrictionMap inf_le_right
      (surjective_tensorRestrictionMap_inf_le_right hi) hJ x hx

end

/-- Global generation on both pieces implies global generation on the union when the
scheme-theoretic intersection is a rational point. -/
theorem isGloballyGenerated_pullback_inf_of_isIso [IsIso ((I ⊔ J).subscheme ↘ S)]
    (hI : ((InvertibleSheaf.pullback I.subschemeι).obj L).IsGloballyGenerated)
    (hJ : ((InvertibleSheaf.pullback J.subschemeι).obj L).IsGloballyGenerated) :
    ((InvertibleSheaf.pullback (I ⊓ J).subschemeι).obj L).IsGloballyGenerated :=
  isGloballyGenerated_pullback_inf_of_surjective hI hJ
    (surjective_tensorRestrictionMap_of_isGloballyGenerated (k := k) le_sup_left hI)
    (surjective_tensorRestrictionMap_of_isGloballyGenerated (k := k) le_sup_right hJ)

/-- Evaluation has rank one on the support and zero elsewhere, assuming a section
nonvanishing at the point only when it lies on the subscheme. -/
theorem finrank_range_tensorRestrictionMap_sup_of_exists_nonvanishing
    (P : X.IdealSheafData) [IsIso (P.subscheme ↘ S)] [Decidable (I ≤ P)]
    (hI : ∀ h : I ≤ P, ∃ (y : P.subscheme)
      (s : Γ(((InvertibleSheaf.pullback I.subschemeι).obj L).obj, ⊤)),
      inclusion h y ∈ ((InvertibleSheaf.pullback I.subschemeι).obj L).obj.nonvanishingLocus s) :
    finrank k (LinearMap.range (tensorRestrictionMap k L.obj (le_sup_left : I ≤ I ⊔ P))) =
      if I ≤ P then 1 else 0 := by
  split
  next h =>
    suffices ∀ (J : X.IdealSheafData) (hj : I ≤ J), J = P →
        finrank k (LinearMap.range (tensorRestrictionMap k L.obj hj)) = 1 from
      this _ le_sup_left (sup_eq_right.mpr h)
    intro J hj he
    subst J
    rw [LinearMap.range_eq_top.mpr
      (surjective_tensorRestrictionMap_of_exists_nonvanishing (k := k) (L := L) h (hI h)),
      finrank_top]
    exact finrank_cohomology_zero_tensor_pushforwardSubscheme_of_isIso k L P
  next h =>
    have : IsIntegral P.subscheme := IsIntegral.of_isIso (inv (P.subscheme ↘ S))
    have : Subsingleton P.subscheme := (P.subscheme ↘ S).homeomorph.injective.subsingleton
    have : IsEmpty (I ⊔ P).subscheme := by
      refine ⟨fun x ↦ h ?_⟩
      rw [le_iff_subschemeι_genericPoint_mem_support]
      have hx : (I ⊔ P).subschemeι x ∈ (I ⊔ P).support :=
        (I ⊔ P).range_subschemeι.le ⟨x, rfl⟩
      obtain ⟨p, hp⟩ := P.range_subschemeι.ge (support_antitone le_sup_right hx)
      rw [Subsingleton.elim (genericPoint P.subscheme) p, hp]
      exact support_antitone le_sup_left hx
    have he := (I ⊔ P).cohomologyTensorRestrictionEquiv k L 0
    have := he.toEquiv.subsingleton_congr.mpr (subsingleton_cohomology_of_isEmpty _ _)
    exact finrank_zero_of_subsingleton

/-- The restriction to the intersection with a rational point has rank one on the support
and rank zero off it. In particular a node in a union contributes just one value. -/
theorem finrank_range_tensorRestrictionMap_sup_of_isGloballyGenerated
    (hI : ((InvertibleSheaf.pullback I.subschemeι).obj L).IsGloballyGenerated)
    (P : X.IdealSheafData) [IsIso (P.subscheme ↘ S)] [Decidable (I ≤ P)] :
    finrank k (LinearMap.range (tensorRestrictionMap k L.obj (le_sup_left : I ≤ I ⊔ P))) =
      if I ≤ P then 1 else 0 := by
  have : IsIntegral P.subscheme := IsIntegral.of_isIso (inv (P.subscheme ↘ S))
  exact finrank_range_tensorRestrictionMap_sup_of_exists_nonvanishing P fun _ ↦
    ⟨genericPoint P.subscheme, InvertibleSheaf.isGloballyGenerated_iff.mp hI _⟩

end

end AlgebraicGeometry.Scheme.IdealSheafData
