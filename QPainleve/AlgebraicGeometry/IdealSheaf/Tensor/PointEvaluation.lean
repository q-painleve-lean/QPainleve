/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.CartierPairing
public import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.MayerVietoris
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic

import TauCeti.AlgebraicGeometry.Cohomology.Spec
import TauCeti.AlgebraicGeometry.IdealSheaf.GenericPoint
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Modules.Stalk.Pushforward

/-!
# Evaluation on closed subschemes

The restriction of a globally generated line bundle to a rational point is onto on
sections. Here both the source and the point are closed subschemes of the same ambient
scheme. The restriction map is the one used for Mayer–Vietoris gluing.

The same comparison proves global generation on a union glued at a rational point.
We do not need global generation on the ambient scheme. Fullness of pushforward
along closed immersions allows us to detect a nonzero morphism on the source subscheme.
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
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp
    (Subsingleton.elim (LineBundleClass.mk M) (LineBundleClass.mk (InvertibleSheaf.trivial S)))
  let e' := (P.cohomologyTensorRestrictionEquiv k L 0).trans
    (f.cohomologyPullbackBaseLinearEquivOfIsIso k _ 0).symm
  have he : (Scheme.Modules.pullback f).obj
      ((Scheme.Modules.pullback P.subschemeι).obj L.obj) = M.obj := by
    simp only [M, InvertibleSheaf.pullback_obj_obj]
  let g := (e'.trans (cohomologyBaseLinearEquivOfIso k (eqToIso he ≪≫ e) 0)).trans
    (cohomologyZeroTrivialSpecLinearEquiv k (.of k))
  exact g.finrank_eq.trans (Module.finrank_self k)

variable {k L}

omit [X.Over S] in
private theorem eq_zero_of_pushforward_top {Y : Scheme.{u}} (i : Y ⟶ X) [IsClosedImmersion i]
    {M : InvertibleSheaf Y} (hM : M.IsGloballyGenerated) {N : Y.Modules}
    (f : (pushforward i).obj M.obj ⟶ (pushforward i).obj N)
    (hf : ∀ s, f.app ⊤ s = 0) : f = 0 := by
  let g := (pushforward i).preimage f
  have hg : (pushforward i).map g = f := (pushforward i).map_preimage f
  rw [← hg] at hf ⊢
  have he : g = 0 := by
    apply hM.hom_ext
    intro s
    rw [Scheme.Modules.Hom.zero_app]
    simp only [pushforward_map_app, Scheme.Hom.preimage_top] at hf
    exact hf s
  rw [he, Functor.map_zero]

omit [X.Over S] in
private def restrictionIsoPushforward (I : X.IdealSheafData) (L : InvertibleSheaf X) :
    L.obj ⊗ I.pushforwardSubscheme ≅
      (pushforward I.subschemeι).obj ((InvertibleSheaf.pullback I.subschemeι).obj L).obj := by
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  have : IsIso (I.tensorPushforwardSubschemeHom L.obj) :=
    I.isIso_tensorPushforwardSubschemeHom E
  rw [InvertibleSheaf.pullback_obj_obj]
  exact asIso (I.tensorPushforwardSubschemeHom L.obj)

omit [X.Over S] in
private def restrictionIsoPushforwardInclusion (h : I ≤ J) (L : InvertibleSheaf X) :
    L.obj ⊗ J.pushforwardSubscheme ≅ (pushforward I.subschemeι).obj
      ((pushforward (inclusion h)).obj ((InvertibleSheaf.pullback J.subschemeι).obj L).obj) :=
  let N := (InvertibleSheaf.pullback J.subschemeι).obj L
  restrictionIsoPushforward J L ≪≫
    ((pushforwardCongr (inclusion_subschemeι h)).app N.obj).symm ≪≫
    ((pushforwardComp (inclusion h) I.subschemeι).app N.obj).symm

/-- Restriction to a rational closed point is surjective when the line bundle is globally
generated on the source subscheme. The ambient scheme need not be proper or reduced. -/
theorem surjective_tensorRestrictionMap_of_isGloballyGenerated
    (h : I ≤ P) [IsIso (P.subscheme ↘ S)]
    (hL : ((InvertibleSheaf.pullback I.subschemeι).obj L).IsGloballyGenerated) :
    Function.Surjective (tensorRestrictionMap k L.obj h) := by
  have hd := finrank_cohomology_zero_tensor_pushforwardSubscheme_of_isIso k L P
  apply surjective_of_ne_zero_of_finrank_eq_one hd
  intro he
  let f := (tensorLeft L.obj).map (pushforwardSubschemeMap h)
  have hf (s : Γ(L.obj ⊗ I.pushforwardSubscheme, ⊤)) : f.app ⊤ s = 0 := by
    obtain ⟨x, rfl⟩ := (cohomologyZeroEquiv _).surjective s
    have hz := cohomologyZeroEquiv_tensorRestrictionMap k L.obj h x
    rw [he, LinearMap.zero_apply, map_zero] at hz
    exact hz.symm
  let e := restrictionIsoPushforward I L
  let N := (InvertibleSheaf.pullback P.subschemeι).obj L
  let e' := restrictionIsoPushforwardInclusion h L
  have hg : e.inv ≫ f ≫ e'.hom = 0 := by
    apply eq_zero_of_pushforward_top I.subschemeι hL (N := (pushforward (inclusion h)).obj N.obj)
    intro s
    rw [Modules.Hom.comp_app, Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, hf, map_zero]
  have hzero : f = 0 := by
    apply (cancel_mono e'.hom).mp
    apply (cancel_epi e.inv).mp
    rw [hg, zero_comp, comp_zero]
  have hsub : Subsingleton (Cohomology (L.obj ⊗ P.pushforwardSubscheme) 0) :=
    subsingleton_cohomology_of_isZero (IsZero.of_epi_eq_zero f hzero) 0
  rw [Module.finrank_zero_of_subsingleton] at hd
  exact zero_ne_one hd

omit [X.Over S] in
private theorem exists_nonvanishing_of_surjective_app {Y : Scheme.{u}} (i : Y ⟶ X)
    {M : InvertibleSheaf X} {N : InvertibleSheaf Y} (hN : N.IsGloballyGenerated)
    (φ : M.obj ⟶ (pushforward i).obj N.obj) (hφ : Function.Surjective (φ.app ⊤)) (y : Y) :
    ∃ s : Γ(M.obj, ⊤), i y ∈ M.obj.nonvanishingLocus s := by
  obtain ⟨t, ht⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hN y
  obtain ⟨s, hs⟩ := hφ t
  refine ⟨s, ?_⟩
  let ψ := ((pullbackPushforwardAdjunction i).homEquiv M.obj N.obj).symm φ
  have he : ψ.app ⊤ (i.pullbackSectionsLE M.obj ⊤ ⊤ le_top s) = t := by
    have hu := pullbackPushforwardAdjunction_homEquiv_symm_app_pullbackSectionsLE i φ ⊤ ⊤ le_top s
    rw [hs] at hu
    simpa [ψ] using! hu
  change y ∈ i ⁻¹ᵁ M.obj.nonvanishingLocus s
  rw [← i.nonvanishingLocus_pullbackSectionsLE_top,
    mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _ (show y ∈ (⊤ : Y.Opens) from trivial)]
  rw [← he, mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _
    (show y ∈ (⊤ : Y.Opens) from trivial), ← Scheme.Hom.pullbackSectionsLE_naturality] at ht
  exact fun hz ↦ ht (by rw [hz, map_zero])

private theorem exists_nonvanishing_of_surjective_tensorRestrictionMap
    (h : I ≤ J) (hs : Function.Surjective (tensorRestrictionMap k L.obj h))
    (hJ : ((InvertibleSheaf.pullback J.subschemeι).obj L).IsGloballyGenerated)
    (x : I.subscheme) (hx : I.subschemeι x ∈ J.support) :
    ∃ s, x ∈ ((InvertibleSheaf.pullback I.subschemeι).obj L).obj.nonvanishingLocus
      (U := ⊤) s := by
  let f := (tensorLeft L.obj).map (pushforwardSubschemeMap h)
  have hf : Function.Surjective (f.app ⊤) := by
    intro t
    obtain ⟨y, rfl⟩ := (cohomologyZeroEquiv _).surjective t
    obtain ⟨z, hz⟩ := hs y
    exact ⟨cohomologyZeroEquiv _ z,
      (cohomologyZeroEquiv_tensorRestrictionMap k L.obj h z).symm.trans
        (congrArg (cohomologyZeroEquiv _) hz)⟩
  let e := restrictionIsoPushforward I L
  let N := (InvertibleSheaf.pullback J.subschemeι).obj L
  let e' := restrictionIsoPushforwardInclusion h L
  let g := (pushforward I.subschemeι).preimage
    (Y := (pushforward (inclusion h)).obj N.obj) (e.inv ≫ f ≫ e'.hom)
  have hg : Function.Surjective (((pushforward I.subschemeι).map g).app ⊤) := by
    unfold g
    rw [Functor.map_preimage]
    rw [Modules.Hom.comp_app, Modules.Hom.comp_app]
    exact ((ConcreteCategory.bijective_of_isIso (e'.hom.app ⊤)).2.comp hf).comp
      (ConcreteCategory.bijective_of_isIso (e.inv.app ⊤)).2
  rw [pushforward_map_app] at hg
  obtain ⟨y, hy⟩ := J.range_subschemeι.ge hx
  have he : inclusion h y = x := I.subschemeι.injective (by
    rw [← Scheme.Hom.comp_apply, inclusion_subschemeι, hy])
  rw [← he]
  exact exists_nonvanishing_of_surjective_app (inclusion h) hJ g hg y

/-- Global generation on both pieces implies global generation on the union when the
scheme-theoretic intersection is a rational point. -/
theorem isGloballyGenerated_pullback_inf_of_isIso [IsIso ((I ⊔ J).subscheme ↘ S)]
    (hI : ((InvertibleSheaf.pullback I.subschemeι).obj L).IsGloballyGenerated)
    (hJ : ((InvertibleSheaf.pullback J.subschemeι).obj L).IsGloballyGenerated) :
    ((InvertibleSheaf.pullback (I ⊓ J).subschemeι).obj L).IsGloballyGenerated := by
  have : PreservesLimits (tensorLeft L.obj) :=
    SheafOfModules.preservesLimits_tensorLeft_of_isLocallyFree L.obj
  apply InvertibleSheaf.isGloballyGenerated_iff.mpr
  intro x
  have hx : (I ⊓ J).subschemeι x ∈ (I ⊓ J).support :=
    (I ⊓ J).range_subschemeι.le ⟨x, rfl⟩
  rw [support_inf] at hx
  rcases hx with hx | hx
  · have hs := surjective_tensorRestrictionMap_of_isGloballyGenerated
      (k := k) (le_sup_right : J ≤ I ⊔ J) hJ
    exact exists_nonvanishing_of_surjective_tensorRestrictionMap inf_le_left
      (surjective_tensorRestrictionMap_inf_le_left hs) hI x hx
  · have hs := surjective_tensorRestrictionMap_of_isGloballyGenerated
      (k := k) (le_sup_left : I ≤ I ⊔ J) hI
    exact exists_nonvanishing_of_surjective_tensorRestrictionMap inf_le_right
      (surjective_tensorRestrictionMap_inf_le_right hs) hJ x hx

/-- The restriction to the intersection with a rational point has rank one on the support
and rank zero off it. In particular a node in a union contributes just one value. -/
theorem finrank_range_tensorRestrictionMap_sup_of_isGloballyGenerated
    (hI : ((InvertibleSheaf.pullback I.subschemeι).obj L).IsGloballyGenerated)
    (P : X.IdealSheafData) [IsIso (P.subscheme ↘ S)] [Decidable (I ≤ P)] :
    finrank k (LinearMap.range (tensorRestrictionMap k L.obj (le_sup_left : I ≤ I ⊔ P))) =
      if I ≤ P then 1 else 0 := by
  split
  next h =>
    have : IsIso ((I ⊔ P).subscheme ↘ S) := by rw [sup_eq_right.mpr h]; infer_instance
    rw [LinearMap.range_eq_top.mpr
      (surjective_tensorRestrictionMap_of_isGloballyGenerated (k := k) le_sup_left hI),
      finrank_top]
    exact finrank_cohomology_zero_tensor_pushforwardSubscheme_of_isIso k L _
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

end

end AlgebraicGeometry.Scheme.IdealSheafData
