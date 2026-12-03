/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

import Mathlib.AlgebraicGeometry.PullbackCarrier
import QPainleve.AlgebraicGeometry.Morphisms.Separated

/-!
# Isomorphism loci of scheme morphisms

For a separated second map, the centre of the composite is the union of the second
centre and the image of the first if the first map is dominant into a reduced scheme or
quasi-compact and scheme-theoretically dominant. Over its isomorphism locus, a morphism is injective, induces
isomorphisms on stalks, preserves codimension, and is quasi-finite. A regular source gives
regularity on the isomorphism locus. A dominant section over an open of the target of a
separated morphism with reduced source places that open in the isomorphism locus.
-/

public section

open CategoryTheory Limits TopologicalSpace
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y Z : Scheme.{u}}

/-- Precomposing with an isomorphism preserves the isomorphism locus. -/
theorem isoLocus_comp_of_isIso (f : X ⟶ Y) [IsIso f] (g : Y ⟶ Z) :
    (f ≫ g).isoLocus = g.isoLocus := by
  apply le_antisymm
  · apply g.le_isoLocus_iff.mpr
    have : IsIso (f ∣_ g ⁻¹ᵁ (f ≫ g).isoLocus ≫ g ∣_ (f ≫ g).isoLocus) :=
      morphismRestrict_comp f g _ ▸ (f ≫ g).le_isoLocus_iff.mp le_rfl
    exact IsIso.of_isIso_comp_left (f ∣_ g ⁻¹ᵁ (f ≫ g).isoLocus) _
  · apply (f ≫ g).le_isoLocus_iff.mpr
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' (inferInstance : IsIso (f ∣_ g ⁻¹ᵁ g.isoLocus))
      (g.le_isoLocus_iff.mp le_rfl)

/-- The non-isomorphism locus of a composite lies in the union of the second centre
and the image of the first centre. -/
theorem centre_comp_subset (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).centre ⊆ g.centre ∪ g '' f.centre := by
  apply Set.compl_subset_compl.mp
  rw [Set.compl_union, compl_centre, compl_centre]
  rintro z ⟨hz, hImage⟩
  let V := g.isoLocus
  let r := g ∣_ V
  have : IsIso r := g.le_isoLocus_iff.mp le_rfl
  let e := Scheme.homeoOfIso (asIso r)
  let W := (g ⁻¹ᵁ V).ι ⁻¹ᵁ f.isoLocus
  let U := V.ι ''ᵁ r ''ᵁ W
  have he (y : (g ⁻¹ᵁ V).toScheme) : V.ι (e y) = g ((g ⁻¹ᵁ V).ι y) :=
    morphismRestrict_base_coe g V y
  have hU : z ∈ U := by
    let a : V.toScheme := ⟨z, hz⟩
    let y := e.symm a
    have hy : V.ι (e y) = z := congrArg (V.ι ·) (e.apply_symm_apply a)
    refine ⟨e y, ⟨y, ?_, rfl⟩, hy⟩
    by_contra hn
    have hc : (g ⁻¹ᵁ V).ι y ∈ f.centre := by
      rw [centre_def]
      exact hn
    exact hImage ⟨(g ⁻¹ᵁ V).ι y, hc, (he y).symm.trans hy⟩
  have hV : g ⁻¹ᵁ U ≤ f.isoLocus := by
    rw [show g ⁻¹ᵁ U = (g ⁻¹ᵁ V).ι ''ᵁ r ⁻¹ᵁ r ''ᵁ W from
      (image_morphismRestrict_preimage g V (r ''ᵁ W)).symm,
      r.preimage_image_eq]
    exact (g ⁻¹ᵁ V).ι.image_preimage_le _
  have hUV : U ≤ V := by
    rintro _ ⟨a, _, rfl⟩
    exact a.property
  have hgIso : IsIso (g ∣_ U) := g.le_isoLocus_iff.mp hUV
  have hfIso : IsIso (f ∣_ (g ⁻¹ᵁ U)) := f.le_isoLocus_iff.mp hV
  refine (f ≫ g).mem_isoLocus_iff.mpr ⟨U, hU, ?_⟩
  exact (morphismRestrict_comp f g U).symm ▸ IsIso.comp_isIso' hfIso hgIso

private theorem centre_comp_of_isIso_morphismRestrict_right (f : X ⟶ Y) (g : Y ⟶ Z)
    (hright : ∀ U : Z.Opens, IsIso (f ∣_ (g ⁻¹ᵁ U) ≫ g ∣_ U) → IsIso (g ∣_ U)) :
    (f ≫ g).centre = g.centre ∪ g '' f.centre := by
  refine Set.Subset.antisymm (centre_comp_subset f g) (Set.compl_subset_compl.mp ?_)
  intro z hz
  simp only [Set.mem_compl_iff, Set.mem_union, not_or, centre_def g, not_not, SetLike.mem_coe]
  rw [compl_centre, SetLike.mem_coe] at hz
  let U := (f ≫ g).isoLocus
  have hU : IsIso ((f ≫ g) ∣_ U) := (f ≫ g).le_isoLocus_iff.mp le_rfl
  have hcomp : IsIso (f ∣_ (g ⁻¹ᵁ U) ≫ g ∣_ U) := morphismRestrict_comp f g U ▸ hU
  have hgIso : IsIso (g ∣_ U) := hright U hcomp
  have hfIso : IsIso (f ∣_ (g ⁻¹ᵁ U)) := IsIso.of_isIso_comp_right _ (g ∣_ U)
  refine ⟨g.le_isoLocus_iff.mpr hgIso hz, ?_⟩
  rintro ⟨y, hy, rfl⟩
  have hnot : y ∉ (f.isoLocus : Set Y) := by simpa only [centre_def, Set.mem_compl_iff] using hy
  exact hnot (f.le_isoLocus_iff.mpr hfIso (g.mem_preimage.mpr hz))

/-- For a dominant first map into a reduced scheme and a separated second map, the centre
of the composite is the union of the second centre and the image of the first. -/
theorem centre_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsDominant f] [IsReduced Y]
    [IsSeparated g] : (f ≫ g).centre = g.centre ∪ g '' f.centre := by
  apply centre_comp_of_isIso_morphismRestrict_right f g
  intro U hcomp
  let f' := f ∣_ (g ⁻¹ᵁ U)
  let g' := g ∣_ U
  have : IsIso (f' ≫ g') := hcomp
  have : IsDominant f' := IsZariskiLocalAtTarget.restrict ‹IsDominant f› _
  exact g'.isIso_of_dominant_section (inv (f' ≫ g') ≫ f') (by simp [Category.assoc])

/-- For a quasi-compact scheme-theoretically dominant first map and a separated second map,
the centre of the composite is the union of the second centre and the image of the first. -/
theorem centre_comp_of_isSchemeTheoreticallyDominant (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsSchemeTheoreticallyDominant f] [QuasiCompact f] [IsSeparated g] :
    (f ≫ g).centre = g.centre ∪ g '' f.centre := by
  apply centre_comp_of_isIso_morphismRestrict_right f g
  intro U hcomp
  let f' := f ∣_ (g ⁻¹ᵁ U)
  let g' := g ∣_ U
  have : IsIso (f' ≫ g') := hcomp
  have : IsClosedImmersion (f' ≫ g') := inferInstance
  have : IsClosedImmersion f' := .of_comp f' g'
  have : IsSchemeTheoreticallyDominant f' :=
    IsSchemeTheoreticallyDominant.of_isPullback (isPullback_morphismRestrict f _).flip
  have : IsIso f' := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr f'.ker_eq_bot
  exact IsIso.of_isIso_comp_left f' g'

/-- The point map is injective on the preimage of the isomorphism locus. -/
theorem injOn_preimage_isoLocus (f : X ⟶ Y) :
    Set.InjOn f (f ⁻¹' (f.isoLocus : Set Y)) := by
  let U := f.isoLocus
  have : IsIso (f ∣_ U) := f.le_isoLocus_iff.mp le_rfl
  intro x hx y hy hxy
  let a : (f ⁻¹ᵁ U).toScheme := ⟨x, f.mem_preimage.mpr hx⟩
  let b : (f ⁻¹ᵁ U).toScheme := ⟨y, f.mem_preimage.mpr hy⟩
  have hab : (f ∣_ U) a = (f ∣_ U) b := Subtype.ext <|
    (morphismRestrict_base_coe f U a).trans (hxy.trans (morphismRestrict_base_coe f U b).symm)
  exact congrArg Subtype.val ((f ∣_ U).isOpenEmbedding.injective hab)

/-- If two point sequences come from common lifts under `f` and `g`, a first
occurrence over the isomorphism loci of both maps is preserved after prepending
a point outside the isomorphism locus of `g` to the target sequence. -/
theorem first_occurrence_of_projected_points (f : X ⟶ Y) (g : X ⟶ Z) {n : ℕ}
    {sourcePoints : Fin n → Y} {targetPoints : Fin (1 + n) → Z}
    (hhead : targetPoints (Fin.castAdd n (0 : Fin 1)) ∉ g.isoLocus)
    (hlifts : ∀ k : Fin n, ∃ z : X,
      f z = sourcePoints k ∧ g z = targetPoints (k.natAdd 1))
    {z : X} (hs : f z ∈ f.isoLocus) (ht : g z ∈ g.isoLocus)
    (l : Fin n) (hl : sourcePoints l = f z) :
    targetPoints (l.natAdd 1) = g z ∧
      ((∀ k < l, sourcePoints k ≠ f z) → ∀ k < l.natAdd 1, targetPoints k ≠ g z) := by
  obtain ⟨u, hu, hu'⟩ := hlifts l
  have hproj := hu.trans hl
  have hpt : u = z := f.injOn_preimage_isoLocus
    (by rwa [Set.mem_preimage, hproj]) hs hproj
  refine ⟨hu'.symm.trans (congrArg g hpt), fun hfirst ↦ ?_⟩
  refine Fin.addCases ?_ ?_
  · intro k _ he
    rw [Subsingleton.elim k (0 : Fin 1)] at he
    exact hhead (he ▸ ht)
  · intro k hk he
    obtain ⟨w, hw, hw'⟩ := hlifts k
    have hproj' := hw'.trans he
    have hpt' := g.injOn_preimage_isoLocus
      (by rwa [Set.mem_preimage, hproj']) ht hproj'
    exact hfirst k (by simpa only [Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left] using hk)
      (hw.symm.trans (congrArg f hpt'))

/-- The stalk map of a morphism at any point lying over its isomorphism locus is an isomorphism. -/
theorem isIso_stalkMap_of_mem_isoLocus (f : X ⟶ Y) {x : X}
    (hx : f x ∈ f.isoLocus) : IsIso (f.stalkMap x) := by
  let U := f.isoLocus
  let j := Scheme.Opens.ι (f ⁻¹ᵁ U)
  let xU : (f ⁻¹ᵁ U).toScheme := ⟨x, f.mem_preimage.mpr hx⟩
  have : IsIso (f ∣_ U) := f.le_isoLocus_iff.mp le_rfl
  have hiOpen : IsOpenImmersion (j ≫ f) := by
    rw [← morphismRestrict_ι f U]
    infer_instance
  have hi : IsIso ((j ≫ f).stalkMap xU) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp hiOpen).2 xU
  have : IsIso (f.stalkMap (j xU) ≫ j.stalkMap xU) :=
    (Scheme.Hom.stalkMap_comp j f xU) ▸ hi
  exact IsIso.of_isIso_comp_right (f.stalkMap (j xU)) (j.stalkMap xU)

/-- With regular source, regularity of the target can be checked at the points of the centre. -/
theorem isRegular_of_isRegularLocalRing_of_mem_centre (f : X ⟶ Y)
    [IsRegular X] [IsLocallyNoetherian Y]
    (h : ∀ y ∈ f.centre, IsRegularLocalRing (Y.presheaf.stalk y)) : IsRegular Y := by
  refine ⟨fun y ↦ ?_⟩
  by_cases hy : y ∈ f.centre
  · exact h y hy
  · have hy' : y ∈ f.isoLocus := by simpa only [centre_def, Set.mem_compl_iff, not_not,
      SetLike.mem_coe] using hy
    obtain ⟨x, hx⟩ := (f ∣_ f.isoLocus).surjective ⟨y, hy'⟩
    have hxy : f x.val = y :=
      (morphismRestrict_base_coe f f.isoLocus x).symm.trans (congrArg Subtype.val hx)
    have := f.isIso_stalkMap_of_mem_isoLocus (x := x.val) (hxy.symm ▸ hy')
    exact hxy ▸ IsRegularLocalRing.of_ringEquiv
      (asIso (f.stalkMap x.val)).commRingCatIsoToRingEquiv.symm

section

variable (f : X ⟶ Y)

/-- A dominant morphism from an open of the target giving a section there places that open
inside the isomorphism locus. -/
theorem le_isoLocus_of_dominant_section [IsReduced X] [IsSeparated f]
    {U : Y.Opens} (s : U.toScheme ⟶ X) [IsDominant s] (hs : s ≫ f = U.ι) :
    U ≤ f.isoLocus := by
  let H := (isPullback_morphismRestrict f U).flip
  let t := H.lift s (𝟙 U.toScheme) (by simpa using hs)
  have ht : t ≫ (f ⁻¹ᵁ U).ι = s := H.lift_fst _ _ _
  have : IsDominant (t ≫ (f ⁻¹ᵁ U).ι) := ht.symm ▸ inferInstanceAs (IsDominant s)
  have : IsDominant t := IsDominant.of_comp_of_isOpenImmersion t (f ⁻¹ᵁ U).ι
  exact f.le_isoLocus_iff.mpr <|
    (f ∣_ U).isIso_of_dominant_section t (H.lift_snd _ _ _)

/-- A morphism is quasi-finite at each point above its isomorphism locus. -/
theorem quasiFiniteAt_of_mem_isoLocus {x : X}
    (hx : f x ∈ f.isoLocus) : f.QuasiFiniteAt x := by
  let V := f.isoLocus
  let z : f ⁻¹ᵁ V := ⟨x, hx⟩
  have h : LocallyQuasiFinite ((f ⁻¹ᵁ V).ι ≫ f) :=
    (morphismRestrict_ι f V) ▸ inferInstanceAs (LocallyQuasiFinite ((f ∣_ V) ≫ V.ι))
  exact (quasiFiniteAt_comp_iff_of_isOpenImmersion (f := (f ⁻¹ᵁ V).ι) (g := f)
    (x := z)).mp (((f ⁻¹ᵁ V).ι ≫ f).quasiFiniteAt z)

end

attribute [local instance] specializationOrder

/-- Codimension is preserved over the isomorphism locus of a morphism. -/
theorem coheight_eq_of_apply_mem_isoLocus (f : X ⟶ Y) {x : X} (hx : f x ∈ f.isoLocus) :
    Order.coheight (f x) = Order.coheight x := by
  let U := f.isoLocus
  let x' : (f ⁻¹ᵁ U).toScheme := ⟨x, f.mem_preimage.mpr hx⟩
  have : IsIso (f ∣_ U) := f.le_isoLocus_iff.mp le_rfl
  have : IsOpenImmersion ((f ⁻¹ᵁ U).ι ≫ f) := by rw [← morphismRestrict_ι]; infer_instance
  have hι : (f ⁻¹ᵁ U).ι x' = x := (rfl)
  simpa only [Hom.comp_apply, hι] using
    (coheight_eq_of_isOpenImmersion ((f ⁻¹ᵁ U).ι ≫ f) (x := x')).trans
      (coheight_eq_of_isOpenImmersion (f ⁻¹ᵁ U).ι (x := x')).symm

end AlgebraicGeometry.Scheme.Hom
