/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Normalization.Proper
public import QPainleve.AlgebraicGeometry.Normalization.Finite
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.Scheme.GlobalFunctions

import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import QPainleve.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import QPainleve.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf

/-!
# Relative normalization along proper morphisms

For a universally closed morphism, the affine charts in Mathlib's relative normalization are
the spectra of all sections over the corresponding inverse images. This identifies their
rings of sections with integrally closed domains when the source is normal and integral.
-/

public section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}}

section UniversallyClosed

variable (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] [UniversallyClosed f]

/-- In the relative normalization along a universally closed morphism, the sections on the
preimage of an affine open are all the sections on its inverse image in the source. -/
private theorem isIso_toNormalization_app_of_isAffineOpen {U : Y.Opens} (hU : IsAffineOpen U) :
    IsIso (f.toNormalization.app (f.fromNormalization ⁻¹ᵁ U)) := by
  let := (f.app U).hom.toAlgebra
  have : IsIso (CommRingCat.ofHom
      (integralClosure Γ(Y, U) Γ(X, f ⁻¹ᵁ U)).val.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨Subtype.val_injective, fun s ↦ ⟨⟨s, f.isIntegral_app_of_universallyClosed hU s⟩, rfl⟩⟩
  have h := f.toNormalization_app_preimage ⟨U, hU⟩
  dsimp only at h
  rw [h]
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' ‹_› inferInstance)

end UniversallyClosed

section Modification

variable (f : X ⟶ Y) [IsProper f]

/-- A nonempty connected fiber of a proper morphism over which the relative normalization
is finite lies over a single point of that normalization. Its full inverse image under
the source map is the original fiber. -/
theorem exists_preimage_singleton_toNormalization_of_isConnected [IsFinite f.fromNormalization]
    {p : Y} (hp : _root_.IsConnected (f ⁻¹' {p})) :
    ∃ q : f.normalization, f.fromNormalization q = p ∧
      f.toNormalization ⁻¹' {q} = f ⁻¹' {p} := by
  have hpre : f ⁻¹' {p} = f.toNormalization ⁻¹' (f.fromNormalization ⁻¹' {p}) := by
    exact congrArg (fun g : X ⟶ Y ↦ g ⁻¹' ({p} : Set Y))
      f.toNormalization_fromNormalization.symm
  have himage : f.toNormalization '' (f ⁻¹' {p}) = f.fromNormalization ⁻¹' {p} := by
    rw [hpre]
    exact Set.image_preimage_eq _ f.toNormalization.surjective
  have hC := hp.image f.toNormalization f.toNormalization.continuous.continuousOn
  rw [himage] at hC
  obtain ⟨q, hq⟩ := hC.nonempty
  have hs := hC.isPreconnected.isDiscrete_iff_subsingleton.mp
    (f.fromNormalization.isDiscrete_preimage_singleton p)
  have heq := hs.eq_singleton_of_mem hq
  refine ⟨q, hq, ?_⟩
  rw [hpre, heq]

/-- If a fiber of a proper morphism is connected and has more than one point, and
the morphism is quasi-finite off it, the source map of a finite relative normalization
has a single point in its non-isomorphism locus. The fiber over that point is the
original exceptional fiber. -/
theorem exists_centre_eq_singleton_toNormalization [IsFinite f.fromNormalization]
    {p : Y} (hp : _root_.IsConnected (f ⁻¹' {p})) (hn : ¬ (f ⁻¹' {p}).Subsingleton)
    (hq : ∀ x, f x ≠ p → f.QuasiFiniteAt x) :
    ∃ q : f.normalization, f.toNormalization ⁻¹' {q} = f ⁻¹' {p} ∧
      f.toNormalization.centre = {q} := by
  obtain ⟨q, _, hfiber⟩ := f.exists_preimage_singleton_toNormalization_of_isConnected hp
  refine ⟨q, hfiber, Set.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · rw [centre_def, Set.mem_compl_iff]
    intro hqIso
    apply hn
    rw [← hfiber]
    intro a ha b hb
    have ha' : f.toNormalization a = q := ha
    have hb' : f.toNormalization b = q := hb
    exact f.toNormalization.injOn_preimage_isoLocus
      (Set.mem_preimage.mpr (ha'.symm ▸ hqIso)) (Set.mem_preimage.mpr (hb'.symm ▸ hqIso))
      (ha'.trans hb'.symm)
  · intro y hy
    by_contra hne
    obtain ⟨x, rfl⟩ := f.toNormalization.surjective y
    have hx : x ∉ f ⁻¹' {p} := hfiber ▸ hne
    obtain ⟨U, hxU, hU⟩ := f.exists_mem_and_isIso_morphismRestrict_toNormalization x (hq x hx)
    rw [centre_def, Set.mem_compl_iff] at hy
    exact hy ((f.toNormalization.le_isoLocus_iff.mpr hU) hxU)

end Modification

end AlgebraicGeometry.Scheme.Hom
