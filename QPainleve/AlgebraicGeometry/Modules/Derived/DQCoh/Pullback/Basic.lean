/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Restriction.Basic
public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Adjunction
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Basic
import QPainleve.AlgebraicGeometry.Modules.Perfect.Pullback.Preservation
import QPainleve.AlgebraicGeometry.Modules.Derived.DQCoh.Generator.Localizing
import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck

/-! # Pullback of unbounded quasi-coherent complexes -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Coherent

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} Y.Modules] (f : X ⟶ Y)

/-- Derived pullback along an arbitrary morphism preserves quasi-coherent cohomology
on unbounded complexes. On an affine cover this follows by localizing generation. -/
theorem derivedPullback_mem_DQCoh {K : DerivedCategory Y.Modules} (hK : DQCoh Y K) :
    DQCoh X (f.derivedPullback.obj K) := by
  let V (i : Y.affineOpens) := i.val
  have hc : (⨆ i, f ⁻¹ᵁ V i) = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, show iSup V = ⊤ from iSup_affineOpens_eq_top Y]
    exact f.preimage_top
  refine (DQCoh.mem_iff_of_iSup_eq_top _ hc _).mpr ?_
  intro i
  have : IsAffine (V i) := i.property
  let e := CommSq.derivedPullbackCompDerivedRestrictIso
    (CommSq.mk (morphismRestrict_ι f (V i))).flip
  refine (DQCoh _).prop_of_iso (e.symm.app K) ?_
  have h : DQCoh (V i) ≤ (DQCoh (f ⁻¹ᵁ V i)).inverseImage (f ∣_ V i).derivedPullback :=
    DQCoh_le_of_isPerfect_le fun _ h ↦ DQCoh.of_isPerfect
      ((f ∣_ V i).isPerfect_le_inverseImage_derivedPullback _ h)
  exact h _ (DQCoh.restrict _ hK)

/-- Unbounded derived pullback restricted to complexes with quasi-coherent cohomology. -/
abbrev derivedPullbackDQCoh : (DQCoh Y).FullSubcategory ⥤ (DQCoh X).FullSubcategory :=
  (DQCoh X).lift ((DQCoh Y).ι ⋙ f.derivedPullback) fun K ↦ f.derivedPullback_mem_DQCoh K.property

end AlgebraicGeometry.Scheme.Hom
