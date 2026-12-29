/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.Excision

/-! # Concentration in one degree detected by affine direct image -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent

universe u v v' w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{v'} Y.Modules]
    (f : X ⟶ Y) {U V : X.Opens}
    [HasDerivedCategory.{w} U.toScheme.Modules] [HasDerivedCategory.{w} V.toScheme.Modules]
    (hUV : U ⊔ V = ⊤) {K : DerivedCategory X.Modules} (hU : IsZero (U.ι.derivedRestrict.obj K))
    [IsAffineHom (V.ι ≫ f)] (hV : DQCoh V.toScheme (V.ι.derivedRestrict.obj K))

include hUV hU hV

/-- Affine direct image tests single-degree objects with any
isomorphism-invariant condition on the surviving direct image. -/
theorem exists_iso_singleFunctor_totalDirectImage_iff_of_isZero_restrict
    (P : ObjectProperty Y.Modules)
    [P.IsClosedUnderIsomorphisms] (n : ℤ) :
    (∃ L, P L ∧ Nonempty (f.totalDirectImage.obj K ≅ (singleFunctor Y.Modules n).obj L)) ↔
      ∃ M, P ((pushforward f).obj M) ∧ Nonempty (K ≅ (singleFunctor X.Modules n).obj M) := by
  obtain ⟨e⟩ := f.nonempty_homology_totalDirectImage_iso_of_isZero_restrict hUV hU hV n
  change _ ↔ ∃ M, P.inverseImage (pushforward f) M ∧ _
  rw [exists_iso_singleFunctor_iff, exists_iso_singleFunctor_iff]
  simp only [f.isZero_homology_totalDirectImage_iff_of_isZero_restrict hUV hU hV]
  exact and_congr Iff.rfl (P.prop_iff_of_iso e)

/-- Keep track of the prescribed module itself, up to isomorphism. -/
theorem nonempty_iso_singleFunctor_totalDirectImage_iff_of_isZero_restrict
    (n : ℤ) (L : Y.Modules) :
    Nonempty (f.totalDirectImage.obj K ≅ (singleFunctor Y.Modules n).obj L) ↔
      ∃ M, Nonempty ((pushforward f).obj M ≅ L) ∧
        Nonempty (K ≅ (singleFunctor X.Modules n).obj M) := by
  let P : ObjectProperty Y.Modules := fun M ↦ Nonempty (M ≅ L)
  have : P.IsClosedUnderIsomorphisms := ⟨fun e ⟨d⟩ ↦ ⟨e.symm ≪≫ d⟩⟩
  refine Iff.trans ?_
    (f.exists_iso_singleFunctor_totalDirectImage_iff_of_isZero_restrict hUV hU hV P n)
  exact ⟨fun h ↦ ⟨L, ⟨Iso.refl L⟩, h⟩,
    fun ⟨M, ⟨d⟩, ⟨e⟩⟩ ↦ ⟨e ≪≫ (singleFunctor Y.Modules n).mapIso d⟩⟩

end AlgebraicGeometry.Scheme.Hom
