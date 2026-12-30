/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Perfect.Compact
import TauCeti.AlgebraicGeometry.Modules.Perfect.Generator
import TauCeti.CategoryTheory.Triangulated.Compact.Localization
import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck

/-! # Generation of quasi-coherent complexes by perfect complexes -/

public section

open TauCeti CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Coherent

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]

private theorem eq_top_of_perfect [HasDerivedCategory.{u} X.Modules]
    (P : ObjectProperty (DQCoh X).FullSubcategory) [P.IsTriangulated]
    [∀ J : Type u, P.IsClosedUnderColimitsOfShape (Discrete J)]
    (hp : ∀ K, isPerfect X K.obj → P K) : P = ⊤ := by
  obtain ⟨G, hG, hgen⟩ := exists_isPerfect_isZero_of_forall_shift_hom_eq_zero X
  let A : (DQCoh X).FullSubcategory := ⟨G, DQCoh.of_isPerfect hG⟩
  have ha : ObjectProperty.singleton A ≤ IsCompactForCoproducts :=
    singleton_le_iff.mpr (isCompactForCoproducts_of_isPerfect hG)
  have : ObjectProperty.EssentiallySmall.{u} (ObjectProperty.singleton A) :=
    ⟨_, inferInstanceAs (ObjectProperty.Small.{u} (ObjectProperty.singleton A)), le_isoClosure _⟩
  have he : (ObjectProperty.singleton A).localizingClosure = ⊤ := by
    rw [localizingClosure_eq_top_iff ha]
    ext Z
    rw [ObjectProperty.FullSubcategory.rightOrthogonal_shiftClosure_singleton_iff]
    refine ⟨fun h ↦ IsZero.of_full_of_faithful_of_isZero (DQCoh X).ι Z
      (hgen _ Z.property h), fun hz n g ↦ ?_⟩
    exact ((DQCoh X).ι.map_isZero hz).eq_of_tgt g 0
  exact eq_top_iff.mpr (he ▸ localizingClosure_le (singleton_le_iff.mpr (hp A hG)))

/-- On a quasi-compact quasi-separated scheme, any triangulated class containing all
perfect complexes and closed under coproducts indexed in the scheme universe contains
all complexes with quasi-coherent cohomology. The derived Hom universe is arbitrary. -/
theorem DQCoh_le_of_isPerfect_le [HasDerivedCategory.{v} X.Modules]
    {P : ObjectProperty (DerivedCategory X.Modules)} [P.IsTriangulated]
    [∀ J : Type u, P.IsClosedUnderColimitsOfShape (Discrete J)]
    (hp : isPerfect X ≤ P) : DQCoh X ≤ P := by
  let := IsGrothendieckAbelian.hasDerivedCategory (⊤ : X.Opens).toScheme.Modules
  have : CompactSpace (⊤ : X.Opens).toScheme := isCompact_iff_compactSpace.mp isCompact_univ
  have := quasiSeparatedSpace_of_quasiSeparated X.topIso.hom
  let E := derivedRestrictEquivalence X.topIso
  intro K hK
  let L : (DQCoh (⊤ : X.Opens).toScheme).FullSubcategory :=
    ⟨E.functor.obj K, DQCoh.restrict X.topIso.hom hK⟩
  let T := P.inverseImage ((DQCoh (⊤ : X.Opens).toScheme).ι ⋙ X.topIso.inv.derivedRestrict)
  have := P.isClosedUnderIsomorphisms_of_isClosedUnderColimitsOfShape (Discrete PUnit.{u + 1})
  have hT : T = ⊤ := by
    refine eq_top_of_perfect T fun V hV ↦ hp _ (isPerfect_derivedRestrict X.topIso.inv hV)
  exact P.prop_of_iso (E.unitIso.symm.app K) (show T L from hT.symm ▸ trivial)

end AlgebraicGeometry.Scheme.Modules
