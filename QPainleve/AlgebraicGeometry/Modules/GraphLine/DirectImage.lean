/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.SingleDegree
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Excision
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived
import TauCeti.AlgebraicGeometry.Modules.Derived.Locality

/-! # Recognition of a graph from a prescribed line in the derived direct image -/

public section

open TauCeti.AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent

universe u v v' w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
section

variable [HasDerivedCategory.{v'} Y.Modules]
    (f : X ⟶ Y) {U V : X.Opens}
    [HasDerivedCategory.{w} U.toScheme.Modules] [HasDerivedCategory.{w} V.toScheme.Modules]
    (hUV : U ⊔ V = ⊤) {K : DerivedCategory X.Modules} (hU : IsZero (U.ι.derivedRestrict.obj K))
    [IsAffineHom (V.ι ≫ f)] (hV : DQCoh V.toScheme (V.ι.derivedRestrict.obj K))

section

include hUV hU hV

/-- When the complex vanishes off a relatively affine neighborhood,
its direct image is a given line in degree `n` exactly when it is that line
on a unique closed section, with the original scheme structure. -/
theorem nonempty_iso_singleFunctor_totalDirectImage_iff_existsUnique_closed_section
    (n : ℤ) (L : InvertibleSheaf Y) :
    Nonempty (f.totalDirectImage.obj K ≅ (singleFunctor Y.Modules n).obj L.obj) ↔
      ∃! s : SplitEpi f, IsClosedImmersion s.section_ ∧ Nonempty (K ≅
        (singleFunctor X.Modules n).obj ((pushforward s.section_).obj L.obj)) := by
  rw [f.nonempty_iso_singleFunctor_totalDirectImage_iff_of_isZero_restrict hUV hU hV]
  symm
  apply existsUnique_closed_section_iff_exists_singleFunctor_pushforward
  intro M e d
  let a := (homologyFunctor X.Modules n).mapIso e ≪≫
    (singleFunctorCompHomologyFunctorIso _ n).app M
  have hu : IsZero (M.restrict U.ι) :=
    ((homologyFunctor U.toScheme.Modules n).map_isZero hU).of_iso
      ((((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategoryCompHomologyFunctorIso n).app K ≪≫
        (Scheme.Modules.restrictFunctor U.ι).mapIso a).symm)
  have : (M.restrict V.ι).IsQuasicoherent :=
    (_root_.SheafOfModules.isQuasicoherent V.toScheme.ringCatSheaf).prop_of_iso
      (((Scheme.Modules.restrictFunctor V.ι).mapDerivedCategoryCompHomologyFunctorIso n).app K ≪≫
        (Scheme.Modules.restrictFunctor V.ι).mapIso a) (DQCoh.mem_iff.mp hV n)
  exact (f.graphLineProperty_iff_isInvertible_pushforward_of_isZero_restrict
    hUV (Core.mk M) hu).2
    ((SheafOfModules.isInvertible Y).prop_of_iso d.symm L.property)

end

/-- On an affine morphism the criterion needs only quasi-coherent cohomology. -/
theorem nonempty_iso_singleFunctor_totalDirectImage_iff_existsUnique_section
    [IsAffineHom f] (hK : DQCoh X K) (n : ℤ) (L : InvertibleSheaf Y) :
    Nonempty (f.totalDirectImage.obj K ≅ (singleFunctor Y.Modules n).obj L.obj) ↔
      ∃! s : SplitEpi f, Nonempty (K ≅
        (singleFunctor X.Modules n).obj ((pushforward s.section_).obj L.obj)) := by
  let := HasDerivedCategory.standard (⊥ : X.Opens).toScheme.Modules
  let := HasDerivedCategory.standard (⊤ : X.Opens).toScheme.Modules
  have : IsEmpty (⊥ : X.Opens).toScheme := ⟨fun x ↦ x.property⟩
  have : IsIso (⊤ : X.Opens).ι := X.topIso.isIso_hom
  have hz := Scheme.Modules.isZero_derivedCategory_of_isEmpty
    ((⊥ : X.Opens).ι.derivedRestrict.obj K)
  rw [f.nonempty_iso_singleFunctor_totalDirectImage_iff_existsUnique_closed_section
    (bot_sup_eq (⊤ : X.Opens)) hz (DQCoh.restrict (⊤ : X.Opens).ι hK)]
  exact existsUnique_congr fun s ↦ and_iff_right (s.section_.isClosedImmersion_of_comp_eq_id s.id)

end

end AlgebraicGeometry.Scheme.Hom
