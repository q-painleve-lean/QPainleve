/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.GlobalSections.Basic
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.DirectImage

/-! # Recovering the line on a graph from derived global sections -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

variable {K : DerivedCategory X.Modules}

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => X ↘ (S)
local notation "H" => homologyFunctor (ModuleCat R) 0
local notation "A" L:arg => CategoryTheory.Functor.obj
  (moduleSpecΓFunctor (R := CommRingCat.of R)) L

/-- A fixed line occurs on a unique closed section exactly when the object
is a graph line and its zeroth hypercohomology gives the specified module. -/
theorem existsUnique_closed_section_iff_derivedGraphLineProperty_and_nonempty_iso
    (L : InvertibleSheaf (S)) :
    (∃! s : SplitEpi (f), IsClosedImmersion s.section_ ∧ Nonempty (K ≅
      (singleFunctor X.Modules 0).obj ((pushforward s.section_).obj L.obj))) ↔
      (f).derivedGraphLineProperty K ∧
        Nonempty ((H).obj ((derivedGlobalSections R X).obj K) ≅ A L.obj) := by
  rw [Scheme.Hom.derivedGraphLineProperty_iff_exists_closed]
  constructor
  · rintro ⟨s, ⟨hs, ⟨e⟩⟩, -⟩
    have : s.section_.IsOver (S) := ⟨by rw [s.id]; simp [specOverSpec_over]⟩
    exact ⟨⟨s, hs, L, ⟨e⟩⟩,
      nonempty_homology_derivedGlobalSections_iso_of_pushforward R s.section_ L.obj e⟩
  · rintro ⟨⟨s, hs, M, ⟨a⟩⟩, ⟨b⟩⟩
    have : s.section_.IsOver (S) := ⟨by rw [s.id]; simp [specOverSpec_over]⟩
    obtain ⟨d⟩ := nonempty_homology_derivedGlobalSections_iso_of_pushforward R s.section_ M.obj a
    let E := InvertibleSheaf.invertibleModuleEquiv (.of R)
    let i : M ≅ L := E.inverse.preimageIso (ObjectProperty.isoMk _ (d.symm ≪≫ b))
    let e := (SheafOfModules.isInvertible (S)).ι.mapIso i
    let c := a ≪≫ (singleFunctor X.Modules 0).mapIso ((pushforward s.section_).mapIso e)
    exact s.existsUnique_closed_section_of_iso_singleFunctor_pushforward 0 L c

end AlgebraicGeometry.Scheme.Modules
