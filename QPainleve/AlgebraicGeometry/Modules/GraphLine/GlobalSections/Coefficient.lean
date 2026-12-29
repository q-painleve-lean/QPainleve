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

/-- The module of the line on a closed section is recovered from degree
zero of derived global sections. -/
theorem nonempty_homology_derivedGlobalSections_iso_of_pushforward
    (s : SplitEpi (f)) [IsClosedImmersion s.section_] (M : (S).Modules)
    [M.IsQuasicoherent]
    (e : K ≅ (singleFunctor X.Modules 0).obj ((pushforward s.section_).obj M)) :
    Nonempty ((H).obj ((derivedGlobalSections R X).obj K) ≅ A M) := by
  have : s.section_.IsOver (S) := ⟨by rw [s.id]; simp [specOverSpec_over]⟩
  exact ⟨(H).mapIso ((derivedGlobalSections R X).mapIso e ≪≫
      derivedGlobalSectionsSinglePushforwardIso R s.section_ M 0) ≪≫
    (singleFunctorCompHomologyFunctorIso _ 0).app _⟩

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
    exact ⟨⟨s, hs, L, ⟨e⟩⟩, nonempty_homology_derivedGlobalSections_iso_of_pushforward R s L.obj e⟩
  · rintro ⟨⟨s, hs, M, ⟨a⟩⟩, ⟨b⟩⟩
    obtain ⟨d⟩ := nonempty_homology_derivedGlobalSections_iso_of_pushforward R s M.obj a
    let aL (N : InvertibleSheaf (S)) :=
      @asIso _ _ _ _ (fromTildeΓ N.obj) (isIso_fromTildeΓ_of_isQuasicoherent N.obj)
    let e : M.obj ≅ L.obj := (aL M).symm ≪≫
      (tilde.functor (.of R)).mapIso (d.symm ≪≫ b) ≪≫ aL L
    let c := a ≪≫ (singleFunctor X.Modules 0).mapIso ((pushforward s.section_).mapIso e)
    refine ⟨s, ⟨hs, ⟨c⟩⟩, ?_⟩
    rintro t ⟨_, ⟨b'⟩⟩
    exact ((t.nonempty_iso_singleFunctor_pushforward_line_iff s L L.obj 0).mp
      ⟨b'.symm ≪≫ c⟩).1

end AlgebraicGeometry.Scheme.Modules
