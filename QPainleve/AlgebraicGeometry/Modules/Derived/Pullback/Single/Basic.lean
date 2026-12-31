/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

/-! # Computing derived pullback of a single sheaf by a short flat resolution -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory HomologicalComplex MonoidalCategory
open AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]

local notation "F" => Scheme.Modules.pullback f

/-- The natural comparison from derived to ordinary pullback on sheaves in degree `n`. -/
def derivedPullbackSingleHom (n : ℤ) :
    singleFunctor Y.Modules n ⋙ f.derivedPullback ⟶ (F) ⋙ singleFunctor X.Modules n :=
  Functor.whiskerRight (singleFunctorIsoCompQ _ n).hom f.derivedPullback ≫
    Functor.whiskerLeft (single _ (.up ℤ) n) f.derivedPullbackComplexCounit ≫
    Functor.whiskerRight (singleMapHomologicalComplex (F) (.up ℤ) n).hom Q ≫
    Functor.whiskerLeft (F) (singleFunctorIsoCompQ _ n).inv

/-- The comparison at a sheaf is induced by the counit on its single complex. -/
theorem derivedPullbackSingleHom_app (n : ℤ) (M : Y.Modules) :
    (f.derivedPullbackSingleHom n).app M =
      f.derivedPullback.map ((singleFunctorIsoCompQ _ n).hom.app M) ≫
        f.derivedPullbackComplexCounit.app ((single _ (.up ℤ) n).obj M) ≫
        Q.map ((singleMapHomologicalComplex (F) (.up ℤ) n).hom.app M) ≫
        (singleFunctorIsoCompQ _ n).inv.app _ := (rfl)

instance isIso_derivedPullbackSingleHom_app (M : Y.Modules) (n : ℤ)
    [IsIso (f.derivedPullbackComplexCounit.app ((single _ (.up ℤ) n).obj M))] :
    IsIso ((f.derivedPullbackSingleHom n).app M) := by
  rw [derivedPullbackSingleHom_app]
  infer_instance

/-- A flat sheaf is acyclic for pullback. -/
theorem isIso_derivedPullbackSingleHom_app_of_flat (M : Y.Modules) (n : ℤ)
    [PreservesFiniteLimits (tensorLeft M)] :
    IsIso ((f.derivedPullbackSingleHom n).app M) := by
  have := CochainComplex.isKFlat_single_of_flat M n
  infer_instance

open TauCeti.AlgebraicGeometry in
/-- Derived pullback of a line bundle placed in any degree agrees with ordinary pullback. -/
theorem nonempty_iso_derivedPullback_singleFunctor_invertibleSheaf
    (L : InvertibleSheaf Y) (n : ℤ) :
    Nonempty (f.derivedPullback.obj ((singleFunctor _ n).obj L.obj) ≅
      (singleFunctor _ n).obj ((InvertibleSheaf.pullback f).obj L).obj) := by
  have : PreservesLimits (tensorLeft L.obj) :=
    SheafOfModules.preservesLimits_tensorLeft_of_isLocallyFree L.obj
  have := f.isIso_derivedPullbackSingleHom_app_of_flat L.obj n
  exact ⟨asIso ((f.derivedPullbackSingleHom n).app L.obj) ≪≫
    (singleFunctor _ n).mapIso (eqToIso (InvertibleSheaf.pullback_obj_obj f L).symm)⟩

open TauCeti.AlgebraicGeometry in
/-- The derived pullback of a pulled-back line bundle in any degree agrees with
pullback along the composite. -/
theorem nonempty_iso_derivedPullback_singleFunctor_pullback_of_comp
    {Z : Scheme.{u}} {g : Y ⟶ Z} {k : X ⟶ Z}
    (e : f ≫ g = k) (M : InvertibleSheaf Z) (d : ℤ) :
    Nonempty (f.derivedPullback.obj
        ((singleFunctor _ d).obj ((InvertibleSheaf.pullback g).obj M).obj) ≅
      (singleFunctor _ d).obj ((InvertibleSheaf.pullback k).obj M).obj) := by
  obtain ⟨i⟩ := f.nonempty_iso_derivedPullback_singleFunctor_invertibleSheaf
    ((InvertibleSheaf.pullback g).obj M) d
  let a := (SheafOfModules.isInvertible X).ι.mapIso
    ((InvertibleSheaf.pullbackCompIsoOfEq e).app M)
  exact ⟨i ≪≫ (singleFunctor _ d).mapIso a⟩

open CochainComplex.mappingCone

/-- Compute the last term of a short exact sequence of complexes by its first two
terms when they are K-flat and the pullback sequence remains exact. -/
theorem isIso_derivedPullbackComplexCounit_app_of_shortExact
    {S : ShortComplex (CochainComplex Y.Modules ℤ)} (hs : S.ShortExact)
    [S.X₁.IsKFlat] [S.X₂.IsKFlat]
    (hp : (S.map ((F).mapHomologicalComplex (.up ℤ))).ShortExact) :
    IsIso (f.derivedPullbackComplexCounit.app S.X₃) := by
  have := quasiIso_descShortComplex hs
  have := quasiIso_descShortComplex hp
  have h := f.derivedPullbackComplexCounit.naturality (descShortComplex S)
  simp only [Functor.comp_map, ← mapHomologicalComplexIso_hom_descShortComplex, Q.map_comp] at h
  have hc : IsIso (f.derivedPullback.map (Q.map (descShortComplex S)) ≫
      f.derivedPullbackComplexCounit.app S.X₃) := by rw [h]; infer_instance
  exact IsIso.of_isIso_comp_left (f.derivedPullback.map (Q.map (descShortComplex S))) _

/-- A two-term flat resolution that stays exact after pullback computes
the ordinary pullback in every placement degree. -/
theorem isIso_derivedPullbackSingleHom_app_of_shortExact
    {S : ShortComplex Y.Modules} (hs : S.ShortExact)
    [PreservesFiniteLimits (tensorLeft S.X₁)] [PreservesFiniteLimits (tensorLeft S.X₂)]
    (hp : (S.map (F)).ShortExact) (n : ℤ) :
    IsIso ((f.derivedPullbackSingleHom n).app S.X₃) := by
  let T := S.map (single _ (.up ℤ) n)
  have : CochainComplex.IsKFlat T.X₁ := CochainComplex.isKFlat_single_of_flat S.X₁ n
  have : CochainComplex.IsKFlat T.X₂ := CochainComplex.isKFlat_single_of_flat S.X₂ n
  have he : T.ShortExact := hs.map_of_exact _
  have ep : (T.map ((F).mapHomologicalComplex (.up ℤ))).ShortExact :=
    ShortComplex.shortExact_of_iso (S.mapNatIso (singleMapHomologicalComplex (F) (.up ℤ) n)).symm
      (hp.map_of_exact (single _ (.up ℤ) n))
  have : IsIso (f.derivedPullbackComplexCounit.app ((single _ (.up ℤ) n).obj S.X₃)) :=
    f.isIso_derivedPullbackComplexCounit_app_of_shortExact he ep
  infer_instance

end AlgebraicGeometry.Scheme.Hom
