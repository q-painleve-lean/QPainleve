/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence
public import TauCeti.AlgebraicGeometry.Modules.Skyscraper
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

/-! # Restriction of line bundles to residue points -/

public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData) (L : InvertibleSheaf X)

/-- If a line bundle restricts to the trivial class on a closed subscheme,
its restriction pushed to the ambient scheme is isomorphic to the quotient. -/
theorem nonempty_iso_tensor_pushforwardSubscheme_of_pullback_eq_one
    (h : LineBundleClass.pullback I.subschemeι (LineBundleClass.mk L) = 1) :
    Nonempty (L.obj ⊗ I.pushforwardSubscheme ≅ I.pushforwardSubscheme) := by
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff,
    InvertibleSheaf.pullback_obj_obj] at h
  obtain ⟨e⟩ := h
  have : IsIso (I.tensorPushforwardSubschemeHom L.obj) :=
    I.isIso_tensorPushforwardSubschemeHom ((InvertibleSheaf.toFiniteLocallyFree X).obj L)
  exact ⟨asIso (I.tensorPushforwardSubschemeHom L.obj) ≪≫
    (pushforward I.subschemeι).mapIso e⟩

/-- A line restricted to a reduced one-point subscheme gives the residue-field
skyscraper. No trivialization or rationality of the point is required. -/
theorem nonempty_iso_tensor_pushforwardSubscheme_skyscraperResidueField
    [Subsingleton I.subscheme] [IsReduced I.subscheme] (p : I.subscheme) :
    Nonempty (L.obj ⊗ I.pushforwardSubscheme ≅ skyscraperResidueField (I.subschemeι p)) := by
  obtain ⟨e⟩ := I.nonempty_iso_tensor_pushforwardSubscheme_of_pullback_eq_one L
    (Subsingleton.elim _ _)
  obtain ⟨a⟩ := I.subschemeι.nonempty_pushforward_unit_iso_skyscraperResidueField_of_subsingleton p
  exact ⟨e ≪≫ a⟩

end AlgebraicGeometry.Scheme.IdealSheafData
