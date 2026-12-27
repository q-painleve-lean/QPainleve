/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Torsor
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.WithMap.Basic

/-!
# Local charts for torsors with maps to a representable target

Local sections of the underlying torsor give trivializations. The equivariant map
then supplies a point of the target over each chart, in the original site.
-/

public section

open Opposite

universe w v u

namespace CategoryTheory.Sheaf.MulActionSheaf.TorsorWithMap

open GrothendieckTopology

/-- On a covering sieve, a torsor with an equivariant map to the sheaf of
points of `X` is isomorphic to the trivial torsor with the orbit map of a
morphism to `X` in the original site. -/
theorem exists_covering_trivial_iso_of_representable
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    (J : GrothendieckTopology C) [J.Subcanonical] (G : Grp C) (X : C) [ModObj G.X X]
    {U : C} (A : TorsorWithMap (J.uliftYonedaMulActionSheaf.{max u w} G X) U) :
    ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f → ∃ x : V ⟶ X,
      Nonempty (trivial (J.uliftYonedaMulActionSheaf.{max u w} G X) (U := V)
        ((uliftYonedaMulActionSheafSectionEquiv.{max u w} (J := J) G X (op V)).symm x) ≅
          (overMapPullback f).obj A) := by
  obtain ⟨S, hS, h⟩ := (isLocallyEssSurj_toTorsorWithMap
    (J.uliftYonedaMulActionSheaf.{max u w} G X)).exists_covering_lift (U := U) A
  refine ⟨S, hS, fun V f hf ↦ ?_⟩
  obtain ⟨x, hx⟩ := h f hf
  let e := uliftYonedaMulActionSheafSectionEquiv.{max u w} (J := J) G X (op V)
  exact ⟨e x.as, by rw [e.symm_apply_apply]; exact hx⟩

end CategoryTheory.Sheaf.MulActionSheaf.TorsorWithMap
