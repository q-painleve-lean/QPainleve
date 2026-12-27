/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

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
    {U : C} (A : TorsorWithMap (J.uliftYonedaMulActionSheaf.{w} G X) U) :
    ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f → ∃ x : V ⟶ X,
      Nonempty (trivial (J.uliftYonedaMulActionSheaf.{w} G X) (U := V)
        ((uliftYonedaMulActionSheafSectionEquiv.{w} (J := J) G X (op V)).symm x) ≅
          (overMapPullback f).obj A) := by
  obtain ⟨S, hS, h⟩ :=
    J.exists_mem_forall_mkIdTerminal_from (A.left.coversTop (Over.mk (𝟙 U)))
  refine ⟨S, hS, fun V f hf ↦ ?_⟩
  obtain ⟨⟨Z, ⟨p⟩⟩, ⟨b⟩⟩ := h f hf
  let c : (Over.map f).obj (Over.mk (𝟙 V)) ⟶ Over.mk f := Over.homMk (𝟙 V) (by simp)
  have he := nonempty_trivial_iso_of_section ((overMapPullback f).obj A)
    (A.left.sheaf.obj.map (c ≫ b).op p)
  let e := uliftYonedaMulActionSheafSectionEquiv.{w} (J := J) G X (op V)
  exact ⟨e _, by rwa [e.symm_apply_apply]⟩

end CategoryTheory.Sheaf.MulActionSheaf.TorsorWithMap
