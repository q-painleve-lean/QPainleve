/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe

/-! # Relative gerbes from locally full transformations -/

public section

open CategoryTheory Opposite Bicategory

universe u v w z

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C] {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}

/-- For conservative components, local fullness lifts isomorphisms.
Together with local essential surjectivity this gives a relative gerbe. -/
theorem isRelativeGerbe_of_isLocallyFull (J : GrothendieckTopology C) (η : F ⟶ G)
    [η.IsLocallyFull J] [η.IsLocallyEssSurj J]
    [∀ U : C, (η.app (.mk (op U))).toFunctor.ReflectsIsomorphisms] : η.IsRelativeGerbe J where
  exists_covering_liftIso {U x y} b := by
    obtain ⟨R, hR, h⟩ := IsLocallyFull.exists_covering_lift (η := η) (J := J) b.hom
    refine ⟨R, hR, fun V f hf ↦ ?_⟩
    obtain ⟨a, ha⟩ := h f hf
    have he := (η.mapPullHom_eq_map_iff a _).mp ha
    have : IsIso ((η.app (.mk (op V))).toFunctor.map a) := by
      rw [he]
      infer_instance
    have := isIso_of_reflects_iso a (η.app (.mk (op V))).toFunctor
    exact ⟨asIso a, he⟩

end CategoryTheory.Pseudofunctor.StrongTrans
