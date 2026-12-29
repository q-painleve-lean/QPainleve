/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Stalk.Pushforward

/-! # Stalk generators under a preimmersion -/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (p : X) (M : X.Modules)

/-- A generating section stays a stalk generator on taking the direct
image along a preimmersion. -/
theorem span_germ_pushforward_eq_top (f : X ⟶ Y) [IsPreimmersion f]
    (U : Y.Opens) (hp : f p ∈ U) (s : Γ(M, f ⁻¹ᵁ U)) (hs : Submodule.span (X.presheaf.stalk p)
      {M.presheaf.germ (f ⁻¹ᵁ U) p hp s} = ⊤) :
    Submodule.span (Y.presheaf.stalk (f p))
      {((pushforward f).obj M).presheaf.germ U (f p) hp s} = ⊤ := by
  rw [Submodule.span_singleton_eq_top_iff] at hs ⊢
  intro v
  obtain ⟨r, hr⟩ := hs (stalkPushforwardₛₗ f M p v)
  obtain ⟨a, rfl⟩ := f.stalkMap_surjective p r
  refine ⟨a, (stalkPushforwardₛₗ_bijective f M p (IsPreimmersion.isEmbedding f).isInducing).1 ?_⟩
  erw [map_smulₛₗ, stalkPushforwardₛₗ_germ f M p U hp s]
  exact hr

end AlgebraicGeometry.Scheme.Modules
