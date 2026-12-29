/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence
import TauCeti.AlgebraicGeometry.Modules.Stalk.Pushforward
import TauCeti.LinearAlgebra.Span.Basic

/-! # Stalk generators from sections of a line bundle on a closed subscheme -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry MonoidalCategory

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

/-- A line bundle generated on a closed subscheme has a single global
section of its extension by zero generating the stalk at any given point. -/
theorem exists_span_germ_tensor_pushforwardSubscheme_eq_top
    (I : X.IdealSheafData) (L : InvertibleSheaf X)
    (hL : ((InvertibleSheaf.pullback I.subschemeι).obj L).IsGloballyGenerated)
    (hp : p ∈ I.support) :
    ∃ s : Γ(L.obj ⊗ I.pushforwardSubscheme, ⊤), Submodule.span (X.presheaf.stalk p)
      {(L.obj ⊗ I.pushforwardSubscheme).presheaf.germ ⊤ p trivial s} = ⊤ := by
  obtain ⟨y, rfl⟩ : p ∈ Set.range I.subschemeι := by rw [I.range_subschemeι]; exact hp
  obtain ⟨s, hs⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hL y
  have : IsIso (I.tensorPushforwardSubschemeHom L.obj) :=
    I.isIso_tensorPushforwardSubschemeHom ((InvertibleSheaf.toFiniteLocallyFree X).obj L)
  let e := asIso (I.tensorPushforwardSubschemeHom L.obj)
  have he := span_germ_pushforward_eq_top y ((pullback I.subschemeι).obj L.obj)
    I.subschemeι ⊤ trivial s
    ((mem_nonvanishingLocus_iff_of_mem trivial).mp hs)
  refine ⟨e.inv.app ⊤ s, ?_⟩
  have ht := Submodule.span_image_eq_top_of_surjective he
    (e.inv.stalkₗ_surjective_of_epi (I.subschemeι y))
  erw [Set.image_singleton, Hom.stalkₗ_germ e.inv ⊤ (I.subschemeι y) trivial s] at ht
  exact ht

end AlgebraicGeometry.Scheme.Modules
