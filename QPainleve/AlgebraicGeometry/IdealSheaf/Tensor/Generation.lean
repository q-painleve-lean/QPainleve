/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence
import QPainleve.AlgebraicGeometry.Modules.Pushforward.Preimmersion.Stalk
import TauCeti.LinearAlgebra.Span.Basic

/-! # Stalk generators from sections of a line bundle on a closed subscheme -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (p : X)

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
