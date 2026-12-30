/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Stalk

import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact

/-! # Rank away from the support of a quotient -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

namespace CategoryTheory.ShortComplex.ShortExact

/-- Away from the support of a vector bundle quotient the two ranks agree. -/
theorem rank_eq_of_notMem_stalkSupport {X : Scheme.{u}} {E F : FiniteLocallyFreeSheaf X}
    {M : X.Modules} {f : E.obj ⟶ F.obj} {g : F.obj ⟶ M} {w : f ≫ g = 0}
    (h : (ShortComplex.mk f g w).ShortExact) {x : X} (hx : x ∉ M.stalkSupport) :
    E.rank x = F.rank x := by
  have : Mono f := h.mono_f
  rw [mem_stalkSupport, not_nontrivial_iff_subsingleton] at hx
  have he : Function.Exact (f.stalkₗ x) (g.stalkₗ x) := exact_stalkₗ_of_exact h.exact x
  have hs : Function.Surjective (f.stalkₗ x) :=
    fun z ↦ (he z).mp (Subsingleton.elim _ _)
  rw [← E.finrank_stalk, ← F.finrank_stalk]
  exact (LinearEquiv.ofBijective _ ⟨f.stalkₗ_injective_of_mono x, hs⟩).finrank_eq

end CategoryTheory.ShortComplex.ShortExact
