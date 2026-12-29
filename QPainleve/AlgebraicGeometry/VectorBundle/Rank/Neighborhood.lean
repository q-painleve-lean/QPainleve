/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

/-! # Constant rank over affine neighborhoods of the base -/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry

/-- For a closed map with preconnected fiber at `s`, the rank of a vector bundle is constant
over some affine neighborhood of `s`. For an empty fiber we can take rank zero. -/
theorem FiniteLocallyFreeSheaf.exists_isAffineOpen_rank_eq_of_isClosedMap
    {X S : Scheme.{u}} (E : FiniteLocallyFreeSheaf X) (f : X ⟶ S) (hf : IsClosedMap f)
    (s : S) (hs : _root_.IsPreconnected (f ⁻¹' {s})) :
    ∃ U : S.Opens, s ∈ U ∧ IsAffineOpen U ∧ ∃ r : ℕ, ∀ x : X, f x ∈ U → E.rank x = r := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ∀ x : X, f x = s → E.rank x = r := by
    by_cases h : ∃ x : X, f x = s
    · obtain ⟨y, hy⟩ := h
      exact ⟨E.rank y, fun _ hx ↦ E.rank.apply_eq_of_isPreconnected hs hx hy⟩
    · exact ⟨0, fun x hx ↦ (h ⟨x, hx⟩).elim⟩
  let V : S.Opens := ⟨Set.kernImage f (E.rankLocus r),
    isClosedMap_iff_kernImage.mp hf (E.rankLocus r).isOpen⟩
  have hsV : s ∈ V := fun x hx ↦ mem_rankLocus.mpr (hr x hx)
  obtain ⟨U, hU, hsU, hUV⟩ := exists_isAffineOpen_mem_and_subset hsV
  exact ⟨U, hsU, hU, r, fun _ hx ↦ mem_rankLocus.mp (hUV hx rfl)⟩

end TauCeti.AlgebraicGeometry
