/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.FinitePresentation
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine

/-! # Finite generation along the support of an ideal sheaf -/

public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- Finite generation near every point of the support suffices for finite generation
on every affine open. Off the support the ideal is the unit ideal. -/
theorem fg_ideal_of_locally_fg_on_support
    (hI : ∀ x ∈ I.support, ∃ U : X.affineOpens, x ∈ U.val ∧ (I.ideal U).FG)
    (U : X.affineOpens) : (I.ideal U).FG := by
  refine I.fg_ideal_of_forall_exists_fg (fun x ↦ ?_) U
  by_cases hx : x ∈ I.support
  · exact hI x hx
  obtain ⟨V, hV, hxV, hv⟩ := exists_isAffineOpen_mem_and_subset (U := I.support.compl) hx
  refine ⟨⟨V, hV⟩, hxV, ?_⟩
  have he := I.subschemeι.ker_ideal_eq_top_of_disjoint_support hV (by
    rw [I.ker_subschemeι]
    exact Set.disjoint_left.mpr fun _ hy ↦ hv hy)
  rw [I.ker_subschemeι] at he
  rw [he]
  exact Ideal.fg_top _

end AlgebraicGeometry.Scheme.IdealSheafData
