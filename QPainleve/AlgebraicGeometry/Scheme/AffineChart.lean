/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme

/-! # Testing open sets on affine charts -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/-- Two open subsets coincide if the same affine charts land in them. -/
theorem eq_of_forall_range_subset_iff {X : Scheme.{u}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V)
    (h : ∀ (R : CommRingCat.{u}) (j : Spec R ⟶ X) [IsOpenImmersion j],
      Set.range j ⊆ U ↔ Set.range j ⊆ V) : U = V := by
  have aux {A B : Set X} (ha : IsOpen A)
      (hab : ∀ (R : CommRingCat.{u}) (j : Spec R ⟶ X) [IsOpenImmersion j],
        Set.range j ⊆ A → Set.range j ⊆ B) : A ⊆ B := by
    intro x hx
    obtain ⟨W, hW, hx, hw⟩ :=
      exists_isAffineOpen_mem_and_subset (show x ∈ (⟨A, ha⟩ : X.Opens) from hx)
    have h' := hab _ hW.fromSpec
    rw [hW.range_fromSpec] at h'
    exact h' hw hx
  exact Set.Subset.antisymm (aux hU fun R j _ ↦ (h R j).mp) (aux hV fun R j _ ↦ (h R j).mpr)

end AlgebraicGeometry.Scheme
