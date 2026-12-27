/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Set.Prod
import Mathlib.Data.Set.Function

/-! # Restricting dependent product equivalences to products of sets -/

public section

/-- Coordinatewise equivalences identifying prescribed subsets on a set
of indices identify the corresponding dependent products of sets. -/
theorem Equiv.bijOn_piCongrRight {ι : Type*} {V W : ι → Type*} (e : ∀ i, V i ≃ W i)
    (s : Set ι) (p : ∀ i, Set (V i)) (q : ∀ i, Set (W i))
    (h : ∀ i ∈ s, Set.BijOn (e i) (p i) (q i)) :
    Set.BijOn (Equiv.piCongrRight e) (s.pi p) (s.pi q) := by
  rw [← Equiv.image_eq_iff_bijOn]
  change Pi.map (fun i ↦ ⇑(e i)) '' s.pi p = _
  rw [Set.piMap_image_pi (fun i _ ↦ (e i).surjective)]
  exact Set.pi_congr rfl fun i hi ↦ ((e i).image_eq_iff_bijOn).mpr (h i hi)
