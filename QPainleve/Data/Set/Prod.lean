/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Prod

/-! # Bijections of dependent products of sets -/

public section

namespace Set

/-- Coordinatewise bijections restrict to a bijection of the corresponding products.
The index type may be infinite and the factors may be empty. -/
theorem BijOn.piMap {ι : Type*} {α β : ι → Type*} {f : ∀ i, α i → β i}
    {s : ∀ i, Set (α i)} {t : ∀ i, Set (β i)} (h : ∀ i, BijOn (f i) (s i) (t i)) :
    BijOn (Pi.map f) (univ.pi s) (univ.pi t) := by
  have he : Pi.map f '' univ.pi s = univ.pi t := by
    rw [piMap_image_univ_pi, show (fun i ↦ f i '' s i) = t from funext fun i ↦ (h i).image_eq]
  rw [← he]
  exact InjOn.bijOn_image fun _ hx _ hy hxy ↦ funext fun i ↦
    (h i).injOn (hx i trivial) (hy i trivial) (congrFun hxy i)

end Set
