/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Submodule.PolynomialDenominators
import QPainleve.Algebra.Module.Filtration.Grade.Interval

/-! # Polynomial denominators with unit constant term from finite grades -/

public section

open Module

/-- If an operator acts surjectively on each interval ending at the cut,
finite generation of the lower grades suffices to clear denominators.
-/
theorem Submodule.hasPolynomialDenominators_of_finite_grades
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {F : ℤ → Submodule R M} {T : End R M} {r : ℤ} (ha : Antitone F) (hex : ⨆ j, F j = ⊤)
    (ht : ∀ j, j ≤ r → (F j).map T ≤ F j ∧ F j ≤ (F j).map T ⊔ F r)
    (hf : ∀ j, j < r → Module.Finite R ((F j).Subquotient (F (j + 1)))) :
    (F r).HasPolynomialDenominators T := by
  refine hasPolynomialDenominators_of_finite_subquotient
    (map_le_iff_le_comap.mp (ht r le_rfl).1) fun x ↦ ?_
  obtain ⟨j, hx⟩ := (mem_iSup_of_directed F ha.directed_le (x := x)).mp
    (by rw [hex]; exact mem_top)
  have he := ht (min j r) (min_le_right j r)
  refine ⟨F (min j r), ha (min_le_left j r) hx, map_le_iff_le_comap.mp he.1,
    he.2, ?_⟩
  exact finite_filtrationInterval (fun _ _ _ ↦ ha (by omega)) (min_le_right j r)
    (fun k _ hk ↦ hf k hk)
