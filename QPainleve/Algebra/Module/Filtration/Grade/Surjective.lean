/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.Algebra.Module.Filtration.Jump

/-! # Lifting modulo a filtration step from surjectivity on lower grades -/

public section

open Submodule Function

namespace LinearMap

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : ℤ → Submodule R M} {Q : ℤ → Submodule R N}
    (f : M →ₗ[R] N)

/-- If all lower grade maps are surjective then every element can be
lifted modulo the chosen step. Only the target needs to be exhaustive. -/
theorem range_sup_eq_top_of_surjective_grades (ha : Antitone Q) (hex : ⨆ n, Q n = ⊤)
    (h : ∀ n, P n ≤ (Q n).comap f) {c : ℤ}
    (hg : ∀ j < c, Surjective (Subquotient.map f (h j) (h (j + 1)))) :
    range f ⊔ Q c = ⊤ := by
  let F (i : ℤ) := range f ⊔ Q i
  have hm : Antitone F := fun _ _ he ↦ sup_le_sup_left (ha he) _
  apply top_unique
  rw [← hex]
  refine iSup_le fun n y hy ↦ ?_
  by_contra hn
  obtain ⟨j, _, hjc, hj⟩ := TauCeti.exists_hasFiltrationJump_of_mem_of_notMem hm
    (show y ∈ F n from (show Q n ≤ F n from le_sup_right) hy) hn
  have hs := (Subquotient.map_surjective_iff ..).mp (hg j hjc)
  have he : F j ≤ F (j + 1) :=
    sup_le le_sup_left (hs.trans (sup_le_sup (map_le_range ..) le_rfl))
  exact hj.notMem_add_one (he hj.mem)

end LinearMap
