/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.Algebra.Module.Filtration.Jump
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Detecting injectivity on a jointly separated family of filtrations -/

public section

open Submodule Module Function

namespace LinearMap

variable {ι R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : ι → ℤ → Submodule R M} {Q : ι → ℤ → Submodule R N}
    (f : M →ₗ[R] N)

/-- If every grade map is injective, then a kernel element lies in all
steps. Only the source has to be exhaustive and decreasing. -/
theorem ker_le_iInf_of_injective_grades (ha : ∀ i, Antitone (P i))
    (hex : ∀ i, ⨆ n, P i n = ⊤)
    (h : ∀ i n, P i n ≤ (Q i n).comap f)
    (hg : ∀ i n, Injective (Subquotient.map f (h i n) (h i (n + 1)))) :
    ker f ≤ ⨅ i, ⨅ n, P i n := by
  refine le_iInf fun i ↦ le_iInf fun n x hx ↦ ?_
  by_contra hn
  obtain ⟨m, hm⟩ := (mem_iSup_of_directed _ (ha i).directed_le (x := x)).mp
    (by rw [hex]; exact mem_top)
  obtain ⟨j, _, _, hj⟩ := TauCeti.exists_hasFiltrationJump_of_mem_of_notMem (ha i) hm hn
  exact hj.notMem_add_one ((Subquotient.map_injective_iff ..).mp (hg i j)
    ⟨hj.mem, show f x ∈ Q i (j + 1) by rw [mem_ker.mp hx]; exact zero_mem _⟩)

variable {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] {F : ι → ℤ → Submodule K V} {G : ι → ℤ → Submodule K W}

/-- Joint separation suffices to promote surjectivity on each step
and equal finite grade dimensions to injectivity on the ambient space. -/
theorem injective_of_map_steps_eq (g : V →ₗ[K] W) (ha : ∀ i, Antitone (F i))
    (hex : ∀ i, ⨆ n, F i n = ⊤) (hs : (⨅ i, ⨅ n, F i n) = ⊥)
    (hm : ∀ i n, (F i n).map g = G i n)
    (hf : ∀ i n, FiniteDimensional K ((F i n).Subquotient (F i (n + 1))))
    (hd : ∀ i n, finrank K ((F i n).Subquotient (F i (n + 1))) =
      finrank K ((G i n).Subquotient (G i (n + 1)))) : Injective g := by
  have h (i : ι) (n : ℤ) := map_le_iff_le_comap.mp (hm i n).le
  rw [← ker_eq_bot]
  refine eq_bot_iff.mpr ((g.ker_le_iInf_of_injective_grades ha hex h ?_).trans hs.le)
  intro i n
  have hsur : Surjective (Subquotient.map g (h i n) (h i (n + 1))) := by
    rw [Subquotient.map_surjective_iff, hm]
    exact le_sup_left
  have := hf i n
  have := Module.Finite.of_surjective _ hsur
  exact (injective_iff_surjective_of_finrank_eq_finrank (hd i n)).mpr hsur

end LinearMap
