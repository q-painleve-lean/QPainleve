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

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : ℤ → Submodule R M} {Q : ℤ → Submodule R N}
    (f : M →ₗ[R] N)

/-- If the image lies in all steps up to a given cut, injectivity on
the grades strictly below the cut forces membership there. No condition
on the target filtration is needed. -/
theorem mem_of_injective_grades (ha : Antitone P) (hex : ⨆ n, P n = ⊤)
    (h : ∀ n, P n ≤ (Q n).comap f) {c : ℤ}
    (hg : ∀ j < c, Injective (Subquotient.map f (h j) (h (j + 1))))
    {x : M} (hx : ∀ n ≤ c, f x ∈ Q n) : x ∈ P c := by
  by_contra hn
  obtain ⟨m, hm⟩ := (mem_iSup_of_directed _ ha.directed_le (x := x)).mp
    (by rw [hex]; exact mem_top)
  obtain ⟨j, _, hjc, hj⟩ := TauCeti.exists_hasFiltrationJump_of_mem_of_notMem ha hm hn
  exact hj.notMem_add_one ((Subquotient.map_injective_iff ..).mp (hg j hjc)
    ⟨hj.mem, hx _ (Int.add_one_le_of_lt hjc)⟩)

/-- If every grade map is injective, then a kernel element lies in all
steps. Only the source has to be exhaustive and decreasing. -/
theorem ker_le_iInf_of_injective_grades (ha : Antitone P)
    (hex : ⨆ n, P n = ⊤)
    (h : ∀ n, P n ≤ (Q n).comap f)
    (hg : ∀ n, Injective (Subquotient.map f (h n) (h (n + 1)))) :
    ker f ≤ ⨅ n, P n := by
  refine le_iInf fun n x hx ↦ ?_
  exact f.mem_of_injective_grades ha hex h (fun j _ ↦ hg j) fun j _ ↦ by
    rw [mem_ker.mp hx]
    exact zero_mem _

variable {ι K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddCommGroup W]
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
  refine eq_bot_iff.mpr (le_trans ?_ hs.le)
  refine le_iInf fun i ↦ g.ker_le_iInf_of_injective_grades (ha i) (hex i) (h i) ?_
  intro n
  have hsur : Surjective (Subquotient.map g (h i n) (h i (n + 1))) := by
    rw [Subquotient.map_surjective_iff, hm]
    exact le_sup_left
  have := hf i n
  have := Module.Finite.of_surjective _ hsur
  exact (injective_iff_surjective_of_finrank_eq_finrank (hd i n)).mpr hsur

end LinearMap
