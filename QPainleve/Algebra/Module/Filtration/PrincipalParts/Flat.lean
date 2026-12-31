/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Flat.Directed
public import QPainleve.Algebra.Module.Filtration.Grade.Interval
public import TauCeti.RingTheory.Pure.Basic
public import QPainleve.Algebra.Module.Filtration.Grade.Lattice

/-!
# Flat principal parts

Flat grades suffice for flatness of each principal-parts module,
even when the successive extensions do not split.
-/

public section

open Module LinearMap

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

section

variable {A : Type*} [Ring A] [SMul R A] [Module A M] [IsScalarTower R A M]
    {F : ℤ → Submodule A M} (ha : Antitone F)

variable (hex : ⨆ j, F j = ⊤) {c : ℤ}
    (hp : ∀ j < c, Module.Flat R ((F j).Subquotient (F (j + 1))))

include ha hex hp in
/-- Principal parts are flat if all earlier grades are flat. -/
theorem flat_quotient_of_flat_grades : Module.Flat R (M ⧸ F c) := by
  refine flat_quotient_of_directed (F c) ha.directed_le hex fun j ↦ ?_
  rcases le_total j c with hj | hj
  · exact flat_filtrationInterval (fun _ _ _ ↦ ha (by omega)) hj fun k _ ↦ hp k
  · have := Subquotient.subsingleton_iff.mpr (ha hj)
    infer_instance

/-- For an exhaustive decreasing filtration shifted by lattice characters in a primitive
direction, flatness of the initial grade gives flat principal parts at every cut. -/
theorem flat_quotient_of_lattice_shifts {N : Type*} [AddCommGroup N] {v : N}
    (ha : Antitone F) (hex : ⨆ j, F j = ⊤)
    (ht : ∀ m : Dual ℤ N, ∃ T : M ≃ₗ[A] M, ∀ n, (F n).map T.toLinearMap = F (n + m v))
    (h : ∃ d : Dual ℤ N, d v = 1) [Module.Flat R ((F 0).Subquotient (F 1))] :
    Module.Flat R (M ⧸ F c) := by
  refine flat_quotient_of_flat_grades ha hex fun n _ ↦ ?_
  obtain ⟨e⟩ := nonempty_gradeEquiv_of_lattice_shifts ht h n
  exact Module.Flat.of_linearEquiv (e.symm.restrictScalars R)

end

variable {F : ℤ → Submodule R M} (ha : Antitone F) (hex : ⨆ j, F j = ⊤) {c : ℤ}
    (hp : ∀ j < c, Module.Flat R ((F j).Subquotient (F (j + 1))))

include ha hex hp in
/-- Every step with flat earlier grades embeds universally. -/
theorem isPure_subtype_of_flat_grades : (F c).subtype.IsPure := by
  have := flat_quotient_of_flat_grades ha hex hp
  exact isPure_of_exact_of_flat (F c).subtype_injective (exact_subtype_mkQ _) (F c).mkQ_surjective

end Submodule
