/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.FittingIdeal.Kernel.Flag.Equality
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Rank.BaseChange
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.BaseChange
import QPainleve.RingTheory.Pure.Basic

/-! # The ideal matching two scalar flags by a line of solutions -/

public section

open Function Module Submodule TauCeti TensorProduct

universe u

namespace LinearMap

variable {R M N V W : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Projective R M] [Projective R N]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (d : M →ₗ[R] N) (b : M →ₗ[R] V →ₗ[R] W) (S : Type u) [CommRing S] [Algebra R S]
    {n : ℕ} {T : Module.End R V} {T' : Module.End R W} {c c' : Fin n → R}
    {r : Fin n → ℕ} {F : Fin (n + 1) → Submodule R V} {G : Fin (n + 1) → Submodule R W}

/-- For flags from zero to the whole module with the same multiplicities,
the augmented equations identify all stages. The operators and the scalars
on the two flags may be different. The geometric hypothesis is injectivity
of each nonzero solution on the ambient module. -/
theorem fittingIdeal_sup_inclusionRelations_le_ker_iff_of_isScalarFlag
    (H : IsScalarFlag T c r ⊥ ⊤ F) (H' : IsScalarFlag T' c' r ⊥ ⊤ G)
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
      [IsScalarTower R S K], finrank K (ker (d.baseChange K)) ≤ 1)
    (hb : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
      [IsScalarTower R S K], ∀ x ∈ ker (d.baseChange K), x ≠ 0 →
        Injective (b.baseChange₂ K x)) :
    fittingIdeal R (Dual R M ⧸ (range d.dualMap ⊔ ⨆ j, b.inclusionRelations (F j) (G j))) 0 ≤
      RingHom.ker (algebraMap R S) ↔
      fittingIdeal R (Dual R M ⧸ range d.dualMap) 0 ≤ RingHom.ker (algebraMap R S) ∧
        ∀ j, map₂ (b.baseChange₂ S) (ker (d.baseChange S)) ((F j).baseChange S) =
          (G j).baseChange S := by
  have := H'.projective_quotient
  have hfin (j) : Module.Finite S ((G j).baseChange S) := by
    have := (H'.finite_projective_rankAtStalk j).1
    exact Module.Finite.range _
  refine d.fittingIdeal_sup_inclusionRelations_le_ker_iff_map₂_eq S hd
    (V := fun _ ↦ V) (W := fun _ ↦ W) (fun _ ↦ b) F G ?_
  intro K _ _ _ _ _ x hx hn j
  refine ⟨(hb K x hx hn).comp (injective_subtype _), ?_⟩
  rw [H.finrank_baseChange K j (fun _ ↦ H.injective_lTensor_subtype ?_ j),
    H'.finrank_baseChange K j (fun _ ↦ H'.injective_lTensor_subtype ?_ j)]
  all_goals
    exact (isPure_subtype_restrictScalars_of_flat_quotient _ (R := R)).lTensor_injective K

end LinearMap
