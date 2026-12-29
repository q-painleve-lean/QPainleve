/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.SnakeLemma
public import QPainleve.LinearAlgebra.Quotient.Pi
import QPainleve.LinearAlgebra.Quotient.Diagonal.Induced

/-!
# Additivity of the diagonal index

For any family of subspaces the diagonal on a short exact sequence uses the
inverse image family on the left and the direct image family on the right.
The kernel and cokernel on both ends are finite as soon as the middle has
finite kernel and cokernel and the right hand intersection is finite.
-/

public section

open LinearMap Module Function

namespace Submodule

section DivisionRing

variable {ι K L M N : Type*} [DivisionRing K]
    [AddCommGroup L] [Module K L] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {f : L →ₗ[K] M} {g : M →ₗ[K] N}
    (P : ι → Submodule K M)

/-- Pulling a family back along an injection preserves finiteness of the intersection. -/
theorem finiteDimensional_ker_pi_mkQ_comap (hf : Injective f)
    [FiniteDimensional K (ker (LinearMap.pi fun i ↦ mkQ (P i)))] :
    FiniteDimensional K (ker (LinearMap.pi fun i ↦ mkQ ((P i).comap f))) :=
  finiteDimensional_ker₁_of_finiteDimensional_ker₂ hf
    (show (LinearMap.piMap fun i ↦ mapQ ((P i).comap f) (P i) f le_rfl) ∘ₗ
      (LinearMap.pi fun i ↦ mkQ ((P i).comap f)) = (LinearMap.pi fun i ↦ mkQ (P i)) ∘ₗ f from rfl)

/-- Pushing a family along a surjection preserves finiteness of the diagonal cokernel. -/
theorem finiteDimensional_coker_pi_mkQ_map (hg : Surjective g)
    [FiniteDimensional K ((∀ i, M ⧸ P i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ mkQ (P i)))] :
    FiniteDimensional K ((∀ i, N ⧸ (P i).map g) ⧸
      LinearMap.range (LinearMap.pi fun i ↦ mkQ ((P i).map g))) := by
  exact finiteDimensional_coker₃_of_finiteDimensional_coker₂
    (surjective_piMap_mapQ_map P (fun _ ↦ hg))
    (show (LinearMap.piMap fun i ↦ mapQ (P i) ((P i).map g) g (le_comap_map _ _)) ∘ₗ
      (LinearMap.pi fun i ↦ mkQ (P i)) = (LinearMap.pi fun i ↦ mkQ ((P i).map g)) ∘ₗ g from rfl)

/-- A linear equivalence matching the steps transports both finite defects and
the index of the diagonal, with no restriction on the size of the family. -/
theorem finiteDimensional_and_index_pi_mkQ_of_equiv (e : N ≃ₗ[K] M) {Q : ι → Submodule K N}
    (hq : ∀ i, Q i = (P i).comap e.toLinearMap)
    [FiniteDimensional K (ker (LinearMap.pi fun i ↦ (P i).mkQ))]
    [FiniteDimensional K ((∀ i, M ⧸ P i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ (P i).mkQ))] :
    FiniteDimensional K (ker (LinearMap.pi fun i ↦ (Q i).mkQ)) ∧
    FiniteDimensional K ((∀ i, N ⧸ Q i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ (Q i).mkQ)) ∧
    (LinearMap.pi fun i ↦ (Q i).mkQ).index = (LinearMap.pi fun i ↦ (P i).mkQ).index := by
  refine ⟨?_, ?_, ?_⟩
  · rw [funext hq]
    exact finiteDimensional_ker_pi_mkQ_comap P e.injective
  · have hm (i) : Q i = (P i).map e.symm.toLinearMap :=
      (hq i).trans ((P i).map_equiv_eq_comap_symm e.symm).symm
    rw [funext hm]
    exact finiteDimensional_coker_pi_mkQ_map P (g := e.symm.toLinearMap) e.symm.surjective
  · rw [funext hq]
    exact index_pi_mkQ_comap_equiv P e

end DivisionRing

variable {ι K L M N : Type*} [Field K]
    [AddCommGroup L] [Module K L] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {f : L →ₗ[K] M} {g : M →ₗ[K] N}
    (P : ι → Submodule K M)

local notation "D" => (LinearMap.pi fun i ↦ mkQ (P i))
local notation "A" => (LinearMap.pi fun i ↦ mkQ (comap f (P i)))
local notation "B" => (LinearMap.pi fun i ↦ mkQ (map g (P i)))

private theorem quotientRows (he : Exact f g) (hg : Surjective g) :
    ∃ (a : (∀ i, L ⧸ (P i).comap f) →ₗ[K] ∀ i, M ⧸ P i)
      (b : (∀ i, M ⧸ P i) →ₗ[K] ∀ i, N ⧸ (P i).map g),
      Exact a b ∧ Injective a ∧ Surjective b ∧ a ∘ₗ A = D ∘ₗ f ∧ b ∘ₗ D = B ∘ₗ g := by
  let a := LinearMap.piMap fun i ↦ mapQ ((P i).comap f) (P i) f le_rfl
  let b := LinearMap.piMap fun i ↦ mapQ (P i) ((P i).map g) g (le_comap_map _ _)
  exact ⟨a, b, exact_piMap_mapQ P (fun _ ↦ he), injective_piMap_mapQ_comap P (fun _ ↦ f),
    surjective_piMap_mapQ_map P (fun _ ↦ hg), rfl, rfl⟩

/-- On a short exact sequence there is no index correction for the induced
families. The two outer diagonals may have infinite dimensional targets. -/
theorem index_pi_mkQ_of_exact (he : Exact f g) (hf : Injective f) (hg : Surjective g)
    [FiniteDimensional K (ker A)] [FiniteDimensional K (ker B)]
    [FiniteDimensional K ((∀ i, L ⧸ (P i).comap f) ⧸ LinearMap.range A)]
    [FiniteDimensional K ((∀ i, N ⧸ (P i).map g) ⧸ LinearMap.range B)] :
    (D).index = (A).index + (B).index := by
  obtain ⟨a, b, h, ha, hb, h₁, h₂⟩ := quotientRows P he hg
  exact index_eq_add_of_exact he h hf hg ha hb h₁ h₂

/-- With finite middle diagonal, the only missing finiteness conditions
on the ends are equivalent by the connecting homomorphism. -/
theorem finite_cokernel_iff_finite_kernel_pi_mkQ (he : Exact f g)
    (hg : Surjective g)
    [FiniteDimensional K (ker D)] [FiniteDimensional K ((∀ i, M ⧸ P i) ⧸ LinearMap.range D)] :
    FiniteDimensional K ((∀ i, L ⧸ (P i).comap f) ⧸ LinearMap.range A) ↔
      FiniteDimensional K (ker B) := by
  obtain ⟨a, b, hab, ha, _, h₁, h₂⟩ := quotientRows P he hg
  exact ⟨fun _ ↦ finiteDimensional_ker₃_of_finiteDimensional_ker₂_coker₁ he hab hg ha h₁ h₂,
    fun _ ↦ finiteDimensional_coker₁_of_finiteDimensional_ker₃_coker₂ he hab hg ha h₁ h₂⟩

/-- Finiteness of the outer diagonals from the middle one. The additional
assumption on the right kernel is necessary in infinite dimension. -/
theorem finite_pi_mkQ_of_exact (he : Exact f g) (hf : Injective f) (hg : Surjective g)
    [FiniteDimensional K (ker D)] [FiniteDimensional K ((∀ i, M ⧸ P i) ⧸ LinearMap.range D)]
    [FiniteDimensional K (ker B)] :
    FiniteDimensional K (ker A) ∧
    FiniteDimensional K ((∀ i, L ⧸ (P i).comap f) ⧸ LinearMap.range A) ∧
    FiniteDimensional K ((∀ i, N ⧸ (P i).map g) ⧸ LinearMap.range B) := by
  exact ⟨finiteDimensional_ker_pi_mkQ_comap P hf,
    (finite_cokernel_iff_finite_kernel_pi_mkQ P he hg).mpr inferInstance,
    finiteDimensional_coker_pi_mkQ_map P hg⟩

end Submodule
