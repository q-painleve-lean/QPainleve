/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Weight.Coefficient.Basic
public import QPainleve.LinearAlgebra.Dual.BaseChange
public import QPainleve.ToricQConnection.Filtration.Weight.ScalarExtension
public import TauCeti.LinearAlgebra.TensorProduct.Subquotient
import QPainleve.Algebra.Module.Filtration.Coefficient.BaseChange

/-! # Recomputing weight coefficients after arbitrary base change -/

public section

open TensorProduct Submodule

namespace QPainleve.ToricQConnection.HasWeightFiltration

universe w

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {ι Λ : Type*} [Fintype ι] {L : Λ → Type*}
    [∀ l, AddCommMonoid (L l)] [∀ l, Module R (L l)]
    {a : ∀ l, L l →ₗ[R] Module.End R M} {wgt : Λ → ι → ℤ}
    {β : ι → Λ} {p : ∀ i, L (β i) →ₗ[R] R}
    {d : ι → ℤ} {q : Rˣ} {P : ι → ℤ → Submodule R M}
    (H : HasWeightFiltration.{w} a wgt β p d q P)
    (i : ι) (hp : Function.Bijective (p i)) (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))

/-- The intrinsic coefficient recomputed after any scalar extension
is its scalar extension followed by the canonical equivalence on grades. -/
theorem coefficient_baseChange (S : Type w) [CommRing S] [Algebra R S] (s : ℤ) :
    (H.baseChange S).coefficient i (Module.Dual.bijective_baseChange hp S)
        (fun n hn ↦ Units.isUnit_pow_sub_one_map (q := (q : R)) n (hq n hn) (algebraMap R S)) s =
      (baseChangeSubquotientEquiv ((H.injective i s).lTensor_injective S)
        (.inl (H.antitone i (show s ≤ s + 1 by omega)))).toLinearMap ∘ₗ
          (H.coefficient i hp hq s).baseChange S := by
  rw [H.coefficient_def]
  apply Module.End.eq_baseChange_filtrationCoeff
  · intro x
    exact (H.baseChange S).coefficient_apply_coe i _ _ s
      ⟨_, tmul_mem_baseChange_of_mem (1 : S) x.property⟩
  · intro x
    let b := (LinearEquiv.ofBijective (p i) hp).symm 1
    have hb : p i b = 1 := (LinearEquiv.ofBijective (p i) hp).apply_symm_apply _
    have he := (H.baseChange S).coefficient_apply_boundary i
      (Module.Dual.bijective_baseChange hp S)
      (fun n hn ↦ Units.isUnit_pow_sub_one_map (q := (q : R)) n (hq n hn) (algebraMap R S))
      s (1 ⊗ₜ[R] b) (1 ⊗ₜ[R] x)
    simpa only [LinearMap.baseChange₂_tmul_tmul, one_mul, Module.Dual.baseChange_apply_tmul,
      hb, one_smul, ← map_zpow, Units.coe_map] using! he

end QPainleve.ToricQConnection.HasWeightFiltration
