/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Approximation

/-!
# Comparing a vertical lattice with its translate

An invertible shift changes each lower bound by its degree. For the sum
of the original and shifted lattices it suffices to separate the finite
positions moving in opposite directions.
-/

public section

namespace QPainleve.ToricQConnection

section

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  {P : ι → ℤ → Submodule R M} {F : M ≃ₗ[R] M} {a : ι → ℤ}
  (hf : ∀ i k, (P i k).map F.toLinearMap = P i (k + a i))

include hf

/-- An empty collection of vertical conditions is allowed. -/
theorem map_iInf_shift (l : ι → ℤ) :
    (⨅ i, P i (l i)).map F.toLinearMap = ⨅ i, P i ((l + a) i) := by
  simp_rw [Pi.add_apply, ← hf]
  exact (Submodule.orderIsoMapComap F).map_iInf _

/-- The smaller lattice imposes the stronger bound at every label. -/
theorem inf_map_iInf_shift (ha : ∀ i, Antitone (P i)) (l : ι → ℤ) :
    (⨅ i, P i (l i)) ⊓ (⨅ i, P i (l i)).map F.toLinearMap =
      ⨅ i, P i (l i + max 0 (a i)) := by
  rw [map_iInf_shift hf, iInf_inf_iInf_eq_iInf_max_of_antitone ha l (l + a)]
  simp [add_max]

end

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {P : ι → ℤ → Submodule R M} {F : M ≃ₗ[R] M} {a : ι → ℤ}
  (hf : ∀ i k, (P i k).map F.toLinearMap = P i (k + a i))

/-- Translating two separated orbits by independent powers preserves separation. -/
theorem isUnit_sub_of_orbit_separation {q : Rˣ} {x y : R}
    (hs : ∀ k : ℤ, IsUnit (x - (↑(q ^ k) : R) * y)) (m n : ℤ) :
    IsUnit ((↑(q ^ m) : R) * x - (↑(q ^ n) : R) * y) := by
  have hh := (q ^ m).isUnit.mul (hs (n - m))
  rwa [mul_sub, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_sub_cancel] at hh

include hf

/-- For the larger lattice only opposite signs need disjoint orbits.
The formula applies to arbitrary integral degrees and orbit indices. -/
theorem sup_map_iInf_shift [Finite ι] (ha : ∀ i, Antitone (P i))
    {D : Module.End R M} {q : Rˣ} {ξ : ι → R} {b : ι → ℤ → ℤ}
    (hc : ∀ i k, ∀ x ∈ P i k, D x - ((↑(q ^ b i k) : R) * ξ i) • x ∈ P i (k + 1))
    (hs : ∀ i j, a i < 0 → 0 < a j → ∀ k : ℤ, IsUnit (ξ i - (↑(q ^ k) : R) * ξ j))
    (l : ι → ℤ) :
    (⨅ i, P i (l i)) ⊔ (⨅ i, P i (l i)).map F.toLinearMap =
      ⨅ i, P i (l i + min 0 (a i)) := by
  rw [map_iInf_shift hf, Module.End.sup_iInf_eq_iInf_min ha hc l (l + a)]
  · simp [add_min]
  · intro i j m hm n hn
    simp only [Set.mem_Ico, Pi.add_apply] at hm hn
    exact isUnit_sub_of_orbit_separation (hs i j (by omega) (by omega)) _ _

/-- For a signed elementary modification only the shifted centers must be separated.
At bound zero there is one
crossing degree per sign, -1 and 0. Thus only the differences ξᵢ − ξⱼ between
negative and positive labels are needed. -/
theorem sup_map_iInf_signed [Finite ι] (ha : ∀ i, Antitone (P i))
    (hsign : ∀ i, a i = 1 ∨ a i = -1)
    {D : Module.End R M} {q : Rˣ} {ξ : ι → R}
    (hc : ∀ i k, ∀ x ∈ P i k,
      D x - ((↑(q ^ ((1 - a i) / 2 - a i * k)) : R) * ξ i) • x ∈ P i (k + 1))
    (l : ι → ℤ)
    (hs : ∀ i j, a i = -1 → a j = 1 →
      IsUnit ((↑(q ^ l i) : R) * ξ i - (↑(q ^ (-l j)) : R) * ξ j)) :
    (⨅ i, P i (l i)) ⊔ (⨅ i, P i (l i)).map F.toLinearMap =
      ⨅ i, P i (l i + min 0 (a i)) := by
  rw [map_iInf_shift hf, Module.End.sup_iInf_eq_iInf_min ha hc l (l + a)]
  · simp [add_min]
  · intro i j m hm n hn
    simp only [Set.mem_Ico, Pi.add_apply] at hm hn
    have si := hsign i
    have sj := hsign j
    have hi : a i = -1 := by omega
    have hj : a j = 1 := by omega
    have hm' : (1 - a i) / 2 - a i * m = l i := by rw [hi]; omega
    have hn' : (1 - a j) / 2 - a j * n = -l j := by rw [hj]; omega
    rw [hm', hn']
    exact hs i j hi hj

end QPainleve.ToricQConnection
