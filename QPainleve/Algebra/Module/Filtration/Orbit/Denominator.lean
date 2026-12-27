/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Orbit.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Cancellation of split denominators on a shifted filtration -/

public section

open Polynomial

/-- All products of unit-root factors act regularly if the action of X transports
membership in the direction selected by the sign of a nonzero shift. -/
theorem Submonoid.closure_X_sub_C_le_nonZeroSMulDivisors_of_shift
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R[X] M]
    [IsScalarTower R R[X] M] {P : ℤ → Submodule R M} {b : ℤ}
    (hpos : 0 < b → ∀ n x, x ∈ P n → (X : R[X]) • x ∈ P (n + b))
    (hneg : b < 0 → ∀ n x, (X : R[X]) • x ∈ P (n + b) → x ∈ P n)
    (ha : Antitone P) (hex : ⨆ n, P n = ⊤) (hs : ⨅ n, P n = ⊥) (hb : b ≠ 0) :
    Submonoid.closure (Set.range fun u : Rˣ ↦ X - C (u : R)) ≤ nonZeroSMulDivisors R[X] M := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨u, rfl⟩
  refine IsSMulRegular.mem_nonZeroSMulDivisors fun x y he ↦ ?_
  apply LinearMap.injective_sub_smul_of_one_sided_shift
    (T := Algebra.lsmul R R M (X : R[X])) hpos hneg ha hex hs hb u
  simpa only [sub_smul, ← Polynomial.algebraMap_eq, IsScalarTower.algebraMap_smul] using! he

namespace Module.End

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {D : Module.End R M} {P : ℤ → Submodule R M} {b : ℤ}

/-- A split polynomial with invertible roots acts injectively at a nonzero
shift. Neither distinctness nor pairwise separation of its roots is needed. -/
theorem injective_aeval_prod_X_sub_C_of_shift
    (hpos : 0 < b → ∀ s x, x ∈ P s → D x ∈ P (s + b))
    (hneg : b < 0 → ∀ s x, D x ∈ P (s + b) → x ∈ P s) (ha : Antitone P)
    (hex : ⨆ s, P s = ⊤) (hs : ⨅ s, P s = ⊥) (hb : b ≠ 0)
    (s : Finset ι) (u : ι → Rˣ) :
    Function.Injective (aeval D (∏ i ∈ s, (X - C (u i : R)))) := by
  let : Module R[X] M := Module.compHom M (aeval D).toRingHom
  let : IsScalarTower R R[X] M := IsScalarTower.of_algebraMap_smul fun r x ↦ by
    change aeval D (algebraMap R R[X] r) x = r • x
    rw [AlgHom.commutes]
    rfl
  have he (x : M) : (X : R[X]) • x = D x := by
    change aeval D X x = _
    rw [aeval_X]
  have h := Submonoid.closure_X_sub_C_le_nonZeroSMulDivisors_of_shift
    (by simpa only [he] using hpos) (by simpa only [he] using hneg) ha hex hs hb
  exact isSMulRegular_iff_mem_nonZeroSMulDivisors.mpr
    (h (Submonoid.prod_mem _ fun i _ ↦ Submonoid.subset_closure ⟨u i, rfl⟩))

end Module.End
