/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Weight.Basic
public import QPainleve.Algebra.Module.Filtration.Coefficient.Basic
public import QPainleve.Algebra.Ring.Units

/-!
# Intrinsic affine coefficients at a boundary

An invertible evaluation gives the normalized operator at one label.
The coefficient satisfies the eigenvalue identity for every section
of that weight. No generator is required for the other weight modules.
-/

public noncomputable section

open Submodule Module.End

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

local notation "ev" => LinearEquiv.ofBijective (p i) hp
local notation "unitSection" => LinearEquiv.symm ev 1
local notation "sep" => Units.isUnit_zpow_sub_zpow_of_lt hq

include H in
/-- The normalized boundary operator acts geometrically on successive grades. -/
theorem normalized_scalar (n : ℤ) (x : M) (hx : x ∈ P i n) :
    a (β i) unitSection x - (↑(q ^ n) : R) • x ∈ P i (n + 1) :=
  (scalar_iff_normalized _ ev _ _ _).mp (H.scalar i n x hx)

/-- The coefficient of degree s, defined by the evaluation isomorphism
at i without a simultaneous trivialization. -/
def coefficient (s : ℤ) : M →ₗ[R] (P i s).Subquotient (P i (s + 1)) :=
  filtrationCoeff (H.antitone i) (H.exhaustive i)
    (fun n _ ↦ H.normalized_scalar i hp n) (sep s)

/-- Comparison with the coefficient of the normalized operator. -/
theorem coefficient_def (s : ℤ) :
    H.coefficient i hp hq s = filtrationCoeff (H.antitone i) (H.exhaustive i)
      (fun n _ ↦ H.normalized_scalar i hp n) (sep s) := by rfl

@[simp] theorem coefficient_apply_coe (s : ℤ) (x : P i s) :
    H.coefficient i hp hq s x.val = Submodule.Quotient.mk x := by
  rw [coefficient, filtrationCoeff_apply_coe]

/-- Every section of the boundary weight acts on the coefficient through
its evaluation times the prescribed power of q. -/
@[simp] theorem coefficient_apply_boundary (s : ℤ) (b : L (β i)) (x : M) :
    H.coefficient i hp hq s (a (β i) b x) =
      (p i b * ↑(q ^ s)) • H.coefficient i hp hq s x := by
  have he : b = p i b • unitSection := by
    apply (ev).injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    rfl
  conv_lhs => rw [he]
  rw [map_smul, LinearMap.smul_apply, map_smul, mul_smul, coefficient, filtrationCoeff_apply_end]

/-- The projection on the given step and equivariance for boundary
sections characterize the coefficient on the entire module. -/
theorem eq_coefficient_iff (s : ℤ) (f : M →ₗ[R] (P i s).Subquotient (P i (s + 1))) :
    f = H.coefficient i hp hq s ↔
      (∀ x : P i s, f x.val = Submodule.Quotient.mk x) ∧
        ∀ b : L (β i), ∀ x, f (a (β i) b x) = (p i b * ↑(q ^ s)) • f x := by
  constructor
  · rintro rfl
    exact ⟨H.coefficient_apply_coe i hp hq s, H.coefficient_apply_boundary i hp hq s⟩
  rintro ⟨hf, he⟩
  have hu : p i unitSection = 1 := (ev).apply_symm_apply 1
  apply eq_of_apply_eq_smul_of_eqOn_filtration (H.antitone i) (H.exhaustive i)
    (sep s) (fun n _ ↦ H.normalized_scalar i hp n)
  · simpa only [hu, one_mul] using he unitSection
  · simpa only [hu, one_mul] using H.coefficient_apply_boundary i hp hq s unitSection
  · intro x hx
    exact (hf ⟨x, hx⟩).trans (H.coefficient_apply_coe i hp hq s ⟨x, hx⟩).symm

/-- Coefficients below any bound detect the corresponding step on the
whole module. No lower bound needs to be supplied. -/
theorem mem_iff_coefficient_eq_zero (s : ℤ) (x : M) :
    x ∈ P i s ↔ ∀ n < s, H.coefficient i hp hq n x = 0 := by
  constructor
  · intro hx n hn
    rw [coefficient, filtrationCoeff_eq_zero_iff _ _ _ _ (H.antitone i hn.le hx)]
    exact H.antitone i (Int.add_one_le_of_lt hn) hx
  · intro hz
    obtain ⟨l, hl⟩ := (Submodule.mem_iSup_of_directed _ (H.antitone i).directed_le).mp
      (show x ∈ ⨆ n, P i n by rw [H.exhaustive]; trivial)
    exact (mem_iff_forall_filtrationCoeff_eq_zero (H.antitone i) (H.exhaustive i)
      (fun n _ ↦ H.normalized_scalar i hp n) (fun n _ ↦ sep n) hl).mpr fun n hn ↦ hz n hn.2

/-- Each coefficient is onto, already on its defining step. -/
theorem coefficient_surjective (s : ℤ) : Function.Surjective (H.coefficient i hp hq s) := by
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨x, H.coefficient_apply_coe i hp hq s x⟩

/-- At a separated label, equality of all coefficients detects equality
in the ambient module. -/
theorem ext_of_coefficient (hsep : ⨅ n, P i n = ⊥)
    {x y : M} (h : ∀ s, H.coefficient i hp hq s x = H.coefficient i hp hq s y) : x = y := by
  rw [← sub_eq_zero, ← Submodule.mem_bot (R := R), ← hsep, mem_iInf]
  intro s
  rw [H.mem_iff_coefficient_eq_zero i hp hq]
  intro n _
  rw [map_sub, h, sub_self]

end QPainleve.ToricQConnection.HasWeightFiltration
