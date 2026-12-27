/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.ChartRecurrence
public import QPainleve.Algebra.Module.Filtration.Truncation

/-! # Finite presentations of truncated toric charts -/

public noncomputable section

open Submodule TensorProduct

namespace QPainleve.ToricQConnection.Filtration

section
variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
  {F : ι → ℤ → Submodule R M} {b : ι → ℤ} {T : M ≃ₗ[R] M}
  (ha : ∀ i, Antitone (F i)) (ht : ∀ i s, (F i s).map T.toLinearMap = F i (s + b i))

local notation "U" => fun n ↦ intersectionStep F (poleBound b n)
local notation "H" => (⨆ n, intersectionStep F (poleBound b n))

include ht ha in
/-- The parameter takes the nth pole window into the next. -/
theorem map_poleBound_le_succ (n : ℕ) :
    (U n).map T.toLinearMap ≤ U (n + 1) := by
  dsimp only
  rw [map_intersectionStep ht, poleBound_succ]
  exact antitone_intersectionStep F ha (add_le_add_right inf_le_left _)

include ht ha in
/-- Division by the parameter lowers the pole bound on the chart. -/
theorem iSup_inf_comap_poleBound (n : ℕ) :
    H ⊓ (U (n + 1)).comap T.toLinearMap = U n := by
  refine le_antisymm ?_ (le_inf (le_iSup U n)
    (map_le_iff_le_comap.mp (map_poleBound_le_succ ha ht n)))
  rintro x ⟨hx, hx'⟩
  apply (mem_poleBound_succ_shift_iff ha ht _ n).mp hx'
  intro i hi
  refine (show H ≤ F i 0 from iSup_le fun j ↦ ?_) hx
  simpa [min_eq_right hi.le] using intersectionStep_le F (h := poleBound b j) i

include ht ha in
/-- The relations at precision k visible in window n+k form the translate
of the nth window. -/
theorem inf_poleBound_map_pow (n k : ℕ) :
    U (n + k) ⊓ (H).map (T.toLinearMap ^ k) = (U n).map (T.toLinearMap ^ k) :=
  inf_map_pow_eq_map (map_poleBound_le_succ ha ht)
    (fun j ↦ (iSup_inf_comap_poleBound ha ht j).le) n k

include ht in
/-- Translate every bound by the degree of the kth power. -/
theorem map_pow_intersectionStep (a : ι → ℤ) (k : ℕ) :
    (intersectionStep F a).map (T.toLinearMap ^ k) = intersectionStep F (a + k • b) := by
  induction k with
  | zero => simp [Module.End.one_eq_id]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_eq_comp, Submodule.map_comp, ih, map_intersectionStep ht,
      succ_nsmul, add_assoc]

include ht in
/-- Multiplication by the nth power identifies the opposite pole window
with the original one at the same bound. -/
theorem map_pow_poleBound_neg (n : ℕ) :
    (intersectionStep F (poleBound (-b) n)).map (T.toLinearMap ^ n) = U n := by
  rw [map_pow_intersectionStep ht]
  apply congrArg (intersectionStep F)
  funext i
  rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, poleBound_apply, poleBound_apply,
    Pi.neg_apply, ← mul_add, ← min_add_add_right, neg_add_cancel, zero_add, min_comm]

include ht ha in
/-- The order-k kernel imposes the bound k times the positive degree on
the chart side and leaves the opposite pole allowance unchanged. -/
theorem inf_poleBound_map_pow_eq_intersectionStep (n k : ℕ) :
    U (n + k) ⊓ (H).map (T.toLinearMap ^ k) =
      intersectionStep F (poleBound b (n + k) + k • (b ⊔ 0)) := by
  rw [inf_poleBound_map_pow ha ht, map_pow_intersectionStep ht]
  apply congrArg (intersectionStep F)
  funext i
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul,
    poleBound_apply, poleBound_apply, Nat.cast_add,
    Pi.sup_apply, Pi.zero_apply, add_mul, add_assoc, ← mul_add, inf_add_sup, add_zero]

end

variable {ι R M : Type*} {b : ι → ℤ} [CommRing R] [AddCommGroup M] [Module R M]
  {F : ι → ℤ → Submodule R M} {T : M ≃ₗ[R] M} [Fintype ι] {d : ι → ℤ}
  (hf : HasExpectedFibers F d) (ha : ∀ i, Antitone (F i)) (hd : 0 ≤ d)
  (hb : b ⬝ᵥ d = 0) (ht : ∀ i s, (F i s).map T.toLinearMap = F i (s + b i))

local notation "W" => fun n ↦ intersectionStep F (poleBound b n)
local notation "P" => (⨆ n, intersectionStep F (poleBound b n))

/-- The order-k quotient of the whole chart can be computed at any pole
bound n+k. The finite presentation is induced by inclusion. -/
def chartTruncationEquiv (n k : ℕ) :
    (W (n + k)).Subquotient ((W n).map (T.toLinearMap ^ k)) ≃ₗ[R]
      (P).Subquotient ((P).map (T.toLinearMap ^ k)) :=
  truncationEquiv (monotone_intersectionStep_poleBound ha b) (map_poleBound_le_succ ha ht)
    (iSup_le_sup_map_of_recurrence (fun j ↦ (hf.pole_recurrence ha hd hb ht j).le)
      (monotone_intersectionStep_poleBound ha b))
    (fun j ↦ (iSup_inf_comap_poleBound ha ht j).le) n k

@[simp] theorem chartTruncationEquiv_mk (n k : ℕ) (x : W (n + k)) :
    chartTruncationEquiv hf ha hd hb ht n k (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (inclusion (le_iSup W (n + k)) x) :=
  truncationEquiv_mk _ _ _ _ _ _ _

include hf ha hd ht in
/-- The kernel in the pole window has rank 1 + nr, without a balance hypothesis. -/
theorem HasExpectedFibers.truncation_kernel_rank (n k : ℕ) (p : PrimeSpectrum R) :
    Module.finrank p.asIdeal.ResidueField
      (p.asIdeal.ResidueField ⊗[R] ↥(W (n + k) ⊓ (P).map (T.toLinearMap ^ k))) =
      1 + n * (-((b ⊓ 0) ⬝ᵥ d)).toNat := by
  have hi : Function.Injective ⇑(T.toLinearMap ^ k) := by
    rw [FunLike.coe_pow_eq_iterate]
    exact T.injective.iterate k
  let e := equivMapOfInjective _ hi (W n)
  rw [inf_poleBound_map_pow ha ht,
    ← (LinearEquiv.baseChange R p.asIdeal.ResidueField _ _ e).finrank_eq]
  exact hf.pole_rank hd b n p

end QPainleve.ToricQConnection.Filtration
