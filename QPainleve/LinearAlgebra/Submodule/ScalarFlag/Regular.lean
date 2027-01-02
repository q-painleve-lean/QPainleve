/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Basic
import QPainleve.LinearAlgebra.Submodule.Filtration
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# Automatic preservation of stages across a spectral gap

For an intertwiner to carry a given stage into another it suffices to
separate the source scalars below the first cut from the target scalars
above the second. Only positive ranks matter. Regular differences suffice
because the target factors are flat.
-/

public section

namespace Submodule.IsScalarFlag

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {n m : ℕ}
    {T : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ} {Q P : Submodule R M}
    {F : Fin (n + 1) → Submodule R M} (H : IsScalarFlag T c d Q P F)
    {S : Module.End R N} {a : Fin m → R} {b : Fin m → ℕ} {U V : Submodule R N}
    {G : Fin (m + 1) → Submodule R N} (K : IsScalarFlag S a b U V G)

include K in
/-- If the shifted operator is regular on each factor above a stage,
membership in that stage can be tested after applying the operator. -/
theorem mem_of_sub_smul_mem_of_isRegular {y : N} (hy : y ∈ V) {s : R}
    {l : Fin (m + 1)} (hs : S y - s • y ∈ G l)
    (hr : ∀ j : Fin m, l ≤ j.castSucc → b j ≠ 0 → IsRegular (a j - s)) :
    y ∈ G l := by
  induction l using Fin.reverseInduction with
  | last => rwa [K.last]
  | cast j ih =>
    have hle := Fin.castSucc_le_succ j
    have hu := ih (K.monotone hle hs) (fun k hk ↦ hr k (hle.trans hk))
    by_cases hj : b j = 0
    · rwa [← K.eq_of_rank_eq_zero hj]
    have := K.projective j
    have hreg : IsSMulRegular ((G j.succ).Subquotient (G j.castSucc)) (a j - s) :=
      Module.Flat.isSMulRegular_of_isRegular (hr j le_rfl hj)
    exact mem_of_isSMulRegular_quotient_of_smul_mem hreg (x := ⟨y, hu⟩)
      ((sub_mem_iff_right _ hs).mp (S.sub_smul_mem_of_scalar (K.scalar j) s y hu))

include H K in
/-- An intertwiner respecting the endpoints respects a pair of intermediate
bounds when all nonzero factors below the source cut are separated from
those above the target cut. The two flags may have different lengths. -/
theorem mapsTo_of_isRegular (f : M →ₗ[R] N) (hf : Function.Semiconj f T S)
    (hQ : Set.MapsTo f Q U) (hP : Set.MapsTo f P V)
    (k : Fin (n + 1)) (l : Fin (m + 1))
    (hr : ∀ (i : Fin n) (j : Fin m), i.succ ≤ k → l ≤ j.castSucc →
      d i ≠ 0 → b j ≠ 0 → IsRegular (a j - c i)) :
    Set.MapsTo f (F k) (G l) := by
  induction k using Fin.induction with
  | zero =>
    rw [H.first]
    exact hQ.mono_right (K.mem_Icc l).1
  | succ i ih =>
    have hp := ih (fun u j hu ↦ hr u j (hu.trans (Fin.castSucc_le_succ i)))
    by_cases hi : d i = 0
    · rwa [H.eq_of_rank_eq_zero hi]
    intro x hx
    apply K.mem_of_sub_smul_mem_of_isRegular (hP ((H.mem_Icc i.succ).2 hx))
      (s := c i) _ (fun j hj ↦ hr i j le_rfl hj hi)
    rw [← hf x, ← map_smul, ← map_sub]
    exact hp (H.scalar i x hx)

end Submodule.IsScalarFlag
