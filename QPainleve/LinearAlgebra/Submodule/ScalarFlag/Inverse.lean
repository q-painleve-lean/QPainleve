/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.AnnihilatingPolynomial
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Transport
import QPainleve.Algebra.Module.Submodule.Pointwise.Twist

/-!
# Inverse poles from a positive flag of intermediate lattices

Write `K` and `H` for lattices and `F` for the shift, with `F D = q D' F`.
The flag on the negative side already runs from the intersection to
`F K`, so the direct denominator is given by
`Submodule.IsScalarFlag.mapsTo_aeval_prod_X_sub_C_comp`.
The positive flag runs to `H`. Its inverse translate has centers `q ξ`
and determines poles of the inverse shift, including when some of the
marked sections coincide.
-/

public section

open Polynomial Finset Submodule Module.End

namespace Submodule.IsScalarFlag

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    {N : Type*} [AddCommGroup N] [Module R N] {D : Module.End R M} {D' : Module.End R N}
    {F : M ≃ₗ[R] N} {q : R} {K : Submodule R M} {H : Submodule R N}
    {ξ : Fin n → R} {d : Fin n → ℕ} {L : Fin (n + 1) → Submodule R N}
    (h : IsScalarFlag D' ξ d (H ⊓ K.map F.toLinearMap) H L)
    (rel : ∀ x, F (D x) = q • D' (F x))

include rel h

/-- Translating the positive flag by the inverse shift gives the flag
from the new intersection to the inverse image of the lattice. -/
theorem map_symm_inf_of_twist :
    IsScalarFlag D (fun i ↦ q * ξ i) d (K ⊓ H.map F.symm.toLinearMap)
      (H.map F.symm.toLinearMap) (fun j ↦ (L j).map F.symm.toLinearMap) := by
  have hr (x : N) : D (F.symm x) = q • F.symm (D' x) := by
    apply F.injective
    rw [rel, map_smul, F.apply_symm_apply, F.apply_symm_apply]
  have hm := h.map F.symm hr
  rw [Submodule.map_inf _ F.symm.injective, (map_symm_eq_iff F).mpr rfl, inf_comm] at hm
  exact hm

/-- One factor at `q ξᵢ` per positive-rank step suffices to clear
the inverse shift, even when the sections collide. -/
theorem mapsTo_aeval_prod_X_sub_C_comp_symm :
    Set.MapsTo (aeval D (∏ i with d i ≠ 0, (X - C (q * ξ i))) ∘ₗ F.symm.toLinearMap) H K :=
  (h.map_symm_inf_of_twist rel).mapsTo_aeval_prod_X_sub_C_comp

/-- When the differences of active shifted centers are regular,
the shifted product generates the ideal of inverse denominators. -/
theorem mapsTo_aeval_comp_symm_iff_prod_dvd_of_regular (hH : H ≤ H.comap D')
    (hξ : {i | d i ≠ 0}.Pairwise fun i j ↦ IsRegular (q * ξ i - q * ξ j))
    (p : R[X]) :
    Set.MapsTo (aeval D p ∘ₗ F.symm.toLinearMap) H K ↔
      (∏ i with d i ≠ 0, (X - C (q * ξ i))) ∣ p := by
  have hf : H.map F.symm.toLinearMap ≤ (H.map F.symm.toLinearMap).comap D := by
    rw [map_equiv_eq_comap_symm, LinearEquiv.symm_symm]
    exact comap_le_comap_of_twist hH rel
  exact (h.map_symm_inf_of_twist rel).mapsTo_aeval_comp_iff_prod_dvd_of_regular
    hf hξ p

/-- At collisions, the inverse denominator retains its full multiplicities
precisely when each product with one factor removed detects scalars on
the inverse image modulo the lattice. -/
theorem forall_mapsTo_aeval_comp_symm_iff_prod_dvd_iff (hK : K ≤ K.comap D) :
    (∀ p : R[X], Set.MapsTo (aeval D p ∘ₗ F.symm.toLinearMap) H K ↔
      (∏ i with d i ≠ 0, (X - C (q * ξ i))) ∣ p) ↔
      ∀ i : Fin n, d i ≠ 0 → ∀ a : R, (∀ x ∈ H,
        a • aeval D (∏ j ∈ ({k | d k ≠ 0} : Finset _).erase i,
          (X - C (q * ξ j))) (F.symm x) ∈ K) → a = 0 := by
  have hm : Set.MapsTo (aeval D (∏ i with d i ≠ 0, (X - C (q * ξ i)))) (F.symm '' H) K :=
    Set.mapsTo_image_iff.mpr (h.mapsTo_aeval_prod_X_sub_C_comp_symm rel)
  simpa only [SetLike.mem_coe, Set.mapsTo_image_iff, Set.forall_mem_image, mem_filter, mem_univ,
    true_and, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap] using
    D.forall_mapsTo_aeval_iff_prod_dvd_iff hK hm

end Submodule.IsScalarFlag
