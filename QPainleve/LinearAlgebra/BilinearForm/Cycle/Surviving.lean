/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.BilinearForm.EliminationOrder
public import TauCeti.Algebra.Module.Primitive.Basic

import QPainleve.LinearAlgebra.BilinearForm.Cycle.Pairing

/-!
# Multiplicities on a surviving boundary cycle

Projection along the contracted classes keeps the weighted sum of a null
weighting and kills each contracted term. The remaining coefficients lie in
the kernel of the cycle Laplacian. This identifies the reduced cycle's
multiplicity even for a digon or a single component.

For positive null weights the minimum survives every legal order. This gives
the converse once the surviving Gram matrix is cyclic and the weighted sum
is primitive.
-/

public section

open LinearMap (BilinForm)

namespace LinearMap.BilinForm

section

variable {R M ι : Type*} [CommRing R] [IsAddTorsionFree R]
  [AddCommGroup M] [Module R M] [Fintype ι]
  {B : BilinForm R M} {D : ι → M} {w : ι → R}
  (P : B.NegOneContraction D)
  {n : ℕ} [NeZero n] (e : ZMod n ≃ ↥(P.eliminatedᶜ))
local notation "C" => (fun j ↦ Subtype.val (P.boundary (e j)))
local notation "total" => ∑ i, w i • D i

/-- Null weights become constant on the surviving cycle. The weighted sum is
the common surviving multiplicity times the reduced cycle. -/
theorem NegOneContraction.sum_eq_smul_of_surviving_cycle
    (hGram : ∀ i j : ZMod n, B (C i) (C j) =
      (-2 : R) * (if i = j then 1 else 0) +
        (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0))
    (hn : ∀ i, B total (D i) = 0) :
    (∀ i, w (e i).val = w (e 0).val) ∧ total = w (e 0).val • ∑ j, C j := by
  have H : total ∈ B.flip.orthogonal (Submodule.span R (D '' P.eliminated)) := by
    apply Submodule.mem_orthogonalBilin_span.mpr
    intro x hx
    obtain ⟨k, _, rfl⟩ := hx
    exact hn k
  have he := (P.projection_eq_self_of_mem_orthogonal H).symm.trans
    (P.projection_sum_smul_compl w e)
  have hc : ∀ i, w (e i).val = w (e 0).val := by
    refine coeff_eq_const_of_pairing_eq_zero (B := B) (D := C) hGram (fun j ↦ w (e j).val) ?_
    intro j
    rw [← he]
    have hm := BilinForm.mem_orthogonal_iff.mp H _
      (P.sub_projection_mem_span (D (e j).val))
    rw [NegOneContraction.coe_boundary]
    change B total (D (e j).val - P.projection (D (e j).val)) = 0 at hm
    rwa [map_sub, hn, zero_sub, neg_eq_zero] at hm
  refine ⟨hc, he.trans ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hc j]

end

variable {M ι : Type*} [AddCommGroup M] [Fintype ι] {B : BilinForm ℤ M}
  {D : ι → M} {w : ι → ℤ}
  (hB : B.IsSymm) (hw : B.HasPositiveNullWeights D w)
  (P : B.NegOneContraction D)
  {n : ℕ} [NeZero n] (e : ZMod n ≃ ↥(P.eliminatedᶜ))

local notation "C" => (fun j ↦ Subtype.val (P.boundary (e j)))
local notation "total" => ∑ i, w i • D i
local notation "δ" => ∑ j, C j

variable (hGram : ∀ i j : ZMod n, B (P.boundary (e i)).val (P.boundary (e j)).val =
    (-2 : ℤ) * (if i = j then 1 else 0) +
      (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0))

include hB hw hGram in
private theorem HasPositiveNullWeights.surviving_cycle :
    (∀ i, w (e i).val = w (e 0).val) ∧ total = w (e 0).val • δ := by
  apply P.sum_eq_smul_of_surviving_cycle e hGram
  intro k
  rw [hB.eq, map_sum]
  simpa only [map_smul, smul_eq_mul] using hw.null k

include hB hw hGram in
/-- If the remaining Gram matrix is a cycle Laplacian, the contracted vertices
are precisely those of weight strictly above the minimum. -/
theorem HasPositiveNullWeights.notMem_iff_min_of_surviving_cycle (i : ι) :
    i ∉ P.eliminated ↔ ∀ k, w i ≤ w k := by
  refine ⟨fun hi ↦ ?_, fun h ↦ P.notMem_eliminated_of_min_weight hB hw h⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ w ⟨i, Finset.mem_univ _⟩
  have hm (k : ι) : w j ≤ w k := hj k (Finset.mem_univ k)
  have he (k : ι) (hk : k ∉ P.eliminated) : w k = w (e 0).val := by
    obtain ⟨t, ht⟩ := e.surjective ⟨k, hk⟩
    simpa only [ht] using (hw.surviving_cycle hB P e hGram).1 t
  rwa [he i hi, ← he j (P.notMem_eliminated_of_min_weight hB hw hm)]

include hB hw hGram in
/-- A primitive weighted class forces every surviving multiplicity to be one. -/
theorem HasPositiveNullWeights.notMem_iff_eq_one_of_primitive (hp : TauCeti.IsPrimitive total)
    (i : ι) : i ∉ P.eliminated ↔ w i = 1 := by
  constructor
  · intro hi
    obtain ⟨t, ht⟩ := e.surjective ⟨i, hi⟩
    obtain ⟨hc, hs⟩ := hw.surviving_cycle hB P e hGram
    have hm : w (e 0).val = 1 := by
      have hh : total = (w (e 0).val).toNat • δ := by
        rwa [← natCast_zsmul, Int.toNat_of_nonneg (hw.pos _).le]
      exact (Int.toNat_of_nonneg (hw.pos _).le).symm.trans (by rw [hp.eq_one_of_eq_nsmul hh]; rfl)
    simpa only [ht] using (hc t).trans hm
  · intro hi
    exact P.notMem_eliminated_of_min_weight hB hw (fun j ↦ hi ▸ hw.pos j)

end LinearMap.BilinForm
