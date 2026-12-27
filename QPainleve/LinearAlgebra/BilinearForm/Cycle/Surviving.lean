/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.BilinearForm.EliminationOrder
public import QPainleve.SignedClusterModularGroup.BoundaryCycle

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
open QPainleve.BoundaryCycle

namespace LinearMap.BilinForm

section

variable {R M ι κ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] [Fintype κ]
  {B : BilinForm R M} {D : ι → M} {w : ι → R} {l : List ι}
  (hl : ∀ c ∈ B.orthogonalizeNegOnes (l.map D), B c c = -1)
  (e : κ ≃ {i : ι // i ∉ l})
local notation "P" => B.projectOffNegOnes (l.map D)
local notation "C" => (fun j ↦ B.projectOffNegOnes (l.map D) (D (Subtype.val (e j))))
local notation "total" => ∑ i, w i • D i

include hl in
/-- The projection of a weighted combination keeps only the surviving labels. -/
theorem projectOffNegOnes_sum_smul_compl :
    P total = ∑ j, w (e j).val • C j := by
  rw [map_sum]
  refine Eq.symm (Fintype.sum_of_injective (fun j ↦ (e j).val)
    (Subtype.val_injective.comp e.injective) _ _ ?_ (fun _ ↦ (map_smul _ _ _).symm))
  intro i hi
  have hm : i ∈ l := by
    by_contra hn
    obtain ⟨j, hj⟩ := e.surjective ⟨i, hn⟩
    exact hi ⟨j, congrArg Subtype.val hj⟩
  have hz : P (D i) = 0 := by
    rw [← LinearMap.mem_ker, ker_projectOffNegOnes _ _ hl]
    exact Submodule.subset_span (List.mem_map_of_mem hm)
  rw [map_smul, hz, smul_zero]

end

section

variable {R M ι : Type*} [CommRing R] [IsAddTorsionFree R]
  [AddCommGroup M] [Module R M] [Fintype ι]
  {B : BilinForm R M} {D : ι → M} {w : ι → R} {l : List ι}
  (hl : ∀ c ∈ B.orthogonalizeNegOnes (l.map D), B c c = -1)
  {n : ℕ} [NeZero n] (e : ZMod n ≃ {i : ι // i ∉ l})
local notation "C" => (fun j ↦ B.projectOffNegOnes (l.map D) (D (Subtype.val (e j))))
local notation "total" => ∑ i, w i • D i

include hl in
/-- Null weights become constant on the surviving cycle. The weighted sum is
the common surviving multiplicity times the reduced cycle. -/
theorem sum_eq_smul_of_surviving_cycle
    (hGram : ∀ i j : ZMod n, B (C i) (C j) =
      (-2 : R) * (if i = j then 1 else 0) +
        (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0))
    (hn : ∀ i, B total (D i) = 0) :
    (∀ i, w (e i).val = w (e 0).val) ∧ total = w (e 0).val • ∑ j, C j := by
  have H : total ∈ B.flip.orthogonal (Submodule.span R {x | x ∈ l.map D}) := by
    apply Submodule.mem_orthogonalBilin_span.mpr
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact hn k
  have he := (B.projectOffNegOnes_eq_self_of_mem_orthogonal _ _ H).symm.trans
    (projectOffNegOnes_sum_smul_compl hl e)
  have hc : ∀ i, w (e i).val = w (e 0).val := by
    refine coeff_eq_const_of_pairing_eq_zero (B := B) (D := C) hGram (fun j ↦ w (e j).val) ?_
    intro j
    rw [← he]
    have hm := BilinForm.mem_orthogonal_iff.mp H _
      (B.sub_projectOffNegOnes_mem_span (l.map D) (D (e j).val))
    change B total (D (e j).val - C j) = 0 at hm
    rwa [map_sub, hn, zero_sub, neg_eq_zero] at hm
  refine ⟨hc, he.trans ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hc j]

end

variable {M ι : Type*} [AddCommGroup M] [Fintype ι] {B : BilinForm ℤ M}
  {D : ι → M} {w : ι → ℤ} {l : List ι}
  (hB : B.IsSymm) (hw : B.HasPositiveNullWeights D w)
  (hl : ∀ c ∈ B.orthogonalizeNegOnes (l.map D), B c c = -1)
  {n : ℕ} [NeZero n] (e : ZMod n ≃ {i : ι // i ∉ l})

local notation "C" => (fun j ↦ B.projectOffNegOnes (l.map D) (D (Subtype.val (e j))))
local notation "total" => ∑ i, w i • D i
local notation "δ" => ∑ j, C j

variable (hGram : ∀ i j : ZMod n, B (B.projectOffNegOnes (l.map D) (D (e i).val))
    (B.projectOffNegOnes (l.map D) (D (e j).val)) =
    (-2 : ℤ) * (if i = j then 1 else 0) +
      (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0))

include hB hw hl hGram in
private theorem HasPositiveNullWeights.surviving_cycle :
    (∀ i, w (e i).val = w (e 0).val) ∧ total = w (e 0).val • δ := by
  apply sum_eq_smul_of_surviving_cycle hl e hGram
  intro k
  rw [hB.eq, map_sum]
  simpa only [map_smul, smul_eq_mul] using hw.null k

include hB hw hl hGram in
/-- If the remaining Gram matrix is a cycle Laplacian, the contracted vertices
are precisely those of weight strictly above the minimum. -/
theorem HasPositiveNullWeights.notMem_iff_min_of_surviving_cycle (i : ι) :
    i ∉ l ↔ ∀ k, w i ≤ w k := by
  refine ⟨fun hi ↦ ?_, fun h ↦ notMem_of_min_weight_of_square_neg_one hB hw h hl⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ w ⟨i, Finset.mem_univ _⟩
  have hm (k : ι) : w j ≤ w k := hj k (Finset.mem_univ k)
  have he (k : ι) (hk : k ∉ l) : w k = w (e 0).val := by
    obtain ⟨t, ht⟩ := e.surjective ⟨k, hk⟩
    simpa only [ht] using (hw.surviving_cycle hB hl e hGram).1 t
  rwa [he i hi, ← he j (notMem_of_min_weight_of_square_neg_one hB hw hm hl)]

include hB hw hl hGram in
/-- A primitive weighted class forces every surviving multiplicity to be one. -/
theorem HasPositiveNullWeights.notMem_iff_eq_one_of_primitive (hp : TauCeti.IsPrimitive total)
    (i : ι) : i ∉ l ↔ w i = 1 := by
  constructor
  · intro hi
    obtain ⟨t, ht⟩ := e.surjective ⟨i, hi⟩
    obtain ⟨hc, hs⟩ := hw.surviving_cycle hB hl e hGram
    have hm : w (e 0).val = 1 := by
      have hh : total = (w (e 0).val).toNat • δ := by
        rwa [← natCast_zsmul, Int.toNat_of_nonneg (hw.pos _).le]
      exact (Int.toNat_of_nonneg (hw.pos _).le).symm.trans (by rw [hp.eq_one_of_eq_nsmul hh]; rfl)
    simpa only [ht] using (hc t).trans hm
  · intro hi
    exact notMem_of_min_weight_of_square_neg_one hB hw (fun j ↦ hi ▸ hw.pos j) hl

end LinearMap.BilinForm
