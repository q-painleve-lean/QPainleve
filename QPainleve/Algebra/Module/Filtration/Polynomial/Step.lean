/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.Algebra.Module.Submodule.Map
public import TauCeti.LinearAlgebra.End.MulGenerator
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.RingTheory.Length

/-! # The polynomial lattice on the positive rows of a shift -/

public section

open scoped Pointwise
open Polynomial

open Submodule

namespace QPainleve

/-- The linear equivalence given by multiplication by `X` carries each
filtration step onto the step shifted by its row weight. -/
theorem map_lsmul_X_eq_add {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (hs : ∀ i n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)
    (hz : Function.Bijective fun x : M ↦ (X : R[X]) • x) (i : ι) (n : ℤ) :
    (F i n).map (LinearEquiv.ofBijective
      ((LinearMap.lsmul R[X] M X).restrictScalars R) hz).toLinearMap = F i (n + b i) :=
  map_equiv_eq_iff.mpr (hs i n)

section

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {G : ℤ → Submodule R M} {d : ℤ}
    (hz : Function.Surjective fun x : M ↦ (X : R[X]) • x)
    (h : ∀ n x, (X : R[X]) • x ∈ G (n + d) ↔ x ∈ G n)

local notation "z" => (X : R[X])

/-- Multiplication by the coordinate transports any interval of a shifted row.
This requires neither monotonicity nor a sign condition on the shift. -/
noncomputable def shiftSubquotientEquiv (hz : Function.Surjective fun x : M ↦ z • x)
    (h : ∀ n x, z • x ∈ G (n + d) ↔ x ∈ G n) (n m : ℤ) :
    (G n).Subquotient (G m) ≃ₗ[R] (G (n + d)).Subquotient (G (m + d)) := by
  let f : G n →ₗ[R] (G (n + d)).Subquotient (G (m + d)) :=
    ((G (m + d)).comap (G (n + d)).subtype).mkQ.comp
      (((LinearMap.lsmul R[X] M z).restrictScalars R).restrict
        (p := G n) (q := G (n + d)) fun x hx ↦ (h n x).mpr hx)
  have hker : (G m).comap (G n).subtype = LinearMap.ker f := by
    ext ⟨x, hx⟩
    simp only [mem_comap, coe_subtype, LinearMap.mem_ker, f, LinearMap.comp_apply,
      mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (h m x).symm
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨x, rfl⟩ := hz y
    exact ⟨⟨x, (h n x).mp hy⟩, rfl⟩
  exact (Submodule.quotEquivOfEq _ _ hker).trans (f.quotKerEquivOfSurjective hsurj)

@[simp] theorem shiftSubquotientEquiv_mk (n m : ℤ) (x : G n) :
    shiftSubquotientEquiv hz h n m (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨z • x.val, (h n x.val).mpr x.prop⟩ : G (n + d)) := by
  rfl

end

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (ha : ∀ i, 0 < b i → Antitone (F i))
    (hs : ∀ i, 0 < b i → ∀ n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)

local notation "z" => (X : R[X])
local notation "Pos" => {i // 0 < b i}

/-- At a positive row the given polynomial action preserves every step. -/
noncomputable def positiveStep (i : Pos) (n : ℤ) : Submodule R[X] M :=
  TauCeti.invtSubmoduleLsmulOrderIso M Polynomial.adjoin_X
    ⟨F i n, (Module.End.mem_invtSubmodule _).mpr fun y hy ↦
      ha i i.prop (le_add_of_nonneg_right i.prop.le) ((hs i i.prop n y).mpr hy)⟩

@[simp]
theorem mem_positiveStep {i : Pos} {n : ℤ} {x : M} :
    x ∈ positiveStep ha hs i n ↔ x ∈ F i n := by
  simp [positiveStep]

@[simp]
theorem restrictScalars_positiveStep (i : Pos) (n : ℤ) :
    (positiveStep ha hs i n).restrictScalars R = F i n := by
  simp [positiveStep]

/-- The polynomial steps decrease as the cut increases. -/
theorem antitone_positiveStep (i : Pos) : Antitone (positiveStep ha hs i) :=
  fun _ _ h _ hx ↦ (mem_positiveStep ha hs).mpr (ha i i.prop h ((mem_positiveStep ha hs).mp hx))

/-- Passing to polynomial steps preserves and reflects exhaustivity. -/
@[simp] theorem iSup_positiveStep_eq_top_iff (i : Pos) :
    (⨆ n, positiveStep ha hs i n) = ⊤ ↔ (⨆ n, F i n) = ⊤ := by
  rw [← restrictScalars_eq_top_iff R, restrictScalars_iSup]
  simp only [restrictScalars_positiveStep]

/-- Pulling a shifted positive step back along the coordinate recovers the original step. -/
@[simp] theorem comap_lsmul_X_positiveStep (i : Pos) (n : ℤ) :
    (positiveStep ha hs i (n + b i)).comap (LinearMap.lsmul R[X] M z) =
      positiveStep ha hs i n := by
  ext x
  simp only [mem_comap, mem_positiveStep, LinearMap.lsmul_apply, hs i i.prop]

/-- The coordinate advances every positive step by at least one index. -/
theorem X_smul_mem_positiveStep_add_one (i : Pos) (n : ℤ) (x : M)
    (hx : x ∈ positiveStep ha hs i n) : z • x ∈ positiveStep ha hs i (n + 1) := by
  apply antitone_positiveStep ha hs i (add_le_add_right (show 1 ≤ b i from i.prop) n)
  change x ∈ (positiveStep ha hs i (n + b i)).comap (LinearMap.lsmul R[X] M z)
  rwa [comap_lsmul_X_positiveStep]

/-- The coordinate takes each positive step onto the step one weight higher. -/
theorem X_smul_positiveStep (hz : Function.Surjective fun x : M ↦ z • x)
    (i : Pos) (n : ℤ) :
    z • positiveStep ha hs i n = positiveStep ha hs i (n + b i) := by
  rw [← map_lsmul_eq_smul, ← comap_lsmul_X_positiveStep ha hs i n,
    map_comap_eq_of_surjective (show Function.Surjective
    (LinearMap.lsmul R[X] M z) from hz)]

/-- Multiplication by a power of the variable advances the row by the
corresponding multiple of its own weight. -/
theorem X_pow_smul_positiveStep (hz : Function.Surjective fun x : M ↦ z • x)
    (i : Pos) (n : ℤ) (k : ℕ) :
    z ^ k • positiveStep ha hs i n = positiveStep ha hs i (n + k • b i) :=
  TauCeti.pow_smul_eq_add_nsmul (X_smul_positiveStep ha hs hz i) k n

/-- The order-`k` bound lies in the deeper step as soon as its
weighted width covers the interval. -/
theorem pow_smul_top_le_range_inclusion_positiveStep (i : Pos) {n l : ℤ}
    (hl : positiveStep ha hs i l ≤ positiveStep ha hs i n)
    {k : ℕ} (hk : l ≤ n + k • b i) :
    Ideal.span (singleton z : Set R[X]) ^ k • (⊤ : Submodule R[X] (positiveStep ha hs i n)) ≤
      LinearMap.range (Submodule.inclusion hl) := by
  rw [range_inclusion, Ideal.span_singleton_pow, ideal_span_singleton_smul,
    ← TauCeti.range_lsmul_eq_smul_top, ← TauCeti.comap_subtype_map_lsmul,
    map_lsmul_eq_smul]
  refine comap_mono (le_trans ?_ (antitone_positiveStep ha hs i hk))
  clear hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_smul, succ_nsmul, ← add_assoc, ← map_lsmul_eq_smul,
      map_le_iff_le_comap, comap_lsmul_X_positiveStep]
    exact ih

end QPainleve
