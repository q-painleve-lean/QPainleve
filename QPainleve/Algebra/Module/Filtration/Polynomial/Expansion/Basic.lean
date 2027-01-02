/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Completion
public import QPainleve.Algebra.Module.Filtration.Localization
import QPainleve.Algebra.Module.LocalizedModule.Away.Submodule

/-!
# Expansion of an exhaustive positive row

A single cut of a positive row is enough to expand the entire module
into a punctured completion. The expansion can have a kernel. It consists
exactly of the vectors that belong to every step of this row.
-/

public noncomputable section

open scoped Pointwise PowerSeries
open Polynomial Submodule AdicCompletion

namespace QPainleve

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (ha : ∀ i, 0 < b i → Antitone (F i))
    (hs : ∀ i, 0 < b i → ∀ n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)

local notation "z₀" => (X : R[X])
local notation "I" => Ideal.span (singleton z₀ : Set R[X])
local notation "row" => positiveStep ha hs

variable (i : {i // 0 < b i}) (n : ℤ)
    (hex : ⨆ l, F i l = ⊤)

variable {W : Type*} [AddCommGroup W] [Module R[X] W]
    (j : AdicCompletion (Ideal.span {(X : R[X])}) (positiveStep ha hs i n) →ₗ[R[X]] W)

variable {n} {e : M →ₗ[R[X]] W}
    (hj : Function.Injective j)
    (he : e.comp (positiveStep ha hs i n).subtype =
      j.comp (of (Ideal.span {(X : R[X])}) _))

include hex hj he in
/-- The expansion vanishes on precisely the infinite intersection of this row. -/
theorem ker_eq_iInf_positiveStep
    (hsur : Function.Surjective fun x : M ↦ z₀ • x) :
    LinearMap.ker e = ⨅ l, row i l := by
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_iInf, mem_positiveStep]
  have hr (y : row i n) : e y.val = 0 ↔ ∀ l, y.val ∈ F i l := by
    rw [← of_positiveStep_eq_zero_iff ha hs i n hsur]
    have hy : e y.val = j (of I _ y) := LinearMap.congr_fun he y
    rw [hy, ← map_zero j, hj.eq_iff]
  constructor
  · intro hx
    let f := LocalizedModule.mkLinearMap (Submonoid.powers z₀) M
    obtain ⟨k, hu⟩ := (f.mem_localized₀_iff_of_away (r := z₀) (row i n) x).mp (by
      rw [localized₀_positiveStep_eq_top ha hs i n hex f]
      exact mem_top)
    have ht := (hr ⟨_, hu⟩).mp (by simp only [map_smul, hx, smul_zero])
    intro t
    rw [← mem_positiveStep ha hs (i := i), ← X_pow_smul_mem_positiveStep_iff ha hs i t k]
    exact (mem_positiveStep ha hs).mpr (ht _)
  · exact fun h ↦ (hr ⟨x, (mem_positiveStep ha hs).mpr (h n)⟩).mpr h

end QPainleve
