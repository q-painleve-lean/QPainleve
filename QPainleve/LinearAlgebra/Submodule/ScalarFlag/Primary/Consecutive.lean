/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Eigenspace.ScalarStep
public import TauCeti.LinearAlgebra.Quotient.Subquotient

/-! # Consecutive occurrences of a scalar in a flag -/

public section

namespace Monotone

open Submodule Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {T : Module.End R M} {μ : R}

local notation "D" => T - μ • (1 : Module.End R M)
local notation "E" => T.maxGenEigenspace μ

variable {n : ℕ} {c : Fin n → R} {F : Fin (n + 1) → Submodule R M}
    (hm : Monotone F)
    (hs : ∀ (i : Fin n) (x : M), x ∈ F i.succ → T x - c i • x ∈ F i.castSucc)

include hm hs

/-- An interval of factors separated from a scalar by units is
stationary after intersection with its generalized eigenspace. -/
theorem inf_maxGenEigenspace_eq_of_gap {k l : Fin (n + 1)} (hle : k ≤ l)
    (hu : ∀ i : Fin n, k ≤ i.castSucc → i.succ ≤ l → IsUnit (c i - μ)) :
    F l ⊓ E = F k ⊓ E := by
  induction l using Fin.induction with
  | zero => rw [le_antisymm hle (Fin.zero_le k)]
  | succ i ih =>
    rcases hle.eq_or_lt with rfl | hlt
    · rfl
    have hk : k ≤ i.castSucc := Fin.le_castSucc_iff.mpr hlt
    rw [(F i.succ).inf_maxGenEigenspace_eq_of_scalar (hm (Fin.castSucc_le_succ i))
      (hs i) (hu i hk le_rfl)]
    exact ih hk (fun t ht hl ↦ hu t ht (hl.trans (Fin.castSucc_le_succ i)))

omit hm in
/-- The shifted endomorphism lowers a step with scalar `μ` on
the primary part. -/
theorem _root_.QPainleve.primary_le_comap {i : Fin n} (hi : c i = μ) :
    F i.succ ⊓ E ≤ (F i.castSucc ⊓ E).comap D := by
  rintro x ⟨hx, hx'⟩
  refine ⟨?_, mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes T μ) μ hx'⟩
  change T x - μ • x ∈ F i.castSucc
  simpa only [hi] using hs i x hx

variable {i j : Fin n} (hi : c i = μ) (hj : c j = μ) (hlt : i < j)
    (hu : ∀ k, i < k → k < j → IsUnit (c k - μ))

include hlt hu in
/-- Between two consecutive occurrences the primary flag has a
single intermediate submodule. -/
theorem primary_gap : F j.castSucc ⊓ E = F i.succ ⊓ E :=
  hm.inf_maxGenEigenspace_eq_of_gap hs (Fin.succ_le_castSucc_iff.mpr hlt) fun k hk hl ↦
    hu k (Fin.succ_le_castSucc_iff.mp hk) (Fin.succ_le_castSucc_iff.mp hl)

/-- The shifted operator from the later primary grade to the
preceding one. The two labels need not be adjacent in the full flag. -/
noncomputable def primaryLink (hi : c i = μ) (hj : c j = μ) (hlt : i < j)
    (hu : ∀ k, i < k → k < j → IsUnit (c k - μ)) :
    (F j.succ ⊓ E).Subquotient (F j.castSucc ⊓ E) →ₗ[R]
      (F i.succ ⊓ E).Subquotient (F i.castSucc ⊓ E) :=
  Subquotient.map (D) (by rw [← hm.primary_gap hs hlt hu]; exact QPainleve.primary_le_comap hs hj)
    (by rw [hm.primary_gap hs hlt hu]; exact QPainleve.primary_le_comap hs hi)

include hi hj hlt hu

theorem primaryLink_eq : hm.primaryLink hs hi hj hlt hu =
    Subquotient.map (D) (by rw [← hm.primary_gap hs hlt hu]; exact QPainleve.primary_le_comap hs hj)
      (by rw [hm.primary_gap hs hlt hu]; exact QPainleve.primary_le_comap hs hi) := by rfl

@[simp] theorem primaryLink_mk (x : ↥(F j.succ ⊓ E)) :
    hm.primaryLink hs hi hj hlt hu (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨(D) x, by
        rw [← hm.primary_gap hs hlt hu]
        exact QPainleve.primary_le_comap hs hj x.property⟩ : ↥(F i.succ ⊓ E)) := by
  rw [primaryLink_eq, Subquotient.map_mk]

end Monotone
