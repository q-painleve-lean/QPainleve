/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Lifting generalized eigenvectors through a submodule -/

public section

namespace Submodule

open Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {T : Module.End R M} {μ a : R} (Q : Submodule R M)

local notation "D" => T - μ • (1 : Module.End R M)
local notation "E" => T.maxGenEigenspace μ

/-- If the shifted endomorphism is surjective on `Q` modulo generalized
eigenvectors, the same is true of all its powers. -/
theorem le_map_pow_sup_maxGenEigenspace (h : Q ≤ Q.map D ⊔ E) (k : ℕ) :
    Q ≤ Q.map (D ^ k) ⊔ E := by
  induction k with
  | zero => rw [pow_zero]; exact le_sup_of_le_left fun x hx ↦ ⟨x, hx, rfl⟩
  | succ k ih =>
    rw [pow_succ', Module.End.mul_eq_comp, map_comp]
    refine h.trans (sup_le ((map_mono ih).trans ?_) le_sup_right)
    rw [map_sup]
    have hD : (E).map D ≤ E := by
      rw [map_le_iff_le_comap]
      intro x hx
      exact mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes T μ) μ
        (show x ∈ E from hx)
    exact sup_le_sup le_rfl hD

/-- If a power of the shifted operator takes a vector into `Q`,
it has a representative in the generalized eigenspace modulo `Q`.
Surjectivity on `Q` is needed only modulo that eigenspace. -/
theorem mem_sup_maxGenEigenspace_of_pow_mem (h : Q ≤ Q.map D ⊔ E)
    {k : ℕ} {x : M} (hx : (D ^ k) x ∈ Q) : x ∈ Q ⊔ E := by
  obtain ⟨_, ⟨y, hy, rfl⟩, z, hz, he⟩ := mem_sup.mp
    (Q.le_map_pow_sup_maxGenEigenspace h k hx)
  obtain ⟨l, hl⟩ := (T.mem_maxGenEigenspace μ z).mp hz
  refine mem_sup.mpr ⟨y, hy, x - y, (T.mem_maxGenEigenspace μ _).mpr ⟨l + k, ?_⟩,
    add_sub_cancel _ _⟩
  rw [pow_add, mul_apply_eq_comp, map_sub, ← he, add_sub_cancel_left, hl]

/-- The sum of `Q` with the generalized eigenspace is the supremum
of the preimages of `Q` under powers of the shifted operator. -/
theorem sup_maxGenEigenspace_eq_iSup_comap_pow (h : Q ≤ Q.map D ⊔ E) :
    Q ⊔ E = ⨆ k : ℕ, Q.comap (D ^ k) := by
  refine le_antisymm (sup_le ?_ ?_) (iSup_le fun k x hx ↦
    Q.mem_sup_maxGenEigenspace_of_pow_mem h (k := k) hx)
  · exact le_iSup_of_le 0 (by rw [pow_zero]; exact fun _ hx ↦ hx)
  · intro x hx
    obtain ⟨k, hk⟩ := (T.mem_maxGenEigenspace μ x).mp hx
    exact (le_iSup (fun k : ℕ ↦ Q.comap (D ^ k)) k)
      (show (D ^ k) x ∈ Q by rw [hk]; exact zero_mem _)

end Submodule
