/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Scalar.Basic

/-! # Simultaneous refinement of all integer steps along a ray -/

public section

open scoped Pointwise
open Module Multiplicative TauCeti TwistedMonoidAlgebra

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommSemiring R] {q : Rˣ}
    [AddCommGroup M] [Module R M]
    {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : N} {m : Dual ℤ N} (hm : m v = 1)

local notation "β" => o.intersectionForm v

local notation "B" => a (of (ofAdd β))

include hm in
/-- A chain of boundary-stable submodules between the first and zeroth
steps extends uniquely to all consecutive pairs of steps. Each lowering
relation acquires precisely the scalar factor given by the degree.

The stabilizer condition concerns the submodules themselves. The scalars
on successive factors may coincide and need not be units. -/
theorem existsUnique_ray_refinement {P : ℤ → Submodule R M} (hp : IsRayEquivariant a v P)
    {r : ℕ} (L : Fin (r + 1) → Submodule R M) (hL : Monotone L)
    (hl : L 0 = P 1) (hr : L (Fin.last r) = P 0)
    (hb : ∀ j, B • L j = L j) (t : Fin r → R)
    (ht : ∀ j x, x ∈ L j.succ → B x - t j • x ∈ L j.castSucc) :
    ∃! C : Fin (r + 1) → ℤ → Submodule R M,
      (∀ j, IsRayEquivariant a v (C j)) ∧ (∀ j, C j 0 = L j) ∧ Monotone C ∧
        (∀ i, C 0 i = P (i + 1)) ∧ (∀ i, C (Fin.last r) i = P i) ∧
          ∀ i (j : Fin r) x, x ∈ C j.succ i →
            B x - (((q ^ i : Rˣ) : R) * t j) • x ∈ C j.castSucc i := by
  let C := fun j ↦ (rayOrderIso a hm ⟨L j, hb j⟩).val
  have hc (j) : IsRayEquivariant a v (C j) := (rayOrderIso a hm ⟨L j, hb j⟩).property
  have hz (j) : C j 0 = L j := by simp [C]
  refine ⟨C, ⟨hc, hz, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j k hjk
    exact (rayOrderIso a hm).monotone (show
      (⟨L j, hb j⟩ : {U : Submodule R M // B • U = U}) ≤ ⟨L k, hb k⟩ from hL hjk)
  · intro i
    have hi := (isRayEquivariant_def a v P).mp hp (i • m) 1
    rw [← hl] at hi
    simpa [C, hm, add_comm] using ((rayOrderIso_apply_degree a hm ⟨L 0, hb 0⟩ (i • m)).trans hi)
  · intro i
    rw [(hc _).eq_zpow_smul a hm, hz, hr, ← hp.eq_zpow_smul a hm]
  · intro i j
    apply ((hc j.succ).scalar_iff hm (hc j.castSucc) (t j) i).mpr
    rw [hz, hz]
    exact ht j
  · rintro D ⟨hd, hd₀, -⟩
    funext j i
    rw [(hd j).eq_zpow_smul a hm, (hc j).eq_zpow_smul a hm, hd₀, hz]

end QPainleve.IntegralTorus
