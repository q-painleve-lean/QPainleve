/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Denominator.Monic
public import QPainleve.Algebra.Polynomial.Laurent.Action
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Clearing denominators at simultaneous Laurent bounds

Only stability under the forward shift is needed on the filtration steps.
They are submodules over the base ring, with no Laurent module structure
assumed. The ambient module can have torsion.
-/

public section

open scoped nonZeroDivisors
open LaurentPolynomial Submodule Module

namespace IsLocalizedModule

variable {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M] [Module K[T;T⁻¹] M]
    [IsScalarTower K K[T;T⁻¹] M]
    {ι : Type*} [Finite ι] {P : ι → ℤ → Submodule K M}
    (ha : ∀ i, Antitone (P i))
    (r : ι → ℤ)
    (hd : ∀ i n, n ≤ r i → P i n ≤ (P i n).comap (Algebra.lsmul K K M (T 1 : K[T;T⁻¹])))
    (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hf : ∀ i n, n < r i → Module.Finite K ((P i n).Subquotient (P i (n + 1))))

include ha hd hex hf

/-- A regular Laurent denominator takes a given vector into the cut. -/
theorem exists_smul_mem_intersectionStep (x : M) :
    ∃ s : K[T;T⁻¹]⁰, s • x ∈ intersectionStep P r := by
  obtain ⟨p, hp, h⟩ := End.exists_monic_aeval_mem_intersectionStep ha r hd hex hf x
  rw [Polynomial.aeval_lsmul_T_one] at h
  exact ⟨⟨Polynomial.toLaurent p, IsLocalization.nonZeroDivisors_le_comap
    (Submonoid.powers (Polynomial.X : Polynomial K)) K[T;T⁻¹] hp.mem_nonZeroDivisors⟩, h⟩

end IsLocalizedModule
