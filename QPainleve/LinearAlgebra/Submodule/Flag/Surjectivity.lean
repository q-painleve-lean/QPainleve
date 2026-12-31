/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Map

/-! # Descent of surjectivity along finite flags -/

public section

namespace Submodule

/-- Surjectivity descends from the last stage when the target chain is
increasing and surjections between corresponding grades are injective. -/
theorem map_eq_of_map_last {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {n : ℕ} {C : Fin (n + 1) → Submodule R M}
    {D : Fin (n + 1) → Submodule R N} {f : M →ₗ[R] N} (hm : Monotone D)
    (hf : ∀ i, (C i).map f ≤ D i) (hp : (C (Fin.last n)).map f = D (Fin.last n))
    (hinj : ∀ (i : Fin n) (φ : (C i.succ).Subquotient (C i.castSucc) →ₗ[R]
      (D i.succ).Subquotient (D i.castSucc)), Function.Surjective φ → Function.Injective φ)
    (j : Fin (n + 1)) : (C j).map f = D j := by
  induction j using Fin.reverseInduction with
  | last => exact hp
  | cast i ih =>
    exact map_eq_of_injective_of_surjective_subquotient (hinj i)
      (map_le_iff_le_comap.mp (hf _)) ih (hm (Fin.castSucc_le_succ i))

end Submodule
