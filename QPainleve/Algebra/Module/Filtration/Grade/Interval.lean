/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Basic
import QPainleve.Order.DescendingInterval

/-! # Projectivity and flatness over a base ring on finite intervals -/

public section

open Module

namespace Submodule

variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    {F : ℤ → Submodule A M}

/-- An interval of projective grades is projective, also for a
filtration which is not exhaustive. -/
theorem projective_filtrationInterval {R : Type*} [Semiring R] [SMul R A]
    [Module R M] [IsScalarTower R A M] {l r : ℤ}
    (ha : ∀ j, l ≤ j → j < r → F (j + 1) ≤ F j) (h : l ≤ r)
    (hp : ∀ j, l ≤ j → j < r → Projective R ((F j).Subquotient (F (j + 1)))) :
    Projective R ((F l).Subquotient (F r)) :=
  QPainleve.interval_of_descending_flag
    (T := fun P Q : Submodule A M ↦ Projective R (P.Subquotient Q))
    (projective_subquotient_flag (R := R)) ha h hp

/-- An interval of flat grades is flat. Only the grades inside the
interval matter. -/
theorem flat_filtrationInterval {R : Type*} [CommRing R] [SMul R A]
    [Module R M] [IsScalarTower R A M] {l r : ℤ}
    (ha : ∀ j, l ≤ j → j < r → F (j + 1) ≤ F j) (h : l ≤ r)
    (hp : ∀ j, l ≤ j → j < r → Module.Flat R ((F j).Subquotient (F (j + 1)))) :
    Module.Flat R ((F l).Subquotient (F r)) :=
  QPainleve.interval_of_descending_flag
    (T := fun P Q : Submodule A M ↦ Module.Flat R (P.Subquotient Q))
    (flat_subquotient_flag (R := R)) ha h hp

end Submodule
