/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base

/-! # Negation of base-linear cohomology maps -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

variable {k : Type u} [CommRing k] [X.Over (Spec (.of k))] {M N : X.Modules}

@[simp] theorem cohomologyMapBaseLinear_neg (f : M ⟶ N) (n : ℕ) :
    cohomologyMapBaseLinear k X (-f) n = -cohomologyMapBaseLinear k X f n := by
  apply eq_neg_of_add_eq_zero_left
  rw [← cohomologyMapBaseLinear_add, neg_add_cancel, cohomologyMapBaseLinear_zero]

end AlgebraicGeometry.Scheme.Modules
