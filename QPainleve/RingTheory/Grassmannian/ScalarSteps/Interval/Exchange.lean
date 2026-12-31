/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Output
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Scalar
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Intermediate.Image

/-! # The output of an exchange inside the original filtration -/

public noncomputable section

open Module Module.Grassmannian Function
open scoped Module.Grassmannian

namespace Submodule.Subquotient

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {U L V : Submodule R M} (hl : L ≤ V) (hu : U ≤ L)

variable {T : End R M} {a b : R} {r s : ℕ}
    (hv : V ≤ V.comap T) (hb : U ≤ U.comap T)

variable [Module.Finite R (V.Subquotient U)] [Projective R (V.Subquotient U)]
    (hd : ∀ x, rankAtStalk (R := R) (V.Subquotient U) x = s + r)
    (h : CanExchange (Subquotient.map T hv hb) a b r s)
    (P : {P : G(s, V.Subquotient U; R) // P.HasScalarSteps (Subquotient.map T hv hb) a b})

/-- The pullback of the larger new first factor is a preimage condition
inside the original numerator. -/
theorem intermediate_exchange_eq_inf (hrs : r ≤ s) :
    intermediate V U (h.exchange hd P).val.toSubmodule = V ⊓ U.comap (T - b • 1) := by
  rw [h.exchange_eq_ker hd P hrs, ← map_sub_smul_one, intermediate_ker_map]

/-- The pullback of the smaller new first factor is a sum in the ambient
module, before taking the interval quotient. -/
theorem intermediate_exchange_eq_sup (huv : U ≤ V) (hsr : s ≤ r) :
    intermediate V U (h.exchange hd P).val.toSubmodule = V.map (T - a • 1) ⊔ U := by
  rw [h.exchange_eq_range hd P hsr, ← map_sub_smul_one, intermediate_range_map,
    inf_eq_right.mpr huv]

end Submodule.Subquotient
