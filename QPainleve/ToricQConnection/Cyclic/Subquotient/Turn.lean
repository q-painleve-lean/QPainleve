/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Step.Basic
public import TauCeti.LinearAlgebra.Quotient.Subquotient

/-! # The raw turn on the cyclic quotient -/

public noncomputable section

open scoped Pointwise
open MonomialFiber LinearEquiv Submodule

namespace QPainleve.ToricQConnection

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

namespace HasCyclicStep

variable {p : Rˣ} {z F : M ≃ₗ[R] M} {m : ℕ} {a u v : ℤ} {L : Submodule R M}
    (c : HasCyclicStep z F m a u v L) (rel : F * z = smulOfUnit p * z * F)

local notation "G" => z ^ (-a) * F ^ (m : ℤ)
local notation "T" => z ^ u * F ^ v

/-- The raw turn acting on the cyclic quotient. -/
def quotientTurn : Module.End R (L.Subquotient ((T) • L)) :=
  Subquotient.map (G).toLinearMap (map_le_iff_le_comap.mp c.turn.le)
    (map_le_iff_le_comap.mp (c.turn_parameter (smulOfUnit_commute p z)
      (smulOfUnit_commute p F) rel (smulOfUnit_smul p _)).le)

theorem quotientTurn_eq_map :
    c.quotientTurn rel = Subquotient.map (G).toLinearMap (map_le_iff_le_comap.mp c.turn.le)
      (map_le_iff_le_comap.mp (c.turn_parameter (smulOfUnit_commute p z)
        (smulOfUnit_commute p F) rel (smulOfUnit_smul p _)).le) :=
  by rfl

@[simp] theorem quotientTurn_mk (x : L) :
    c.quotientTurn rel (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨(G) x, map_le_iff_le_comap.mp c.turn.le x.property⟩ : L) :=
  Subquotient.map_mk ..

/-- The turn on the cyclic quotient is invertible, independently of
whether the quotient is finite or projective. -/
theorem quotientTurn_bijective : Function.Bijective (c.quotientTurn rel) := by
  have he := c.turn_parameter (smulOfUnit_commute p z)
    (smulOfUnit_commute p F) rel (smulOfUnit_smul p _)
  have heq : c.quotientTurn rel = (Subquotient.congr (G) c.turn he).toLinearMap :=
    (Subquotient.coe_congr (G) c.turn he).symm
  rw [heq]
  exact (Subquotient.congr (G) c.turn he).bijective

end HasCyclicStep

end QPainleve.ToricQConnection
