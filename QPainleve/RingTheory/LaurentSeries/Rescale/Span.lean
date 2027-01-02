/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.Rescale.Coordinate
import QPainleve.LinearAlgebra.Span.Image
import QPainleve.RingTheory.LaurentSeries.Rescale.Expansion

/-! # Equivariance of power series spans under the two end operators -/

public section

open scoped PowerSeries LaurentSeries Pointwise
open TauCeti.LaurentSeries Submodule

namespace QPainleve.LaurentSeries

variable {R S M N : Type*} [CommSemiring S]
    [AddCommMonoid M]
    [AddCommMonoid N] [Module S N] [Module S⟦X⟧ N] [Module S⸨X⸩ N]
    [IsScalarTower S S⟦X⟧ N] [IsScalarTower S⟦X⟧ S⸨X⸩ N]
    {b : M → N}

local notation "H(" U ")" => Submodule.restrictScalars S (span S⟦X⟧ (b '' (U : Set M)))

/-- For an intertwining function, taking the power series span of an image
commutes with the semilinear operator on the target. -/
theorem span_image_smul_rescale [Semiring R] [Module R M]
    {q : Sˣ} {F : M ≃ₗ[R] M} {G : N ≃ₗ[S] N}
    (hG : ∀ c : S⸨X⸩, ∀ x, G (c • x) = rescale q c • G x)
    (hf : ∀ x, b (F x) = G (b x)) (U : Submodule R M) :
    H(F • U) = G • H(U) := by
  let g : N →ₛₗ[((rescale q).toRingEquiv : S⸨X⸩ →+* S⸨X⸩)] N :=
    { G.toAddEquiv.toAddMonoidHom with map_smul' := hG }
  apply SetLike.coe_injective
  change (span S⟦X⟧ (b '' (F '' U)) : Set N) = G '' (span S⟦X⟧ (b '' U) : Set N)
  rw [Set.image_comm hf]
  exact (image_span_powerSeries q g _).symm

variable [CommSemiring R] [Module R M] [Module R⸨X⸩ M]
    [IsScalarTower R R⸨X⸩ M] [IsScalarTower S S⸨X⸩ N]

/-- Equivariance for the parameter gives the corresponding formula for
the coordinate automorphisms. -/
theorem span_image_smul_coordinate
    (hz : ∀ x, b ((unitX : R⸨X⸩ˣ) • x) = (unitX : S⸨X⸩ˣ) • b x) (U : Submodule R M) :
    H(coordinate R M • U) = coordinate S N • H(U) := by
  apply SetLike.coe_injective
  change (span S⟦X⟧ (b '' (coordinate R M '' U)) : Set N) =
    coordinate S N '' (span S⟦X⟧ (b '' U) : Set N)
  rw [show ⇑(coordinate R M) = fun x ↦ (unitX : R⸨X⸩ˣ) • x from funext coordinate_apply,
    show ⇑(coordinate S N) = fun x ↦ (unitX : S⸨X⸩ˣ) • x from funext coordinate_apply,
    Set.image_smul, Set.image_smul, ← coe_pointwise_smul]
  exact congrArg SetLike.coe (Function.Semiconj.span_image_smul hz S⟦X⟧ (U : Set M))

end QPainleve.LaurentSeries
