/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Bundle
public import QPainleve.Algebra.QuantumTorus.Projection.Action

/-!
# The two transverse lattices under a complementary shift

Each character translates all the bounds simultaneously. A shear of the
complement gives a formula for the chart image after multiplication by an
arbitrary Laurent monomial, suitable for testing pole orders.
-/

public noncomputable section

open Module Submodule LaurentPolynomial TauCeti
open TauCeti.AlgebraicGeometry.projectiveLine

namespace QPainleve.IntegralTorus

variable {ι : Type*} [Finite ι] {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {q : Rˣ}
    {P : ι → ℤ → Submodule R M} {d : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hD : Function.Surjective (filtrationDiagonal P d))
    [Module.Finite R (intersectionStep P d)] [Module.Projective R (intersectionStep P d)]
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))

variable {N : Type*} [AddCommGroup N] [Module.Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hu : ∀ i, IsPrimitive (v i))
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hp : ∀ i, Module.Projective R ((P i 0).Subquotient (P i 1)))
    {x : Dual ℤ N} (hx : IsPrimitive x) (hb : ∀ i, x (v i) ≠ 0) (c : ι → ℤ)

variable {y : Dual ℤ N} (hy : y (o.transverse h x) = 1)

local notation "L(" e ")" => transverseLattices ha hex hD hq he hu hf hp hx hb e
local notation "X" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X))
local notation "F" => AlgHom.projectionShift a hy
local notation "c'" => fun i ↦ c i + y (v i)

/-- The complementary character takes the two polynomial lattices exactly
onto those for the cut translated by its values on the rays. -/
theorem image_projectionShift_transverseLattices_chart (j : Fin 2) :
    letI := act
    F '' (L(c).chart j : Set M) = (L(c').chart j : Set M) := by
  let := act
  ext m
  obtain ⟨z, rfl⟩ := (a.bijective_projectionShift hy).surjective m
  rw [(a.bijective_projectionShift hy).injective.mem_set_image,
    coe_transverseLattices_chart, coe_transverseLattices_chart]
  split <;> simp only [Set.mem_ofPred_eq, AlgHom.projectionShift_apply] <;>
    exact forall_congr' fun i ↦ forall_congr' fun _ ↦ ((he i).smul_mem_iff y (c i) z).symm

/-- After multiplying the shifted chart by `T^k`, the total change of
bounds is the evaluation of `y + k x`. -/
theorem image_T_smul_projectionShift_transverseLattices_chart (j : Fin 2) (k : ℤ) :
    letI := act
    (fun z ↦ (T k : R[T;T⁻¹]) • z) '' (F '' (L(c).chart j : Set M)) =
      (L(fun i ↦ c i + (y + k • x) (v i)).chart j : Set M) := by
  let := act
  have hy' : (y + k • x) (o.transverse h x) = 1 := by simp [hy]
  rw [← image_projectionShift_transverseLattices_chart ha hex hD hq he hu hf hp hx hb c hy',
    Set.image_image]
  exact Set.image_congr' rfl fun z ↦ (a.projectionShift_add_smul hy k z).symm

end QPainleve.IntegralTorus
