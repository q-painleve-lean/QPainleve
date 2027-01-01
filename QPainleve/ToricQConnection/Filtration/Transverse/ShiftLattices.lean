/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Bundle
public import QPainleve.Algebra.QuantumTorus.Projection.Action
import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.HalfSpace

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
local notation "F" => projectionShift a hy
local notation "c'" => fun i ↦ c i + y (v i)

/-- Containment of charts is equivalent to containment of the rows at the
chosen end, including for filtrations with repeated steps. -/
theorem transverseLattices_chart_le_iff (b : ι → ℤ) (j : Fin 2) :
    letI := act
    L(c).chart j ≤ L(b).chart j ↔
      ∀ i, (if j = 0 then 0 < x (v i) else x (v i) < 0) → P i (c i) ≤ P i (b i) := by
  let := act
  rw [← SetLike.coe_subset_coe, coe_transverseLattices_chart, coe_transverseLattices_chart]
  split
  · exact subset_halfSpace_iff he ha hD x c b
  · simpa only [LinearMap.neg_apply, neg_pos] using subset_halfSpace_iff he ha hD (-x) c b

/-- The complementary character takes the two polynomial lattices exactly
onto those for the cut translated by its values on the rays. -/
theorem image_projectionShift_transverseLattices_chart (j : Fin 2) :
    letI := act
    F '' (L(c).chart j : Set M) = (L(c').chart j : Set M) := by
  let := act
  ext m
  obtain ⟨z, rfl⟩ := (bijective_projectionShift a hy).surjective m
  rw [(bijective_projectionShift a hy).injective.mem_set_image,
    coe_transverseLattices_chart, coe_transverseLattices_chart]
  split <;> simp only [Set.mem_ofPred_eq, projectionShift_apply] <;>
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
  exact Set.image_congr' rfl fun z ↦ (projectionShift_add_smul a hy k z).symm

/-- Weighted forward containment at one end, for any two cuts. -/
theorem mapsTo_image_projectionShift_transverseLattices_chart_iff
    (b : ι → ℤ) (j : Fin 2) (k : ℤ) :
    letI := act
    Set.MapsTo (fun z ↦ (T k : R[T;T⁻¹]) • z) (F '' (L(c).chart j : Set M)) (L(b).chart j) ↔
      ∀ i, (if j = 0 then 0 < x (v i) else x (v i) < 0) →
        P i (c i + (y + k • x) (v i)) ≤ P i (b i) := by
  let := act
  rw [Set.mapsTo_iff_image_subset, image_T_smul_projectionShift_transverseLattices_chart,
    SetLike.coe_subset_coe, transverseLattices_chart_le_iff]

open scoped Pointwise in
/-- Weighted reverse containment at one end. Moving the weight to the other
side negates its exponent and reverses the order of the row comparison. -/
theorem mapsTo_transverseLattices_chart_image_projectionShift_iff
    (b : ι → ℤ) (j : Fin 2) (k : ℤ) :
    letI := act
    Set.MapsTo (fun z ↦ (T k : R[T;T⁻¹]) • z) (L(b).chart j) (F '' (L(c).chart j : Set M)) ↔
      ∀ i, (if j = 0 then 0 < x (v i) else x (v i) < 0) →
        P i (b i) ≤ P i (c i + (y + (-k) • x) (v i)) := by
  let := act
  let u : R[T;T⁻¹]ˣ := ⟨T k, T (-k), by rw [← T_add, add_neg_cancel, T_zero],
    by rw [← T_add, neg_add_cancel, T_zero]⟩
  have hw : u • (L(b).chart j : Set M) ⊆ F '' (L(c).chart j : Set M) ↔
      (L(b).chart j : Set M) ⊆ u⁻¹ • (F '' (L(c).chart j : Set M)) :=
    Set.smul_set_subset_iff_subset_inv_smul_set
  rw [Set.mapsTo_iff_image_subset]
  refine hw.trans ?_
  change (L(b).chart j : Set M) ⊆
    (fun z ↦ (T (-k) : R[T;T⁻¹]) • z) '' (F '' (L(c).chart j : Set M)) ↔ _
  rw [image_T_smul_projectionShift_transverseLattices_chart,
    SetLike.coe_subset_coe, transverseLattices_chart_le_iff]

end QPainleve.IntegralTorus
