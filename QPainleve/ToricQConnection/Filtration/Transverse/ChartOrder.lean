/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Shift.Lattices
import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.HalfSpace
import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.Morphism

/-! # Chart inclusions and weighted containment tests at either end -/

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

/-- Containment of charts is equivalent to containment of the rows at the
chosen end, including for filtrations with repeated steps. -/
theorem transverseLattices_chart_le_iff (b : ι → ℤ) (j : Fin 2) :
    letI := act
    L(c).chart j ≤ L(b).chart j ↔
      ∀ i, (if j = 0 then 0 < x (v i) else x (v i) < 0) → P i (c i) ≤ P i (b i) := by
  let := act
  rw [← SetLike.coe_subset_coe, coe_transverseLattices_chart, coe_transverseLattices_chart]
  split
  · exact subset_halfSpace_iff (v := v) hD x (fun i _ ↦ he i) (fun i _ ↦ ha i) c b
  · simpa only [LinearMap.neg_apply, neg_pos] using
      subset_halfSpace_iff (v := v) hD (-x) (fun i _ ↦ he i) (fun i _ ↦ ha i) c b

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
  let u := unitOfInvertible (T k : R[T;T⁻¹])
  have hw : u • (L(b).chart j : Set M) ⊆ F '' (L(c).chart j : Set M) ↔
      (L(b).chart j : Set M) ⊆ u⁻¹ • (F '' (L(c).chart j : Set M)) :=
    Set.smul_set_subset_iff_subset_inv_smul_set
  rw [Set.mapsTo_iff_image_subset]
  refine hw.trans ?_
  change (L(b).chart j : Set M) ⊆
    (fun z ↦ (T (-k) : R[T;T⁻¹]) • z) '' (F '' (L(c).chart j : Set M)) ↔ _
  rw [image_T_smul_projectionShift_transverseLattices_chart,
    SetLike.coe_subset_coe, transverseLattices_chart_le_iff]

variable {M' : Type*} [AddCommGroup M'] [Module R M']
    {Q : ι → ℤ → Submodule R M'} {d' : ι → ℤ}
    (ha' : ∀ i, Antitone (Q i)) (hex' : ∀ i, ⨆ n, Q i n = ⊤)
    (hD' : Function.Surjective (filtrationDiagonal Q d'))
    [Module.Finite R (intersectionStep Q d')] [Module.Projective R (intersectionStep Q d')]
    {b : OrientedTorus o h q →ₐ[R] Module.End R M'}
    (he' : ∀ i, IsRayEquivariant b (v i) (Q i))
    (hf' : ∀ i, Module.Finite R ((Q i 0).Subquotient (Q i 1)))
    (hp' : ∀ i, Module.Projective R ((Q i 0).Subquotient (Q i 1))) (c' : ι → ℤ)

local notation "K" => transverseLattices ha' hex' hD' hq he' hu hf' hp' hx hb c'
local notation "projX(" f ")" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom f))
  (Orientation.projectionX o h q x)
local notation "action(" f "," V ")" => Module.compHom V
  (AlgHom.toRingHom (laurentEval (R := R) projX(f)))

/-- For an intertwiner, the two chart inclusions detect all row inclusions. -/
theorem mapsTo_transverseLattices_iff (hv : Function.Injective v) {g : M →ₗ[R] M'}
    (hg : ∀ z, Function.Semiconj g (a z) (b z)) :
    letI := action(a,M)
    letI := action(b,M')
    (∀ j, Set.MapsTo g (L(c).chart j : Set M) ((K).chart j : Set M')) ↔
      ∀ i n, Set.MapsTo g (P i (c i + n)) (Q i (c' i + n)) := by
  let := action(a,M)
  let := action(b,M')
  have aux (l : Dual ℤ N) := mapsTo_halfSpace_iff hg l hv.injOn
    (fun i _ ↦ hu i) (fun i _ ↦ he i) (fun i _ ↦ he' i)
    (fun i _ ↦ ha i) (fun i _ ↦ ha' i) (fun i _ ↦ hex i)
    (fun i _ ↦ hf i) c c'
  have hn := aux (-x)
  simp only [LinearMap.neg_apply, neg_pos] at hn
  simp only [Fin.forall_fin_two, coe_transverseLattices_chart, ↓reduceIte, one_ne_zero, aux x, hn]
  exact ⟨fun h i ↦ (lt_or_gt_of_ne (hb i)).elim (h.2 i) (h.1 i),
    fun h ↦ ⟨fun i _ ↦ h i, fun i _ ↦ h i⟩⟩

end QPainleve.IntegralTorus
