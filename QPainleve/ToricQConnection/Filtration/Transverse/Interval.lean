/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Bundle
public import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.Coefficients
public import TauCeti.Algebra.Algebra.Tower

/-! # Jets between transverse charts at arbitrary cuts -/

public noncomputable section

open Module Submodule LaurentPolynomial TauCeti
open TauCeti.AlgebraicGeometry.projectiveLine

namespace QPainleve.IntegralTorus

variable {ι : Type*} [Finite ι] {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {q : Rˣ}
    {P : ι → ℤ → Submodule R M} {d : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hD : Function.Surjective (filtrationDiagonal P d))
    [Module.Finite R (intersectionStep P d)] [Projective R (intersectionStep P d)]
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hu : ∀ i, IsPrimitive (v i))
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hp : ∀ i, Projective R ((P i 0).Subquotient (P i 1)))
    {x : Dual ℤ N} (hx : IsPrimitive x) (hb : ∀ i, x (v i) ≠ 0) (c : ι → ℤ)

local notation "X" => Units.map a.toMonoidHom (o.projectionX h q x)
local notation "L(" d ")" => transverseLattices ha hex hD hq he hu hf hp hx hb d
local notation "m(" j ")" => ite (j = (0 : Fin 2)) x (-x)

/-- After forgetting the polynomial action, the chart is the simultaneous
bound on exactly the rays positive on the signed character. -/
theorem restrictScalars_transverseLattices_chart (j : Fin 2) :
    letI := Module.compHom M (laurentEval (R := R) X).toRingHom
    letI := (laurentEval (R := R) X).isScalarTower_compHom (M := M)
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    ((L(c)).chart j).restrictScalars R =
      intersectionStep (fun i : {i // 0 < (m(j)) (v i)} ↦ P i) (fun i ↦ c i) := by
  ext z
  rw [restrictScalars_mem, ← SetLike.mem_coe, coe_transverseLattices_chart]
  by_cases hj : j = 0 <;> simp [hj]

/-- At each prime the chart jets have exactly the weighted number of
steps taken in the increasing direction on this side of the projection. -/
theorem finite_projective_rankAtStalk_transverseLattices_chart_subquotient
    (l : ι → ℤ) (j : Fin 2) :
    letI := Module.compHom M (laurentEval (R := R) X).toRingHom
    letI := (laurentEval (R := R) X).isScalarTower_compHom (M := M)
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    let J := (((L(c)).chart j).restrictScalars R).Subquotient
      (((L(l)).chart j).restrictScalars R)
    Module.Finite R J ∧ Projective R J ∧ ∀ p : PrimeSpectrum R,
      rankAtStalk J p = ∑ᶠ i : {i // 0 < (m(j)) (v i)},
        (l i - c i).toNat * rankAtStalk ((P i 0).Subquotient (P i 1)) p := by
  dsimp only
  rw [restrictScalars_transverseLattices_chart, restrictScalars_transverseLattices_chart]
  let I := {i // 0 < (m(j)) (v i)}
  have heq := fun i : I ↦ he i
  have ha' := fun i : I ↦ ha i
  have hm := fun i : I ↦ i.property
  let c' := fun i : I ↦ c i
  let l' := fun i : I ↦ l i
  have hu' := fun (i : I) (_ : ¬ P i (c' i) ≤ P i (l' i)) ↦ isPrimitive_def.mp (hu i)
  have hf' := fun (i : I) (_ : ¬ P i (c' i) ≤ P i (l' i)) ↦ hf i
  exact ⟨finite_intersectionStep_subquotient_of_positive_character
      hD Subtype.val_injective heq ha' (m(j)) hm c' l' hu' hf',
    projective_intersectionStep_subquotient_of_positive_character
      hD Subtype.val_injective heq ha' (m(j)) hm c' l' hu' (fun i _ ↦ hp i),
    rankAtStalk_intersectionStep_subquotient_of_positive_character
      hD Subtype.val_injective heq ha' (m(j)) hm c' l'
        (fun i _ ↦ isPrimitive_def.mp (hu i)) hf' (fun i _ ↦ by have := hp i; infer_instance)⟩

/-- The map on chart jets induced by any scalar extension of the ambient
module realizes extension of scalars. No ordering of the cuts is required. -/
theorem isBaseChange_toSpanSubquotient_transverseLattices_chart
    {S W : Type*} [CommRing S] [Algebra R S] [AddCommGroup W]
    [Module R W] [Module S W] [IsScalarTower R S W]
    {f : M →ₗ[R] W} (hsc : IsBaseChange S f) (l : ι → ℤ) (j : Fin 2) :
    letI := Module.compHom M (laurentEval (R := R) X).toRingHom
    letI := (laurentEval (R := R) X).isScalarTower_compHom (M := M)
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    IsBaseChange S (toSpanSubquotient S f (((L(c)).chart j).restrictScalars R)
      (((L(l)).chart j).restrictScalars R)) := by
  rw [restrictScalars_transverseLattices_chart, restrictScalars_transverseLattices_chart]
  let I := {i // 0 < (m(j)) (v i)}
  exact isBaseChange_toSpanSubquotient_of_positive_character hD Subtype.val_injective
    (fun i : I ↦ he i) (fun i ↦ ha i) (m(j)) (fun i ↦ i.property)
    (fun i ↦ c i) (fun i ↦ l i) (fun i _ ↦ isPrimitive_def.mp (hu i))
    (fun i _ ↦ hex i) (fun i _ ↦ by have := hp i; infer_instance) hsc

end QPainleve.IntegralTorus
