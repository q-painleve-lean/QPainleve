/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Bundle
public import QPainleve.Algebra.Module.Filtration.Polynomial.Step

/-! # Polynomial chart conditions for transverse bundles -/

public noncomputable section

open scoped Pointwise
open Module Submodule LaurentPolynomial TauCeti
open TauCeti.AlgebraicGeometry.projectiveLine

namespace QPainleve.IntegralTorus
open scoped Polynomial

section

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M] {q : Rˣ}
    {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {a : OrientedTorus o h q →ₐ[R] A}
    (x : Dual ℤ N) (j : Fin 2)

local notation "X₀" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X₀))
local notation "ε" => ite (j = 0) (1 : ℤ) (-1)
local notation "z" => (Polynomial.X : R[X])

/-- The parameter of either chart shifts an equivariant row by the signed
weight of the character, including when that weight vanishes. -/
theorem chart_X_smul_mem_iff {v : N} {P : ℤ → Submodule R M} (he : IsRayEquivariant a v P)
    (n : ℤ) (s : M) :
    letI := act
    letI := chartPolynomialModule R M j
    z • s ∈ P (n + ε * x v) ↔ s ∈ P n := by
  let := act
  have := AlgHom.isScalarTower_compHom (laurentEval (R := R) X₀) (M := M)
  simpa only [smul_eq_mul] using
    chartPolynomialModule_X_smul_mem_iff_of_shift j (T_smul_transverse_step he x) n s

end

variable {ι : Type*} {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {q : Rˣ}
    {P : ι → ℤ → Submodule R M} {N : Type*} [AddCommGroup N] [Free ℤ N]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2}
    {a : OrientedTorus o h q →ₐ[R] Module.End R M} {v : ι → N} {x : Dual ℤ N}

local notation "X₀" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X₀))
local notation "tower" => AlgHom.isScalarTower_compHom (laurentEval (R := R) X₀) (M := M)

section

variable [Finite ι] {d : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hD : Function.Surjective (filtrationDiagonal P d))
    [Module.Finite R (intersectionStep P d)] [Projective R (intersectionStep P d)]
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))

variable (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hu : ∀ i, IsPrimitive (v i))
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hp : ∀ i, Projective R ((P i 0).Subquotient (P i 1)))
    (hx : IsPrimitive x) (hb : ∀ i, x (v i) ≠ 0) (c : ι → ℤ)

/-- After forgetting the polynomial action, the chart is the simultaneous
bound on exactly the rays positive on the signed character. -/
theorem restrictScalars_transverseLattices_chart (j : Fin 2) :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    ((transverseLattices ha hex hD hq he hu hf hp hx hb c).chart j).restrictScalars R =
      intersectionStep (fun i : {i // 0 < (if j = 0 then x else -x) (v i)} ↦ P i)
        (fun i ↦ c i) := by
  ext z
  rw [restrictScalars_mem, ← SetLike.mem_coe, coe_transverseLattices_chart]
  by_cases hj : j = 0 <;> simp [hj]

end

variable (he : ∀ i, IsRayEquivariant a (v i) (P i)) (hx : IsPrimitive x) (j : Fin 2)

local notation "ε" => ite (j = 0) (1 : ℤ) (-1)
local notation "J" => {i : ι // 0 < ε * x (v i)}

variable [Finite ι] {d : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hD : Function.Surjective (filtrationDiagonal P d))
    [Module.Finite R (intersectionStep P d)] [Projective R (intersectionStep P d)]
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))

variable (hu : ∀ i, IsPrimitive (v i))
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hp : ∀ i, Projective R ((P i 0).Subquotient (P i 1)))
    (hb : ∀ i, x (v i) ≠ 0) (c : ι → ℤ)

local notation "L" => transverseLattices ha hex hD hq he hu hf hp hx hb c
local notation "rows" => positiveStep (b := fun i ↦ ε * x (v i)) (fun i _ ↦ ha i)
  (fun i _ ↦ chart_X_smul_mem_iff x j (he i))

theorem transverseLattices_chart_eq_iInf :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    (L).chart j = ⨅ i : J, rows i (c i) := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  apply SetLike.coe_injective
  rw [coe_transverseLattices_chart]
  ext s
  by_cases hj : j = 0 <;> simp [hj, Subtype.forall]

end QPainleve.IntegralTorus
