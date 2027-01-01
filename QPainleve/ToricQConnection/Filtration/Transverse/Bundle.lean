/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.DiagonalGluing
public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import QPainleve.Algebra.QuantumTorus.Projection.Basic
public import QPainleve.Algebra.Module.Filtration.Polynomial.Step
public import TauCeti.Algebra.Algebra.Tower
import QPainleve.Algebra.Polynomial.Laurent.Action
import QPainleve.Algebra.QuantumTorus.Laurent.Projective
import QPainleve.LinearAlgebra.Dual.Primitive
import QPainleve.Algebra.Module.Filtration.Grade.Lattice

/-!
# Vector bundles from a transverse projection

The normalized projection character gives the same Laurent module for all cuts.
Its two lattices are the simultaneous bounds on the positive and negative rays.
Use `PolynomialLattices.toTorusLattices` for gluing, morphisms and base change.
-/

public noncomputable section

open scoped Pointwise
open Module Submodule LaurentPolynomial TauCeti
open TauCeti.AlgebraicGeometry.projectiveLine

namespace QPainleve.IntegralTorus

section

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

/-- The polynomial lattices of a transverse projection at every cut. Their common
Laurent variable is the action of `projectionX`, independent of the complementary
character used to prove projectivity. -/
def transverseLattices :
    letI := Module.compHom M
      (laurentEval (R := R) (Units.map a.toMonoidHom (o.projectionX h q x))).toRingHom
    PolynomialLattices R M := by
  let X := Units.map a.toMonoidHom (o.projectionX h q x)
  have ht i (m : Dual ℤ N) := (exists_ray_shift he m).imp fun _ h ↦ h.1 i
  have hfin i := finite_grade_of_lattice_shifts (ht i) (isPrimitive_def.mp (hu i))
  have hproj i := projective_grade_of_lattice_shifts (ht i) (isPrimitive_def.mp (hu i))
  have hX : (∀ i n, X • P i n = P i (n + x (v i))) ∧
      (letI := Module.compHom M (laurentEval (R := R) X).toRingHom
       Projective R[T;T⁻¹] M) := by
    obtain ⟨w, hw⟩ := Dual.isPrimitive_iff_exists_apply_eq_one.mp hx
    unfold X
    erw [← o.rayOperatorEquiv_X_eq_map_projectionX h q hw a]
    have hs i := (he i).X_smul a hw
    exact ⟨hs, Operators.projective_laurent_of_diagonal ha hex hD hb
      (rayOperatorEquiv o h q hw a) hq hs (fun i _ j _ _ ↦ hfin i j)
      (fun i _ j _ _ ↦ hproj i j)⟩
  exact PolynomialLattices.ofDiagonal ha hex hD hb X hX.1 (fun i j _ _ ↦ hfin i j)
    (fun i j _ _ ↦ hproj i j) hX.2 c

universe u

open TauCeti.AlgebraicGeometry in
/-- The untwisted projective-line bundle at cut `c`. -/
abbrev transverseBundle
    {ι : Type*} [Finite ι] {R M : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] {q : Rˣ}
    {P : ι → ℤ → Submodule R M} {d : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hD : Function.Surjective (filtrationDiagonal P d))
    [Module.Finite R (intersectionStep P d)] [Module.Projective R (intersectionStep P d)]
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    {N : Type*} [AddCommGroup N] [Module.Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hu : ∀ i, IsPrimitive (v i))
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hp : ∀ i, Module.Projective R ((P i 0).Subquotient (P i 1)))
    {x : Dual ℤ N} (hx : IsPrimitive x) (hb : ∀ i, x (v i) ≠ 0) (c : ι → ℤ) :
    FiniteLocallyFreeSheaf (projectiveLine R) :=
  letI := Module.compHom M
    (laurentEval (R := R) (Units.map a.toMonoidHom (o.projectionX h q x))).toRingHom
  PolynomialLattices.bundle (transverseLattices ha hex hD hq he hu hf hp hx hb c)

/-- In the common Laurent module, the chart at zero imposes the positive bounds
and the chart at infinity imposes the negative ones. Together with
`PolynomialLattices.gluedLaurentEquiv_image_chartRange` this computes the two
images of sections of the glued bundle. -/
@[simp] theorem coe_transverseLattices_chart (j : Fin 2) :
    letI := Module.compHom M
      (laurentEval (R := R) (Units.map a.toMonoidHom (o.projectionX h q x))).toRingHom
    ((transverseLattices ha hex hD hq he hu hf hp hx hb c).chart j : Set M) =
      if j = 0 then {s | ∀ i, 0 < x (v i) → s ∈ P i (c i)}
      else {s | ∀ i, x (v i) < 0 → s ∈ P i (c i)} := by
  unfold transverseLattices
  ext s
  by_cases hj : j = 0 <;> simp [hj]

end

open scoped Polynomial

variable {ι : Type*} {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {q : Rˣ}
    {P : ι → ℤ → Submodule R M} {N : Type*} [AddCommGroup N] [Free ℤ N]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2}
    {a : OrientedTorus o h q →ₐ[R] Module.End R M} {v : ι → N} {x : Dual ℤ N}
    (he : ∀ i, IsRayEquivariant a (v i) (P i)) (hx : IsPrimitive x) (j : Fin 2)

local notation "X₀" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X₀))
local notation "tower" => AlgHom.isScalarTower_compHom (laurentEval (R := R) X₀) (M := M)
local notation "ε" => ite (j = 0) (1 : ℤ) (-1)
local notation "z" => (Polynomial.X : R[X])
local notation "J" => {i : ι // 0 < ε * x (v i)}

section

variable (x)

/-- The parameter of either chart shifts an equivariant row by the signed
weight of the character, including when that weight vanishes. -/
theorem chart_X_smul_mem_iff {v : N} {P : ℤ → Submodule R M} (he : IsRayEquivariant a v P)
    (n : ℤ) (s : M) :
    letI := act
    letI := chartPolynomialModule R M j
    z • s ∈ P (n + ε * x v) ↔ s ∈ P n := by
  let := act
  let := chartPolynomialModule R M j
  rw [chartPolynomialModule_X_smul]
  have hX (k : ℤ) : X₀ • P k = P (k + x v) := by
    change a (o.projectionX h q x) • P k = _
    rw [o.coe_projectionX, map_smul, Algebra.smul_def, mul_smul,
      (isRayEquivariant_def _ _ _).mp he x k]
    exact Submodule.units_map_algebraMap_smul (A := Module.End R M) q _
  exact Submodule.laurentEval_T_mem_iff_of_shift hX ε n s

end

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
