/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Twist
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.RiemannRoch
import QPainleve.Algebra.Module.Filtration.Diagonal.Index.Basic

/-!
# Index and degree for a transverse projection

The diagonal for a cut computes the Euler characteristic of the
untwisted bundle. Its index is therefore the degree after twisting by
one. Moving a bound subtracts the dimension of the grades crossed.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction LinearMap Module Submodule
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.projectiveLine

universe u

namespace QPainleve.IntegralTorus

variable {ι : Type*} [Finite ι] {R M : Type u} [Field R]
    [AddCommGroup M] [Module R M] {q : Rˣ}
    {P : ι → ℤ → Submodule R M} {d : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hD : Function.Surjective (filtrationDiagonal P d))
    [Module.Finite R (intersectionStep P d)]
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))

variable {N : Type*} [AddCommGroup N] [Module.Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hu : ∀ i, IsPrimitive (v i))
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    {x : Dual ℤ N} (hx : IsPrimitive x) (hb : ∀ i, x (v i) ≠ 0) (c : ι → ℤ)

local notation "E(" l ")" => transverseBundle ha hex hD hq he hu hf
  (fun _ ↦ Module.Projective.of_free) hx hb l
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "𝒪₁" => (ObjectProperty.FullSubcategory.mk
  (Proj.twistingSheaf 𝒜 1) inferInstance : InvertibleSheaf (projectiveLine R))

/-- The diagonal has finite defects even at cuts where it is not onto.
Its index is the Euler characteristic of the bundle at that cut. -/
theorem finite_and_index_filtrationDiagonal_eq_eulerCharBelow :
    Module.Finite R (ker (filtrationDiagonal P c)) ∧
      Module.Finite R ((∀ i, M ⧸ P i (c i)) ⧸ range (filtrationDiagonal P c)) ∧
      (filtrationDiagonal P c).index = eulerCharBelow R (projectiveLine R) (E(c)).obj 2 := by
  let e := cohomologyZeroEquivIntersectionStep ha hex hD hq he hu hf
    (fun _ ↦ inferInstance) hx hb c
  let f := cokernelFiltrationDiagonalEquiv ha hex hD hq he hu hf
    (fun _ ↦ inferInstance) hx hb c
  have := finite_cohomology_of_isProper R (E(c)).obj 0
  have := finite_cohomology_of_isProper R (E(c)).obj 1
  rw [ker_filtrationDiagonal]
  refine ⟨Module.Finite.equiv e, Module.Finite.equiv f.symm, ?_⟩
  rw [index_eq_finrank_sub, ker_filtrationDiagonal, eulerCharBelow_two,
    e.finrank_eq, f.finrank_eq]

/-- At every cut the index is the degree after twisting by one. At cut
zero this is the degree of the bundle used for the connection. -/
theorem index_filtrationDiagonal_eq_degree :
    (filtrationDiagonal P c).index = FiniteLocallyFreeSheaf.degree R (𝒪₁ ⊙ₗ E(c)) :=
  (finite_and_index_filtrationDiagonal_eq_eulerCharBelow ha hex hD hq he hu hf hx hb c).2.2.trans
    (eulerCharBelow_eq_degree_twist_one E(c))

/-- The original index is the degree of the bundle obtained directly
from the shifted bounds, without choosing an auxiliary line. -/
theorem index_filtrationDiagonal_eq_degree_twistCut :
    (filtrationDiagonal P c).index =
      FiniteLocallyFreeSheaf.degree R E(PolynomialLattices.twistCut (fun i ↦ x (v i)) c 0 1) := by
  rw [index_filtrationDiagonal_eq_degree ha hex hD hq he hu hf hx hb c]
  exact FiniteLocallyFreeSheaf.degree_congr R
    ((β_ _ _) ≪≫ transverseTwistIso ha hex hD hq he hu hf (fun _ ↦ inferInstance) hx hb c 0 1)

/-- The degree at any cut is given by the reference intersection and
the signed sum of the grade dimensions, with no splitting assumption. -/
theorem degree_transverseBundle_twist_one [Fintype ι] :
    FiniteLocallyFreeSheaf.degree R (𝒪₁ ⊙ₗ E(c)) = (finrank R (intersectionStep P d) : ℤ) -
      ∑ i, (c i - d i) * (finrank R ((P i 0).Subquotient (P i 1)) : ℤ) := by
  obtain ⟨hk, hc, -⟩ := finite_and_index_filtrationDiagonal_eq_eulerCharBelow
    ha hex hD hq he hu hf hx hb d
  have hidx := index_filtrationDiagonal_of_lattice_shifts ha
    (fun i m ↦ (exists_ray_shift he m).imp fun _ h ↦ h.1 i)
    (fun i ↦ isPrimitive_def.mp (hu i)) hf hk hc c
  rw [index_of_surjective hD, ker_filtrationDiagonal] at hidx
  exact (index_filtrationDiagonal_eq_degree ha hex hD hq he hu hf hx hb c).symm.trans hidx

end QPainleve.IntegralTorus
