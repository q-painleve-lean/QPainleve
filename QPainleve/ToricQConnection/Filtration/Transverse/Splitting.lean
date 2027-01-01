/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Twist
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Splitting.Detection

/-! # Detecting the splitting of transverse bundles by intersections -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Function Module Submodule
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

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

local notation "B" => transverseBundle ha hex hD hq he hu hf
  (fun _ ↦ Module.Projective.of_free) hx hb c
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "𝒪(" n ")" => Proj.twistingSheaf 𝒜 n
local notation "c(" t ")" => transverseTwistCut (fun i ↦ x (v i)) c 0 t

local notation "V" => transverseBundle ha hex hD hq he hu hf
  (fun _ ↦ Module.Projective.of_free) hx hb c(1)
local notation "Fr" => FiniteLocallyFreeSheaf.FixedRank.free (projectiveLine R)

local notation "hIso" => nonempty_iso_transverseInfinityTwistDown ha hex hD hq he hu hf
  (fun _ ↦ Module.Projective.of_free) hx hb c

/-- Triviality of the connection bundle is equivalent to unique solvability
of the simultaneous principal-part problem. This includes rank zero. -/
theorem nonempty_iso_transverseInfinity_free_iff {n : ℕ}
    (hn : FiniteLocallyFreeSheaf.isConstantRank (projectiveLine R) n V) :
    Nonempty ((V).obj ≅ (Fr n).obj.obj) ↔ Bijective (filtrationDiagonal P c) := by
  obtain ⟨e⟩ := hIso
  apply nonempty_iso_free_iff_bijective (k := R) (n := n) ⟨V, hn⟩ (filtrationDiagonal P c)
  · rw [ker_filtrationDiagonal]
    exact ((cohomologyBaseLinearEquivOfIso R e 0).trans
      (cohomologyZeroEquivIntersectionStep ha hex hD hq he hu hf
        (fun _ ↦ inferInstance) hx hb c)).toEquiv
  · exact ((cohomologyBaseLinearEquivOfIso R e 1).trans
      (cokernelFiltrationDiagonalEquiv ha hex hD hq he hu hf
        (fun _ ↦ inferInstance) hx hb c).symm).toEquiv

/-- The degree-one model occurs precisely when all principal parts can
be lifted and the space of simultaneous solutions of the homogeneous
problem is a line. No stability hypothesis is needed. -/
theorem nonempty_iso_transverseInfinity_one_biprod_free_iff {n : ℕ}
    (hn : FiniteLocallyFreeSheaf.isConstantRank (projectiveLine R) (n + 1) V) :
    Nonempty ((V).obj ≅ 𝒪(1) ⊞ (Fr n).obj.obj) ↔
      finrank R (intersectionStep P c) = 1 ∧ Surjective (filtrationDiagonal P c) := by
  obtain ⟨e⟩ := hIso
  have h := nonempty_iso_one_biprod_free_iff (k := R) (n := n) ⟨V, hn⟩
  have h₀ := cohomologyZeroEquivIntersectionStep ha hex hD hq he hu hf
    (fun _ ↦ inferInstance) hx hb c
  refine h.trans ?_
  rw [(cohomologyBaseLinearEquivOfIso R e 0).finrank_eq, h₀.finrank_eq,
    (cohomologyBaseLinearEquivOfIso R e 1).finrank_eq,
    surjective_filtrationDiagonal_iff_cohomologyOne ha hex hD hq he hu hf
      (fun _ ↦ inferInstance) hx hb c]
  have := finite_cohomology_of_isProper R (B).obj 1
  rw [finrank_zero_iff]

end QPainleve.IntegralTorus
