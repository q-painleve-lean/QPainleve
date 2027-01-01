/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Bundle
import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.HalfSpace
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.DiagonalIndex.Splitting

/-! # Detecting the splitting of transverse bundles by intersections -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Function Module Submodule LaurentPolynomial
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

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "𝒪(" n ")" => Proj.twistingSheaf 𝒜 n
local notation "c(" t ")" => PolynomialLattices.twistCut (fun i ↦ x (v i)) c 0 t

local notation "V" => transverseBundle ha hex hD hq he hu hf
  (fun _ ↦ Module.Projective.of_free) hx hb c(1)
local notation "Fr" => FiniteLocallyFreeSheaf.FixedRank.free (projectiveLine R)

local notation "X" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X))
local notation "tower" => AlgHom.isScalarTower_compHom (laurentEval (R := R) X) (M := M)
local notation "hs" => fun i ↦ T_smul_transverse_step (he i) x
local notation "hL" => coe_transverseLattices_chart ha hex hD hq he hu hf
  (fun _ ↦ Module.Projective.of_free) hx hb
local notation "block(" p ")" => surjective_pi_mkQ_of_positive_character hD
  (e := @Subtype.val ι p) Subtype.val_injective (w := fun i ↦ v (Subtype.val i))
  (fun i ↦ he i) (fun i ↦ ha i)
local notation "su" => block(fun i ↦ 0 < x (v i)) x (fun i ↦ Subtype.property i) (fun i ↦ c i)
local notation "sv" => block(fun i ↦ ¬0 < x (v i)) (-x)
  (fun i ↦ neg_pos.mpr (lt_of_le_of_ne (not_lt.mp (Subtype.property i)) (hb i))) (fun i ↦ c i)

/-- Triviality of the connection bundle is equivalent to unique solvability
of the simultaneous principal-part problem. This includes rank zero. -/
theorem nonempty_iso_transverseInfinity_free_iff {n : ℕ}
    (hn : FiniteLocallyFreeSheaf.isConstantRank (projectiveLine R) n V) :
    Nonempty ((V).obj ≅ (Fr n).obj.obj) ↔ Bijective (filtrationDiagonal P c) := by
  let := act
  have := tower
  exact PolynomialLattices.IsDiagonal.nonempty_iso_infinity_free_iff hs hL hb c su sv hn

/-- The degree-one model occurs precisely when all principal parts can
be lifted and the space of simultaneous solutions of the homogeneous
problem is a line. No stability hypothesis is needed. -/
theorem nonempty_iso_transverseInfinity_one_biprod_free_iff {n : ℕ}
    (hn : FiniteLocallyFreeSheaf.isConstantRank (projectiveLine R) (n + 1) V) :
    Nonempty ((V).obj ≅ 𝒪(1) ⊞ (Fr n).obj.obj) ↔
      finrank R (intersectionStep P c) = 1 ∧ Surjective (filtrationDiagonal P c) := by
  let := act
  have := tower
  exact PolynomialLattices.IsDiagonal.nonempty_iso_infinity_one_biprod_free_iff hs hL hb c su sv hn

end QPainleve.IntegralTorus
