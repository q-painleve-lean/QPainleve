/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.FittingIdeal.Kernel.SolutionFunctor
public import QPainleve.RingTheory.Flat.IdealDescent

/-!
# Descent of the Fitting loci of a linear solution functor

A linear presentation may exist only after a faithfully flat extension.
The ideals cut out by the presentation descend if the two solution functors
on the overlap are naturally isomorphic as set-valued functors. No linearity
of that isomorphism or cocycle on triple overlaps is required for the ideals.
-/

public section

open CategoryTheory Module TauCeti
open scoped TensorProduct

namespace LinearMap

universe u v

variable {S : Type u} [CommRing S] {M : Type v} {N : Type*} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] [Module.Finite S M] [Projective S M] [Projective S N]
    (d : M →ₗ[S] N)

local notation "C" => (Dual S M ⧸ range d.dualMap)

open Algebra.TensorProduct

variable {R : Type*} [CommRing R] [Algebra R S]

/-- Every Fitting locus of a local presentation descends uniquely along a
faithfully flat cover if the two presentations on the overlap give
naturally isomorphic functors of solutions. -/
theorem existsUnique_map_eq_fittingIdeal_coker_dualMap [Module.FaithfullyFlat R S]
    (e : d.kerBaseChangeFunctorAlong.{max u v} (includeLeftRingHom (R := R) (B := S)) ≅
      d.kerBaseChangeFunctorAlong includeRightRingHom)
    (k : ℕ) : ∃! J : Ideal R, J.map (algebraMap R S) = fittingIdeal S C k := by
  apply Ideal.existsUnique_map_eq_of_map_includeLeft_le
  exact (d.map_fittingIdeal_coker_dualMap_eq_of_kerBaseChangeFunctor_iso
    (includeLeftRingHom (R := R) (B := S)) includeRightRingHom e k).le

/-- Over an arbitrary test algebra, the descended ideal detects whether the
solution module on the pulled-back cover is a line. No reducedness or
flatness of the test algebra is assumed. -/
theorem invertible_ker_tensorProduct_iff_le_ker_of_map_eq_fittingIdeal
    [Module.FaithfullyFlat R S]
    {J : Ideal R} (hJ : J.map (algebraMap R S) = fittingIdeal S C 0)
    (hd : ∀ (I : Ideal S) [I.IsMaximal],
      finrank I.ResidueField (ker (d.baseChange I.ResidueField)) ≤ 1)
    (T : Type*) [CommRing T] [Algebra R T] :
    Module.Invertible (S ⊗[R] T) (ker (d.baseChange (S ⊗[R] T))) ↔
      J ≤ RingHom.ker (algebraMap R T) := by
  apply d.invertible_ker_baseChange_iff_le_ker_of_map_eq_fittingIdeal hJ hd _
    includeRightRingHom _ includeLeftRingHom_comp_algebraMap
  exact Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S) T

end LinearMap
