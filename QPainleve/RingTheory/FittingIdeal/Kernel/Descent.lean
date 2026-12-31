/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.CommAlgCat.Kernel.Representable
public import QPainleve.RingTheory.FittingIdeal.Kernel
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

universe u v w

variable {S : Type u} [CommRing S] {M : Type v} {N : Type*} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] [Module.Finite S M] [Projective S M] [Projective S N]
    (d : M →ₗ[S] N)

local notation "C" => (Dual S M ⧸ range d.dualMap)

/-- All Fitting ideals of the dual cokernel depend only on the solution
functor, with no bound on the number of independent solutions. -/
theorem fittingIdeal_coker_dualMap_eq_of_kerBaseChangeFunctor_iso
    {M' : Type v} {N' : Type*} [AddCommGroup M'] [Module S M']
    [AddCommGroup N'] [Module S N'] [Module.Finite S M'] [Projective S M'] [Projective S N']
    (d' : M' →ₗ[S] N') (e : d.kerBaseChangeFunctor.{max u v} ≅ d'.kerBaseChangeFunctor.{max u v})
    (k : ℕ) :
    fittingIdeal S C k = fittingIdeal S (Dual S M' ⧸ range d'.dualMap) k := by
  obtain ⟨i⟩ := (d.nonempty_kerBaseChangeFunctor_iso_iff d').mp ⟨e⟩
  exact fittingIdeal_congr i k

/-- A new presentation over the test algebra computes the extension of
each Fitting ideal as soon as it has the correct functor of solutions. -/
theorem fittingIdeal_coker_dualMap_eq_map_of_kerBaseChangeFunctor_iso
    {T : Type w} [CommRing T] (f : S →+* T)
    {P : Type (max w v)} {Q : Type*} [AddCommGroup P] [Module T P] [AddCommGroup Q]
    [Module T Q] [Module.Finite T P] [Projective T P] [Projective T Q]
    (p : P →ₗ[T] Q) (e : p.kerBaseChangeFunctor.{max w v} ≅ d.kerBaseChangeFunctorAlong f)
    (k : ℕ) :
    fittingIdeal T (Dual T P ⧸ range p.dualMap) k = Ideal.map f (fittingIdeal S C k) := by
  let := f.toAlgebra
  exact (p.fittingIdeal_coker_dualMap_eq_of_kerBaseChangeFunctor_iso (d.baseChange T) e k).trans
    (d.fittingIdeal_coker_dualMap_baseChange T k)

/-- Two changes of coefficients give the same determinantal ideals whenever
the resulting solution functors are isomorphic. -/
theorem map_fittingIdeal_coker_dualMap_eq_of_kerBaseChangeFunctor_iso
    {T : Type w} [CommRing T] (f g : S →+* T)
    (e : d.kerBaseChangeFunctorAlong.{max w v} f ≅ d.kerBaseChangeFunctorAlong g) (k : ℕ) :
    Ideal.map f (fittingIdeal S C k) = Ideal.map g (fittingIdeal S C k) := by
  let := f.toAlgebra
  exact (d.fittingIdeal_coker_dualMap_baseChange T k).symm.trans
    (d.fittingIdeal_coker_dualMap_eq_map_of_kerBaseChangeFunctor_iso g (d.baseChange T) e k)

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

/-- Test the descended closed locus over any test algebra after passing to
an injective extension where the given presentation is available. -/
theorem invertible_ker_baseChange_iff_le_ker_of_map_eq_fittingIdeal
    {J : Ideal R} (hJ : J.map (algebraMap R S) = fittingIdeal S C 0)
    (hd : ∀ (I : Ideal S) [I.IsMaximal],
      finrank I.ResidueField (ker (d.baseChange I.ResidueField)) ≤ 1)
    {T U : Type*} [CommRing T] [CommRing U] [Algebra S U]
    (f : R →+* T) (g : T →+* U) (hg : Function.Injective g)
    (h : (algebraMap S U).comp (algebraMap R S) = g.comp f) :
    Module.Invertible U (ker (d.baseChange U)) ↔ J ≤ RingHom.ker f := by
  rw [d.invertible_ker_baseChange_iff_fittingIdeal_le_ker hd, ← hJ,
    Ideal.map_le_iff_le_comap, RingHom.comap_ker, h, RingHom.ker_comp_of_injective f hg]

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
