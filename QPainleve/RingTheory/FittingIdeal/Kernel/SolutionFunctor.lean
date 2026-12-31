/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.CommAlgCat.Kernel.Representable
public import QPainleve.RingTheory.FittingIdeal.Kernel

/-! # Fitting ideals determined by the functor of solutions -/

public section

open CategoryTheory Module TauCeti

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

end LinearMap
