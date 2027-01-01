/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Descent.Scalar.Basic
import QPainleve.AlgebraicGeometry.AffineOpen.Spec
import TauCeti.RingTheory.Flat.FaithfullyFlat.FiniteCover

/-! # Gluing unit multiples from affine neighbourhoods of the base -/

public noncomputable section

open scoped TensorProduct
open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M N : X.Modules} {f g : M ⟶ N}
    (Y : ∀ (T : Type u) [CommRing T] [Algebra R T], Scheme.{u})
    [∀ (T : Type u) [CommRing T] [Algebra R T], (Y T).Over (Spec (.of T))]
    (p : ∀ (T : Type u) [CommRing T] [Algebra R T], Y T ⟶ X)
    (hp : ∀ (T : Type u) [CommRing T] [Algebra R T],
      IsPullback (p T) (Y T ↘ Spec (.of T)) (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R T))))

include hp

/-- A unit relating two morphisms descends if it exists on affine neighbourhoods
and is unique after flat extensions of their coordinate algebras. -/
theorem existsUnique_units_smul_eq_of_isAffineOpen
    (hl : ∀ x : Spec (.of R), ∃ U : (Spec (.of R)).Opens, x ∈ U ∧ ∃ hu : IsAffineOpen U,
      let A := Γ(Spec (.of R), U)
      let : Algebra R A := (Spec.preimage hu.fromSpec).hom.toAlgebra
      (∃ c : Aˣ, (c : A) • (pullback (p A)).map f = (pullback (p A)).map g) ∧
      ∀ (T : Type u) [CommRing T] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
        [Module.Flat A T] (a b : Tˣ),
        (a : T) • (pullback (p T)).map f = (pullback (p T)).map g →
        (b : T) • (pullback (p T)).map f = (pullback (p T)).map g → a = b) :
    ∃! c : Rˣ, (c : R) • f = g := by
  choose U hx hu hU using hl
  let A (i : PrimeSpectrum R) : Type u := Γ(Spec (.of R), U i)
  let (i : PrimeSpectrum R) : Algebra R (A i) := (Spec.preimage (hu i).fromSpec).hom.toAlgebra
  obtain ⟨hflat, hfp, hc⟩ :=
    flat_finitePresentation_forall_exists_mem_range hu (fun x ↦ ⟨x, hx x⟩)
  have (i : PrimeSpectrum R) : Module.Flat R (A i) := hflat i
  have (i : PrimeSpectrum R) : Algebra.FinitePresentation R (A i) := hfp i
  obtain ⟨t, ht⟩ := Module.FaithfullyFlat.exists_finset_pi A hc
  refine existsUnique_units_smul_eq_of_faithfullyFlat_pi Y p hp (fun i : t ↦ A i)
    (fun i ↦ (hU i.val).1) fun i j ↦ ?_
  exact (hU i.val).2 (A i ⊗[R] A j)

end AlgebraicGeometry.Scheme.Modules
